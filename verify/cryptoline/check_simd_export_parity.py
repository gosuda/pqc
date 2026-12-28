#!/usr/bin/env python3
"""Offline byte-for-byte parity checker for Spec/ExportSIMD.lean and Lean 4.16 preflight gate.

Re-executes the exact algorithmic definitions in:
  - spec/lean4/Spec/MLKEM.lean
  - spec/lean4/Spec/MLDSA.lean
  - spec/lean4/Spec/X448.lean
  - spec/lean4/Spec/SNTRUPNTT.lean
  - spec/lean4/Spec/Keccak.lean
  - spec/lean4/Spec/AEAD.lean
  - spec/lean4/Spec/ExportSIMD.lean

Verifies:
  1. Exact byte-for-byte parity with committed spec/generated/{simd_contracts.json,aegis_asm.smt2,keccak_rc.smt2}.
  2. Valid JSON schema and compatibility with verify/cryptoline/elf_abi_check.py for all 9 procs.
  3. Valid balanced SMT-LIB2 syntax for aegis_asm.smt2 and keccak_rc.smt2 (plus live solver parse if present).
  4. Offline Lean 4.16 preflight across all spec/lean4/Spec/**/*.lean files:
     - zero sorry / axiom / native_decide / unsafe / implemented_by / extern
     - exact 1:1 #print axioms coverage matching Makefile's regex
     - balanced delimiters and namespace/end blocks
     - acyclic module import graph
     - zero U+2014 em-dashes
"""

from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
SPEC_DIR = ROOT / "spec" / "lean4" / "Spec"
GEN_DIR = ROOT / "spec" / "generated"

sys.path.insert(0, str(Path(__file__).resolve().parent))
import elf_abi_check  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Exact mirror of Lean 4 Layer 0 algorithmic definitions
# ---------------------------------------------------------------------------

MLKEM_Q = 3329
MLKEM_ROOT = 17
MLDSA_Q = 8380417
MLDSA_ROOT = 1753

X448_BASE56 = 2 ** 56
X448_PHI = X448_BASE56 * X448_BASE56 * X448_BASE56 * X448_BASE56
X448_P = X448_PHI * X448_PHI - X448_PHI - 1

SNTRUP_MODULI = [4591, 7177, 7879]


def bit_rev7(i: int) -> int:
    return (
        (((i >> 0) & 1) << 6)
        | (((i >> 1) & 1) << 5)
        | (((i >> 2) & 1) << 4)
        | (((i >> 3) & 1) << 3)
        | (((i >> 4) & 1) << 2)
        | (((i >> 5) & 1) << 1)
        | ((i >> 6) & 1)
    )


def bit_rev8(i: int) -> int:
    return (
        (((i >> 0) & 1) << 7)
        | (((i >> 1) & 1) << 6)
        | (((i >> 2) & 1) << 5)
        | (((i >> 3) & 1) << 4)
        | (((i >> 4) & 1) << 3)
        | (((i >> 5) & 1) << 2)
        | (((i >> 6) & 1) << 1)
        | ((i >> 7) & 1)
    )


def mod_pow(base: int, exp: int, m: int) -> int:
    acc = 1 % m
    b = base % m
    e = exp
    for _ in range(16):
        if e == 0:
            return acc % m
        if e % 2 == 1:
            acc = (acc * b) % m
        b = (b * b) % m
        e //= 2
    return acc % m


def mlkem_ntt_zeta(k: int) -> int:
    return mod_pow(MLKEM_ROOT, bit_rev7(k), MLKEM_Q)


def mldsa_ntt_zeta(k: int) -> int:
    return mod_pow(MLDSA_ROOT, bit_rev8(k), MLDSA_Q)


def lfsr_step(s: tuple[bool, ...]) -> tuple[bool, ...]:
    b0, b1, b2, b3, b4, b5, b6, b7 = s
    fb = b7
    return (fb, b0, b1, b2, b3 ^ fb, b4 ^ fb, b5 ^ fb, b6)


def lfsr_iter(n: int, s: tuple[bool, ...]) -> tuple[bool, ...]:
    cur = s
    for _ in range(n):
        cur = lfsr_step(cur)
    return cur


LFSR_INIT = (True, False, False, False, False, False, False, False)


def keccak_rc(ir: int) -> int:
    s0 = lfsr_iter((7 * ir) % 255, LFSR_INIT)
    s1 = lfsr_step(s0)
    s2 = lfsr_step(s1)
    s3 = lfsr_step(s2)
    s4 = lfsr_step(s3)
    s5 = lfsr_step(s4)
    s6 = lfsr_step(s5)
    states = (s0, s1, s2, s3, s4, s5, s6)
    v = 0
    for j, st in enumerate(states):
        if st[0]:
            v += 2 ** ((2 ** j) - 1)
    return v & ((1 << 64) - 1)


def hex_bv(digits: int, n: int) -> str:
    chars: list[str] = []
    cur = n
    for _ in range(digits):
        d = cur % 16
        chars.append(chr(48 + d) if d < 10 else chr(87 + d))
        cur //= 16
    chars.reverse()
    return "#x" + "".join(chars)


# ---------------------------------------------------------------------------
# 2. Exact mirror of Spec/ExportSIMD.lean renderers
# ---------------------------------------------------------------------------

def _json_str(s: str) -> str:
    return f'"{s}"'


def _json_opt_int(v: int | None) -> str:
    return "null" if v is None else str(v)


def _json_opt_bound(b: tuple[int, int] | None) -> str:
    return "null" if b is None else f"[{b[0]}, {b[1]}]"


def _json_int_list(xs: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def _render_param(p: dict[str, Any]) -> str:
    return (
        f'        {{"name": {_json_str(p["name"])}'
        f', "slot_offset": {p["slot_offset"]}'
        f', "kind": {_json_str(p["kind"])}'
        f', "abi_bytes": {p["abi_bytes"]}'
        f', "access": {_json_str(p["access"])}'
        f', "in_bound": {_json_opt_bound(p["in_bound"])}'
        f', "out_bound": {_json_opt_bound(p["out_bound"])}}}'
    )


def _render_proc(c: dict[str, Any]) -> str:
    mod = c["modulus"]
    mod_str = _json_str(str(mod)) if c.get("modulus_as_str") else str(mod)
    extra_reduce = ""
    if c.get("reduce_moduli") is not None:
        extra_reduce = f'      "reduce_moduli": {_json_int_list(c["reduce_moduli"])},\n'
    params_block = ",\n".join(_render_param(p) for p in c["params"])
    return (
        f'    {_json_str(c["go_symbol"])}: {{\n'
        f'      "proc_name": {_json_str(c["proc_name"])},\n'
        f'      "elem_type": {_json_str(c["elem_type"])},\n'
        f'      "modulus": {mod_str},\n'
        f'      "mont_r": {_json_opt_int(c["mont_r"])},\n'
        f'      "root_of_unity": {_json_opt_int(c["root_of_unity"])},\n'
        f'      "equation_family": {_json_str(c["equation_family"])},\n'
        f'      "stack_frame_bytes": {{"amd64": {c["frame_amd64"]}, "arm64": {c["frame_arm64"]}}},\n'
        f"{extra_reduce}"
        f'      "params": [\n'
        f"{params_block}\n"
        f"      ],\n"
        f'      "zetas": {_json_int_list(c["zetas"])}\n'
        f"    }}"
    )


def build_simd_contracts_json() -> str:
    mlkem_q_max = MLKEM_Q - 1
    mlkem_half = (MLKEM_Q - 1) // 2
    mldsa_q_max = MLDSA_Q - 1
    mldsa_ntt_out = 9 * MLDSA_Q
    x448_limb_max = X448_BASE56 - 1

    mlkem_zetas = [mlkem_ntt_zeta(k) % MLKEM_Q for k in range(128)]
    mlkem_bm_zetas = [mlkem_ntt_zeta(64 + k) % MLKEM_Q for k in range(64)]
    mldsa_zetas = [mldsa_ntt_zeta(k) % MLDSA_Q for k in range(256)]

    contracts: list[dict[str, Any]] = [
        {
            "go_symbol": "mlkemNTTAsm",
            "proc_name": "mlkem_ntt",
            "elem_type": "sint16",
            "modulus": MLKEM_Q,
            "mont_r": 2 ** 16,
            "root_of_unity": MLKEM_ROOT,
            "equation_family": "mlkem_ntt_256",
            "frame_amd64": 0,
            "frame_arm64": 0,
            "params": [
                {
                    "name": "f", "slot_offset": 8, "kind": "ptr", "abi_bytes": 512,
                    "access": "rw", "in_bound": (-mlkem_q_max, mlkem_q_max),
                    "out_bound": (-mlkem_half, mlkem_half),
                },
            ],
            "zetas": mlkem_zetas,
        },
        {
            "go_symbol": "mlkemINTTAsm",
            "proc_name": "mlkem_intt",
            "elem_type": "sint16",
            "modulus": MLKEM_Q,
            "mont_r": 2 ** 16,
            "root_of_unity": MLKEM_ROOT,
            "equation_family": "mlkem_intt_256",
            "frame_amd64": 0,
            "frame_arm64": 0,
            "params": [
                {
                    "name": "f", "slot_offset": 8, "kind": "ptr", "abi_bytes": 512,
                    "access": "rw", "in_bound": (-16383, 16383),
                    "out_bound": (-mlkem_q_max, mlkem_q_max),
                },
            ],
            "zetas": mlkem_zetas,
        },
        {
            "go_symbol": "mlkemBaseMulAccumAsm",
            "proc_name": "mlkem_basemul_accum",
            "elem_type": "sint16",
            "modulus": MLKEM_Q,
            "mont_r": 2 ** 16,
            "root_of_unity": MLKEM_ROOT,
            "equation_family": "mlkem_basemul_accum_256",
            "frame_amd64": 0,
            "frame_arm64": 0,
            "params": [
                {
                    "name": "acc", "slot_offset": 8, "kind": "ptr", "abi_bytes": 512,
                    "access": "rw", "in_bound": (-16383, 16383),
                    "out_bound": (-mlkem_half, mlkem_half),
                },
                {
                    "name": "a", "slot_offset": 16, "kind": "ptr", "abi_bytes": 512,
                    "access": "ro", "in_bound": (-4095, 4095), "out_bound": None,
                },
                {
                    "name": "b", "slot_offset": 24, "kind": "ptr", "abi_bytes": 512,
                    "access": "ro", "in_bound": (-mlkem_q_max, mlkem_q_max), "out_bound": None,
                },
            ],
            "zetas": mlkem_bm_zetas,
        },
        {
            "go_symbol": "mldsaNTTAsm",
            "proc_name": "mldsa_ntt",
            "elem_type": "sint32",
            "modulus": MLDSA_Q,
            "mont_r": 2 ** 32,
            "root_of_unity": MLDSA_ROOT,
            "equation_family": "mldsa_ntt_256",
            "frame_amd64": 0,
            "frame_arm64": 0,
            "params": [
                {
                    "name": "f", "slot_offset": 8, "kind": "ptr", "abi_bytes": 1024,
                    "access": "rw", "in_bound": (-mldsa_q_max, mldsa_q_max),
                    "out_bound": (-mldsa_ntt_out, mldsa_ntt_out),
                },
            ],
            "zetas": mldsa_zetas,
        },
        {
            "go_symbol": "mldsaINTTAsm",
            "proc_name": "mldsa_intt",
            "elem_type": "sint32",
            "modulus": MLDSA_Q,
            "mont_r": 2 ** 32,
            "root_of_unity": MLDSA_ROOT,
            "equation_family": "mldsa_intt_256",
            "frame_amd64": 0,
            "frame_arm64": 0,
            "params": [
                {
                    "name": "f", "slot_offset": 8, "kind": "ptr", "abi_bytes": 1024,
                    "access": "rw", "in_bound": (-6283009, 6283009),
                    "out_bound": (-mldsa_q_max, mldsa_q_max),
                },
            ],
            "zetas": mldsa_zetas,
        },
        {
            "go_symbol": "mldsaPointwiseMontAccumAsm",
            "proc_name": "mldsa_pointwise_mont_accum",
            "elem_type": "sint32",
            "modulus": MLDSA_Q,
            "mont_r": 2 ** 32,
            "root_of_unity": MLDSA_ROOT,
            "equation_family": "mldsa_pointwise_mont_accum_256",
            "frame_amd64": 0,
            "frame_arm64": 0,
            "params": [
                {
                    "name": "dst", "slot_offset": 8, "kind": "ptr", "abi_bytes": 1024,
                    "access": "rw", "in_bound": (-2139095040, 2139095040), "out_bound": None,
                },
                {
                    "name": "a", "slot_offset": 16, "kind": "ptr", "abi_bytes": 1024,
                    "access": "ro", "in_bound": (-mldsa_ntt_out, mldsa_ntt_out), "out_bound": None,
                },
                {
                    "name": "b", "slot_offset": 24, "kind": "ptr", "abi_bytes": 1024,
                    "access": "ro", "in_bound": (-mldsa_ntt_out, mldsa_ntt_out), "out_bound": None,
                },
            ],
            "zetas": [],
        },
        {
            "go_symbol": "sntrupPolyMulAcc16Asm",
            "proc_name": "sntrup_poly_mul_acc16",
            "elem_type": "sint32",
            "modulus": 0,
            "mont_r": None,
            "root_of_unity": None,
            "equation_family": "sntrup_poly_mul_acc16",
            "frame_amd64": 0,
            "frame_arm64": 0,
            "params": [
                {
                    "name": "dst", "slot_offset": 8, "kind": "ptr", "abi_bytes": 64,
                    "access": "rw", "in_bound": (-1000000000, 1000000000),
                    "out_bound": (-1020000000, 1020000000),
                },
                {
                    "name": "a", "slot_offset": 16, "kind": "ptr", "abi_bytes": 32,
                    "access": "ro", "in_bound": (-4095, 4095), "out_bound": None,
                },
                {
                    "name": "b", "slot_offset": 24, "kind": "scalar", "abi_bytes": 2,
                    "access": "ro", "in_bound": (-4095, 4095), "out_bound": None,
                },
            ],
            "zetas": [],
            "reduce_moduli": SNTRUP_MODULI,
        },
        {
            "go_symbol": "x448FeMulAsm",
            "proc_name": "x448_fe_mul",
            "elem_type": "uint64",
            "modulus": X448_P,
            "modulus_as_str": True,
            "mont_r": None,
            "root_of_unity": None,
            "equation_family": "x448_fe_mul_radix56",
            "frame_amd64": 248,
            "frame_arm64": 272,
            "params": [
                {
                    "name": "dst", "slot_offset": 8, "kind": "ptr", "abi_bytes": 64,
                    "access": "rw", "in_bound": None, "out_bound": (0, x448_limb_max),
                },
                {
                    "name": "a", "slot_offset": 16, "kind": "ptr", "abi_bytes": 64,
                    "access": "ro", "in_bound": (0, x448_limb_max), "out_bound": None,
                },
                {
                    "name": "b", "slot_offset": 24, "kind": "ptr", "abi_bytes": 64,
                    "access": "ro", "in_bound": (0, x448_limb_max), "out_bound": None,
                },
            ],
            "zetas": [],
        },
        {
            "go_symbol": "x448FeSqrAsm",
            "proc_name": "x448_fe_sqr",
            "elem_type": "uint64",
            "modulus": X448_P,
            "modulus_as_str": True,
            "mont_r": None,
            "root_of_unity": None,
            "equation_family": "x448_fe_sqr_radix56",
            "frame_amd64": 248,
            "frame_arm64": 272,
            "params": [
                {
                    "name": "dst", "slot_offset": 8, "kind": "ptr", "abi_bytes": 64,
                    "access": "rw", "in_bound": None, "out_bound": (0, x448_limb_max),
                },
                {
                    "name": "a", "slot_offset": 16, "kind": "ptr", "abi_bytes": 64,
                    "access": "ro", "in_bound": (0, x448_limb_max), "out_bound": None,
                },
            ],
            "zetas": [],
        },
    ]

    procs_body = ",\n".join(_render_proc(c) for c in contracts)
    return (
        "{\n"
        '  "schema_version": 1,\n'
        '  "generated_from": "spec/lean4/Spec/ExportSIMD.lean",\n'
        '  "procs": {\n'
        f"{procs_body}\n"
        "  }\n"
        "}\n"
    )


def build_aegis_asm_smt2() -> str:
    return (
        "; Auto-generated from spec/lean4/Spec/ExportSIMD.lean (Layer 0 -> Layer 3 SMT-ASM bridge)\n"
        "; Source: spec/lean4/Spec/AEAD.lean (Spec.AEAD.aesRoundUF, Spec.AEAD.aegisUpdateUF)\n"
        "; abi aesRoundAsm out:8:ptr:16:rw st:16:ptr:16:ro rk:24:ptr:16:ro\n"
        "; abi aegisUpdateAsm s:8:ptr:96:rw m:16:ptr:16:ro\n"
        "(declare-fun AESCore ((_ BitVec 128)) (_ BitVec 128))\n\n"
        "(define-fun spec_aes_round ((st (_ BitVec 128)) (rk (_ BitVec 128))) (_ BitVec 128)\n"
        "  (bvxor (AESCore st) rk))\n\n"
        "(define-fun spec_aegis_update_ok\n"
        "  ((s0 (_ BitVec 128)) (s1 (_ BitVec 128)) (s2 (_ BitVec 128))\n"
        "   (s3 (_ BitVec 128)) (s4 (_ BitVec 128)) (s5 (_ BitVec 128))\n"
        "   (m0 (_ BitVec 128))\n"
        "   (o0 (_ BitVec 128)) (o1 (_ BitVec 128)) (o2 (_ BitVec 128))\n"
        "   (o3 (_ BitVec 128)) (o4 (_ BitVec 128)) (o5 (_ BitVec 128))) Bool\n"
        "  (and\n"
        "    (= o0 (spec_aes_round s5 (bvxor s0 m0)))\n"
        "    (= o1 (spec_aes_round s0 s1))\n"
        "    (= o2 (spec_aes_round s1 s2))\n"
        "    (= o3 (spec_aes_round s2 s3))\n"
        "    (= o4 (spec_aes_round s3 s4))\n"
        "    (= o5 (spec_aes_round s4 s5))))\n"
    )


def build_keccak_rc_smt2() -> str:
    defs = "\n".join(
        f"(define-fun spec_keccak_rc_{i} () (_ BitVec 64) {hex_bv(16, keccak_rc(i))})"
        for i in range(24)
    )
    return (
        "; Auto-generated from spec/lean4/Spec/ExportSIMD.lean (Layer 0 -> Layer 3 SMT-ASM bridge)\n"
        "; Source: spec/lean4/Spec/Keccak.lean (Spec.Keccak.keccakRC, FIPS 202 / RFC 9861)\n"
        "; abi keccakF1600RoundX4AVX2 state:8:ptr:800:rw tmp:16:ptr:800:rw rc:24:scalar:8:ro\n"
        "; abi keccakF1600x1SHA3_24 state:8:ptr:200:rw\n"
        "; abi keccakF1600x1SHA3_12 state:8:ptr:200:rw\n"
        "; abi keccakF1600x2SHA3_24 state:8:ptr:400:rw\n"
        f"{defs}\n"
    )


# ---------------------------------------------------------------------------
# 3. Artifact schema, SMT-LIB2 balance, and byte-parity validation
# ---------------------------------------------------------------------------

def _check_smt_balanced(text: str, label: str) -> None:
    depth = 0
    for lineno, raw in enumerate(text.splitlines(), 1):
        code = raw.split(";", 1)[0]
        for ch in code:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth < 0:
                    raise SystemExit(f"{label}:{lineno}: unbalanced ')'")
    if depth != 0:
        raise SystemExit(f"{label}: unbalanced '(' (remaining depth={depth})")


def _check_smt_with_solvers(aegis_smt: str, keccak_smt: str) -> list[str]:
    checked: list[str] = []
    for name, cmd in (("bitwuzla", ["bitwuzla"]), ("z3", ["z3", "-in"])):
        if not shutil.which(cmd[0]):
            continue
        for label, logic, body in (
            ("aegis_asm.smt2", "QF_UFBV", aegis_smt),
            ("keccak_rc.smt2", "QF_BV", keccak_smt),
        ):
            q = f"(set-logic {logic})\n{body}\n(check-sat)\n"
            proc = subprocess.run(cmd, input=q, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30)
            out = proc.stdout.strip().splitlines()
            if proc.returncode != 0 or not out or out[-1].strip() != "sat":
                raise SystemExit(f"solver {name} rejected {label}: rc={proc.returncode} out={out} err={proc.stderr}")
        checked.append(name)
    return checked


def verify_generated_artifacts(write: bool) -> None:
    expected = {
        GEN_DIR / "simd_contracts.json": build_simd_contracts_json(),
        GEN_DIR / "aegis_asm.smt2": build_aegis_asm_smt2(),
        GEN_DIR / "keccak_rc.smt2": build_keccak_rc_smt2(),
    }

    if write:
        GEN_DIR.mkdir(parents=True, exist_ok=True)
        for path, content in expected.items():
            path.write_text(content, encoding="utf-8")

    for path, want in expected.items():
        if not path.is_file():
            raise SystemExit(f"missing committed artifact: {path.relative_to(ROOT)}")
        got = path.read_text(encoding="utf-8")
        if "\u2014" in got:
            raise SystemExit(f"forbidden U+2014 em-dash in {path.relative_to(ROOT)}")
        if got != want:
            raise SystemExit(f"byte-for-byte parity mismatch on {path.relative_to(ROOT)}")

    # Parse JSON and validate schema + elf_abi_check compatibility on all 9 procs.
    parsed = json.loads(expected[GEN_DIR / "simd_contracts.json"])
    if parsed.get("schema_version") != 1:
        raise SystemExit(f"unexpected schema_version: {parsed.get('schema_version')!r}")
    if parsed.get("generated_from") != "spec/lean4/Spec/ExportSIMD.lean":
        raise SystemExit(f"unexpected generated_from: {parsed.get('generated_from')!r}")
    procs = parsed.get("procs")
    want_procs = {
        "mlkemNTTAsm", "mlkemINTTAsm", "mlkemBaseMulAccumAsm",
        "mldsaNTTAsm", "mldsaINTTAsm", "mldsaPointwiseMontAccumAsm",
        "sntrupPolyMulAcc16Asm", "x448FeMulAsm", "x448FeSqrAsm",
    }
    if not isinstance(procs, dict) or set(procs.keys()) != want_procs:
        raise SystemExit(f"procs mismatch: got {sorted(procs.keys()) if isinstance(procs, dict) else procs!r}")
    req_proc_keys = {
        "proc_name", "elem_type", "modulus", "mont_r", "root_of_unity",
        "equation_family", "stack_frame_bytes", "params", "zetas",
    }
    req_param_keys = {"name", "slot_offset", "kind", "abi_bytes", "access", "in_bound", "out_bound"}
    for sym, entry in procs.items():
        missing = req_proc_keys - set(entry.keys())
        if missing:
            raise SystemExit(f"{sym}: missing schema keys {sorted(missing)}")
        for p in entry["params"]:
            pmiss = req_param_keys - set(p.keys())
            if pmiss:
                raise SystemExit(f"{sym}.{p.get('name')}: missing param keys {sorted(pmiss)}")
        for arch in ("amd64", "arm64"):
            frame_b, slot_map, name_map = elf_abi_check._normalize_abi_spec(entry, arch)
            if frame_b < 0 or not slot_map or len(slot_map) != len(name_map):
                raise SystemExit(f"{sym} ({arch}): invalid normalized ABI spec")

    # Verify zeta lengths and algebraic properties.
    assert len(procs["mlkemNTTAsm"]["zetas"]) == 128
    assert len(procs["mlkemINTTAsm"]["zetas"]) == 128
    assert len(procs["mlkemBaseMulAccumAsm"]["zetas"]) == 64
    assert len(procs["mldsaNTTAsm"]["zetas"]) == 256
    assert len(procs["mldsaINTTAsm"]["zetas"]) == 256
    assert procs["x448FeMulAsm"]["modulus"] == str(X448_P)
    assert procs["x448FeMulAsm"]["stack_frame_bytes"] == {"amd64": 248, "arm64": 272}
    assert procs["x448FeSqrAsm"]["stack_frame_bytes"] == {"amd64": 248, "arm64": 272}

    # Verify SMT-LIB2 parenthesis balance and solver parse (if solvers installed).
    _check_smt_balanced(expected[GEN_DIR / "aegis_asm.smt2"], "aegis_asm.smt2")
    _check_smt_balanced(expected[GEN_DIR / "keccak_rc.smt2"], "keccak_rc.smt2")
    solvers = _check_smt_with_solvers(
        expected[GEN_DIR / "aegis_asm.smt2"], expected[GEN_DIR / "keccak_rc.smt2"]
    )
    if solvers:
        print(f"SMT-LIB2 syntax verified via solvers: {'+'.join(solvers)}")


# ---------------------------------------------------------------------------
# 4. Comprehensive offline Lean 4.16 preflight checker
# ---------------------------------------------------------------------------

FORBIDDEN_TOKEN_RE = re.compile(
    r"(^|[^A-Za-z0-9_])(sorry|native_decide|unsafe|implemented_by|extern)([^A-Za-z0-9_]|$)"
)
FORBIDDEN_AXIOM_RE = re.compile(
    r"^\s*(@\[[^\]]*\]\s*)*((private|protected|scoped|local)\s+)*axiom([^A-Za-z0-9_]|$)"
)
# Exact Makefile theorem/lemma declaration regex.
DECL_RE = re.compile(
    r"^(\s*(?:(?:@\[[^\]]*\]|(?:private|protected|scoped))\s+)*)(?:theorem|lemma)\s+([A-Za-z0-9_.]+)"
)
PRINT_AXIOMS_RE = re.compile(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$")
NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.]+)\s*$")
END_RE = re.compile(r"^\s*end\s+([A-Za-z0-9_.]+)\s*$")
IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$")


def _check_balanced_lean_delims(path: Path, text: str) -> None:
    stack: list[tuple[str, int]] = []
    pairs = {")": "(", "]": "[", "}": "{"}
    opens = set(pairs.values())
    block_comment_depth = 0
    for lineno, raw in enumerate(text.splitlines(), 1):
        i = 0
        n = len(raw)
        in_str = False
        while i < n:
            ch = raw[i]
            if block_comment_depth > 0:
                if ch == "/" and i + 1 < n and raw[i + 1] == "-":
                    block_comment_depth += 1
                    i += 2
                    continue
                if ch == "-" and i + 1 < n and raw[i + 1] == "/":
                    block_comment_depth -= 1
                    i += 2
                    continue
                i += 1
                continue
            if in_str:
                if ch == "\\" and i + 1 < n:
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                i += 1
                continue
            if ch == "/" and i + 1 < n and raw[i + 1] == "-":
                block_comment_depth += 1
                i += 2
                continue
            if ch == "-" and i + 1 < n and raw[i + 1] == "-":
                break
            if ch == '"':
                in_str = True
                i += 1
                continue
            if ch == "'" and i + 2 < n and raw[i + 2] == "'":
                i += 3
                continue
            if ch == "'" and i + 3 < n and raw[i + 1] == "\\" and raw[i + 3] == "'":
                i += 4
                continue
            if ch in opens:
                stack.append((ch, lineno))
            elif ch in pairs:
                if not stack or stack[-1][0] != pairs[ch]:
                    raise SystemExit(
                        f"{path.relative_to(ROOT)}:{lineno}: unbalanced '{ch}' (stack tail={stack[-3:]})"
                    )
                stack.pop()
            i += 1
        if in_str:
            raise SystemExit(f"{path.relative_to(ROOT)}:{lineno}: unterminated string literal")
    if block_comment_depth != 0:
        raise SystemExit(f"{path.relative_to(ROOT)}: unclosed '/-' block comment at EOF")
    if stack:
        ch, ln = stack[-1]
        raise SystemExit(f"{path.relative_to(ROOT)}:{ln}: unclosed '{ch}' at EOF")


def verify_lean_preflight() -> tuple[int, int]:
    lean_files = sorted(SPEC_DIR.rglob("*.lean"))
    if not lean_files:
        raise SystemExit("no .lean files found under spec/lean4/Spec")

    graph: dict[str, set[str]] = {}
    total_theorems = 0
    total_prints = 0

    for path in lean_files:
        rel = path.relative_to(ROOT)
        text = path.read_text(encoding="utf-8")
        if "\u2014" in text:
            raise SystemExit(f"{rel}: forbidden U+2014 em-dash found")

        _check_balanced_lean_delims(path, text)

        mod_name = "Spec." + ".".join(path.relative_to(SPEC_DIR).with_suffix("").parts)
        imports: set[str] = set()
        ns_stack: list[str] = []
        declared: set[str] = set()
        printed: set[str] = set()

        for lineno, raw in enumerate(text.splitlines(), 1):
            code = raw.split("--", 1)[0]
            if FORBIDDEN_TOKEN_RE.search(code):
                raise SystemExit(f"{rel}:{lineno}: forbidden Lean token: {raw.strip()}")
            if FORBIDDEN_AXIOM_RE.search(code):
                raise SystemExit(f"{rel}:{lineno}: forbidden axiom declaration: {raw.strip()}")

            m_imp = IMPORT_RE.match(code)
            if m_imp:
                imp = m_imp.group(1)
                if imp.startswith("Spec."):
                    imports.add(imp)
                continue

            m_ns = NAMESPACE_RE.match(code)
            if m_ns:
                ns_stack.append(m_ns.group(1))
                continue

            m_end = END_RE.match(code)
            if m_end:
                end_nm = m_end.group(1)
                if not ns_stack or ns_stack[-1] != end_nm:
                    raise SystemExit(f"{rel}:{lineno}: mismatched 'end {end_nm}' (open={ns_stack})")
                ns_stack.pop()
                continue

            m_decl = DECL_RE.match(code)
            if m_decl and not re.search(r"\bprivate\b", m_decl.group(1)):
                full = ".".join(ns_stack + [m_decl.group(2)]) if ns_stack else m_decl.group(2)
                declared.add(full)
                continue

            m_pa = PRINT_AXIOMS_RE.match(code)
            if m_pa:
                target = m_pa.group(1)
                if ns_stack and not target.startswith(ns_stack[0] + "."):
                    full = ".".join(ns_stack + [target])
                else:
                    full = target
                printed.add(full)

        if ns_stack:
            raise SystemExit(f"{rel}: unclosed namespace(s) at EOF: {ns_stack}")

        missing = sorted(declared - printed)
        if missing:
            raise SystemExit(f"{rel}: non-private theorems missing #print axioms ({len(missing)}): {missing[:10]}")

        graph[mod_name] = imports
        total_theorems += len(declared)
        total_prints += len(printed)

    # Verify acyclic imports and that every imported Spec.* module exists.
    for mod, deps in graph.items():
        for dep in deps:
            if dep not in graph:
                raise SystemExit(f"Lean module {mod} imports missing module {dep}")

    visiting: set[str] = set()
    visited: set[str] = set()

    def dfs(node: str) -> None:
        if node in visited:
            return
        if node in visiting:
            raise SystemExit(f"cyclic Lean module import detected at {node}")
        visiting.add(node)
        for nxt in sorted(graph[node]):
            dfs(nxt)
        visiting.remove(node)
        visited.add(node)

    for mod in sorted(graph):
        dfs(mod)

    return len(lean_files), total_theorems


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify ExportSIMD parity and Lean 4.16 preflight.")
    parser.add_argument("--write", action="store_true", help="Write generated artifacts before verifying parity.")
    args = parser.parse_args()

    # Verify core math invariants first.
    assert lfsr_iter(255, LFSR_INIT) == LFSR_INIT
    assert keccak_rc(0) == 0x0000000000000001
    assert keccak_rc(12) == 0x000000008000808B
    assert keccak_rc(23) == 0x8000000080008008
    assert (2 ** 32 - 2 ** 16) == 4294901760
    assert (2 ** 64 - 2 ** 16) == 18446744073709486080
    assert (2 ** 64 - 2 ** 32) == 18446744069414584320

    verify_generated_artifacts(write=args.write)
    n_files, n_theorems = verify_lean_preflight()
    print(
        f"check_simd_export_parity PASS: 3/3 artifacts byte-identical "
        f"(9 SIMD/ASM procs, 2 AEGIS specs, 24 Keccak RCs), "
        f"{n_files} Lean files / {n_theorems} non-private theorems preflight-clean (100% #print axioms)"
    )


if __name__ == "__main__":
    main()
