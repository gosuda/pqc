#!/usr/bin/env python3
"""Layer 3 CryptoLine Tier C SIMD assembly lifter (amd64 AVX2 & arm64 NEON).

Reads real linked Linux ELF64 .rodata twiddle tables directly from the binary,
lifts every AVX2 and NEON instruction in ML-KEM / ML-DSA NTT, INTT, BaseMul,
and Pointwise leaves into native signed CryptoLine (.cl) statements with:
  - P_arch identity lane bindings
  - non-overflowing signed add/sub for butterfly arithmetic (zero 2^W carry drift)
  - Kyber/Dilithium-CryptoLine SMT->Singular bridges at Seiler VPMULHW, Barrett
    qhat*3329 subtraction, and Montgomery low-half-zero spl boundaries
  - explicit per-layer cut statements splitting multi-layer NTT/INTT proofs
  - exact Layer 0 algebraic eqmod + tight range postconditions
  - live dirty-set vector-register epilogue clearing & fail-closed decoding."""

from __future__ import annotations

import json
import os
import re
import struct
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
import elf_abi_check  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_SIMD_CONTRACTS_PATH = ROOT / "spec" / "generated" / "simd_contracts.json"

TIER_C_SIMD_SYMS = frozenset({
    "mlkemNTTAsm",
    "mlkemINTTAsm",
    "mlkemBaseMulAccumAsm",
    "mldsaNTTAsm",
    "mldsaINTTAsm",
    "mldsaPointwiseMontAccumAsm",
})


@dataclass(frozen=True)
class SimdKernelSpec:
    proc_name: str
    elem_type: str  # "sint16" or "sint32"
    params: tuple[str, ...]  # e.g. ("f",) or ("acc", "a", "b")
    param_slots: dict[int, str]
    in_bounds: tuple[tuple[int, int], ...]
    out_bounds: tuple[int, int] | None  # None => relative tight bound emitted per coeff
    modulus: int
    mont_r: int
    root_of_unity: int
    equation_family: str
    zetas: tuple[int, ...]
    abi_spec: dict[str, Any]


_CONTRACTS_CACHE: dict[tuple[str, int, int], dict[str, dict[str, Any]]] = {}


def resolve_simd_contracts_path(path: str | Path | None = None) -> Path:
    if path is not None:
        return Path(path)
    env_path = os.environ.get("PQC_SIMD_CONTRACTS_JSON")
    if env_path:
        return Path(env_path)
    return DEFAULT_SIMD_CONTRACTS_PATH


def load_simd_contracts(path: str | Path | None = None) -> dict[str, dict[str, Any]]:
    """Load Lean-exported SIMD/assembly contract table from spec/generated/simd_contracts.json."""
    resolved = resolve_simd_contracts_path(path).resolve()
    if not resolved.is_file():
        raise FileNotFoundError(f"missing Lean-exported SIMD contracts JSON: {resolved}")
    st = resolved.stat()
    cache_key = (str(resolved), st.st_mtime_ns, st.st_size)
    cached = _CONTRACTS_CACHE.get(cache_key)
    if cached is not None:
        return cached
    data = json.loads(resolved.read_text(encoding="utf-8"))
    if data.get("schema_version") != 1:
        raise ValueError(f"{resolved}: unsupported schema_version {data.get('schema_version')!r}")
    procs = data.get("procs")
    if not isinstance(procs, dict):
        raise ValueError(f"{resolved}: missing 'procs' object")
    _CONTRACTS_CACHE[cache_key] = procs
    return procs


def load_proc_contract(sym_short: str, contracts_path: str | Path | None = None) -> dict[str, Any]:
    procs = load_simd_contracts(contracts_path)
    proc_json = procs.get(sym_short)
    if not isinstance(proc_json, dict):
        raise ValueError(f"symbol {sym_short!r} not found in SIMD contracts JSON")
    return proc_json


def _parse_optional_int_bound(raw: Any) -> tuple[int, int] | None:
    if isinstance(raw, (list, tuple)) and len(raw) == 2:
        lo, hi = raw
        if isinstance(lo, int) and not isinstance(lo, bool) and isinstance(hi, int) and not isinstance(hi, bool):
            return (lo, hi)
    return None


def load_simd_spec(sym_short: str, contracts_path: str | Path | None = None) -> SimdKernelSpec:
    """Build a SimdKernelSpec dynamically from Lean-exported simd_contracts.json."""
    if sym_short not in TIER_C_SIMD_SYMS:
        raise ValueError(f"symbol {sym_short!r} is not a registered Tier C SIMD kernel")
    proc_json = load_proc_contract(sym_short, contracts_path)
    params_raw = proc_json.get("params")
    if not isinstance(params_raw, list) or not params_raw:
        raise ValueError(f"{sym_short}: missing non-empty params list in SIMD contracts JSON")

    param_names: list[str] = []
    param_slots: dict[int, str] = {}
    in_bounds: list[tuple[int, int]] = []
    next_slot = 8
    for p in params_raw:
        name = str(p["name"])
        slot = int(p.get("slot_offset", next_slot))
        next_slot = slot + 8
        ib = _parse_optional_int_bound(p.get("in_bound"))
        if ib is None:
            raise ValueError(f"{sym_short}: param {name!r} missing integer in_bound")
        param_names.append(name)
        param_slots[slot] = name
        in_bounds.append(ib)

    out_bounds = _parse_optional_int_bound(params_raw[0].get("out_bound"))
    zetas_raw = proc_json.get("zetas", ())
    return SimdKernelSpec(
        proc_name=str(proc_json["proc_name"]),
        elem_type=str(proc_json["elem_type"]),
        params=tuple(param_names),
        param_slots=param_slots,
        in_bounds=tuple(in_bounds),
        out_bounds=out_bounds,
        modulus=int(proc_json["modulus"]),
        mont_r=int(proc_json["mont_r"]),
        root_of_unity=int(proc_json["root_of_unity"]),
        equation_family=str(proc_json["equation_family"]),
        zetas=tuple(int(z) for z in zetas_raw),
        abi_spec=proc_json,
    )


def _to_abi_tuples(insns: list[Any]) -> list[tuple[int, str, str, str]]:
    out: list[tuple[int, str, str, str]] = []
    for insn in insns:
        if isinstance(insn, tuple):
            pc, raw_hex, op, operands = insn
            out.append((int(pc), str(raw_hex), str(op), str(operands)))
        else:
            out.append((int(insn.addr, 16), str(insn.hex_bytes), str(insn.op), str(insn.ops)))
    return out


def _sval(raw: bytes) -> int:
    return int.from_bytes(raw, "little", signed=True)


class Elf64Image:
    """Minimal pure-Python ELF64 reader mapping virtual addresses to file bytes."""

    def __init__(self, path: str | Path) -> None:
        self.data = Path(path).read_bytes()
        if self.data[:4] != b"\x7fELF" or self.data[4] != 2 or self.data[5] != 1:
            raise ValueError(f"{path}: expected 64-bit little-endian ELF")
        e_shoff = struct.unpack_from("<Q", self.data, 40)[0]
        e_shentsize, e_shnum = struct.unpack_from("<HH", self.data, 58)
        self.sections: list[tuple[int, int, int]] = []  # (vaddr, size, offset)
        for i in range(e_shnum):
            off = e_shoff + i * e_shentsize
            sh_type = struct.unpack_from("<I", self.data, off + 4)[0]
            sh_addr, sh_off, sh_size = struct.unpack_from("<QQQ", self.data, off + 16)
            if sh_type != 8 and sh_addr != 0 and sh_size != 0:  # not SHT_NOBITS
                self.sections.append((sh_addr, sh_size, sh_off))

    def read_bytes(self, vaddr: int, n: int) -> bytes:
        for base, size, foff in self.sections:
            if base <= vaddr and vaddr + n <= base + size:
                pos = foff + (vaddr - base)
                return self.data[pos : pos + n]
        raise ValueError(f"ELF vaddr {vaddr:#x} (+{n}) not mapped in any loadable section")


def _parse_mem_amd64(tok: str) -> tuple[int, str]:
    t = tok.strip()
    m = re.match(r"^(-?(?:0x)?[0-9a-fA-F]+)?\(([A-Z0-9]+)\)$", t)
    if not m:
        raise ValueError(f"unsupported amd64 memory operand {tok!r}")
    disp = int(m.group(1), 0) if m.group(1) else 0
    return disp, m.group(2)


def _linear_comb_expr(terms: list[tuple[int, str]]) -> str:
    parts = []
    for coeff, var in terms:
        if coeff == 0:
            continue
        if coeff == 1:
            parts.append(var)
        else:
            parts.append(f"{coeff} * {var}")
    return " + ".join(parts) if parts else "0"


def _resolve_ntt_eval_roots(spec: SimdKernelSpec, n_roots: int) -> list[int]:
    """Derive per-slot NTT evaluation roots exclusively from Lean-exported JSON zetas."""
    q = spec.modulus
    root = spec.root_of_unity % q
    mont_r = spec.mont_r % q
    inv_r = pow(spec.mont_r, -1, q)
    if len(spec.zetas) != n_roots:
        raise ValueError(f"{spec.proc_name}: expected {n_roots} JSON zetas, got {len(spec.zetas)}")
    z0 = spec.zetas[0] % q
    z1 = spec.zetas[1] % q
    # Case 1: JSON already carries direct evaluation roots root^(2*br(i)+1) mod q.
    if z0 == root and pow(z0, n_roots, q) == q - 1:
        return [z % q for z in spec.zetas]
    # Case 2: JSON carries Montgomery-scaled evaluation roots.
    z0_demont = (z0 * inv_r) % q
    if z0_demont == root and pow(z0_demont, n_roots, q) == q - 1:
        return [(z * inv_r) % q for z in spec.zetas]
    # Case 3: JSON carries standard bit-reversed nttZeta table root^br(k) mod q.
    if (z0 == 1 or spec.zetas[0] == 0) and (z1 * z1) % q == q - 1:
        base = [1] + [z % q for z in spec.zetas[1:]]
        return [(z * z * root) % q for z in base]
    # Case 4: JSON carries Montgomery-scaled bit-reversed nttZeta table.
    z1_demont = (z1 * inv_r) % q
    if (z0 == mont_r or spec.zetas[0] == 0) and (z1_demont * z1_demont) % q == q - 1:
        base = [1] + [(z * inv_r) % q for z in spec.zetas[1:]]
        return [(z * z * root) % q for z in base]
    raise ValueError(
        f"{spec.proc_name}: unrecognized Lean zetas table domain (z0={spec.zetas[0]}, z1={spec.zetas[1]})"
    )


def _resolve_basemul_zetas(spec: SimdKernelSpec) -> list[int]:
    """Derive the 64 ML-KEM BaseMul zetas exclusively from Lean-exported JSON zetas."""
    q = spec.modulus
    root = spec.root_of_unity % q
    mont_r = spec.mont_r % q
    inv_r = pow(spec.mont_r, -1, q)
    if len(spec.zetas) == 64:
        if spec.zetas[0] % q == root:
            return [z % q for z in spec.zetas]
        if (spec.zetas[0] * inv_r) % q == root:
            return [(z * inv_r) % q for z in spec.zetas]
    elif len(spec.zetas) == 128:
        if (spec.zetas[0] % q in (0, 1)) and spec.zetas[64] % q == root:
            return [z % q for z in spec.zetas[64:]]
        if (spec.zetas[0] % q in (0, mont_r)) and (spec.zetas[64] * inv_r) % q == root:
            return [(z * inv_r) % q for z in spec.zetas[64:]]
    raise ValueError(
        f"{spec.proc_name}: unsupported BaseMul zetas table (len={len(spec.zetas)})"
    )


def _pow_seq(base: int, length: int, modulus: int, start: int = 1) -> list[int]:
    out: list[int] = []
    cur = start % modulus
    b = base % modulus
    for _ in range(length):
        out.append(cur)
        cur = (cur * b) % modulus
    return out


def _build_algebraic_post(spec: SimdKernelSpec) -> list[str]:
    """Build exact Layer 0 algebraic eqmod postconditions from Lean-exported JSON contracts."""
    q = spec.modulus
    r_mont = spec.mont_r
    eqs: list[str] = []
    if spec.proc_name == "mldsa_pointwise_mont_accum":
        for i in range(256):
            eqs.append(f"eqmod ((out_{i} - dst_{i}) * {r_mont}) (a_{i} * b_{i}) ({q})")
        return eqs
    if spec.proc_name == "mlkem_basemul_accum":
        bm_zetas = _resolve_basemul_zetas(spec)
        for k, z in enumerate(bm_zetas):
            j0, j1, j2, j3 = 4 * k, 4 * k + 1, 4 * k + 2, 4 * k + 3
            eqs.append(f"eqmod ((out_{j0} - acc_{j0}) * {r_mont}) (a_{j0} * b_{j0} + a_{j1} * b_{j1} * {z}) ({q})")
            eqs.append(f"eqmod ((out_{j1} - acc_{j1}) * {r_mont}) (a_{j0} * b_{j1} + a_{j1} * b_{j0}) ({q})")
            eqs.append(f"eqmod ((out_{j2} - acc_{j2}) * {r_mont}) (a_{j2} * b_{j2} - a_{j3} * b_{j3} * {z}) ({q})")
            eqs.append(f"eqmod ((out_{j3} - acc_{j3}) * {r_mont}) (a_{j2} * b_{j3} + a_{j3} * b_{j2}) ({q})")
        return eqs
    if spec.proc_name == "mlkem_ntt":
        eval_roots = _resolve_ntt_eval_roots(spec, 128)
        for k, e in enumerate(eval_roots):
            pows = _pow_seq(e, 128, q)
            t0 = [(pows[j], f"f_{2 * j}") for j in range(128)]
            t1 = [(pows[j], f"f_{2 * j + 1}") for j in range(128)]
            eqs.append(f"eqmod (out_{2 * k}) ({_linear_comb_expr(t0)}) ({q})")
            eqs.append(f"eqmod (out_{2 * k + 1}) ({_linear_comb_expr(t1)}) ({q})")
        return eqs
    if spec.proc_name == "mlkem_intt":
        eval_roots = _resolve_ntt_eval_roots(spec, 128)
        inv_pows = [_pow_seq(pow(e, -1, q), 128, q, start=r_mont) for e in eval_roots]
        for j in range(128):
            t0 = [(inv_pows[k][j], f"f_{2 * k}") for k in range(128)]
            t1 = [(inv_pows[k][j], f"f_{2 * k + 1}") for k in range(128)]
            eqs.append(f"eqmod (out_{2 * j} * 128) ({_linear_comb_expr(t0)}) ({q})")
            eqs.append(f"eqmod (out_{2 * j + 1} * 128) ({_linear_comb_expr(t1)}) ({q})")
        return eqs
    if spec.proc_name == "mldsa_ntt":
        eval_roots = _resolve_ntt_eval_roots(spec, 256)
        for i, e in enumerate(eval_roots):
            pows = _pow_seq(e, 256, q)
            terms = [(pows[j], f"f_{j}") for j in range(256)]
            eqs.append(f"eqmod (out_{i}) ({_linear_comb_expr(terms)}) ({q})")
        return eqs
    if spec.proc_name == "mldsa_intt":
        eval_roots = _resolve_ntt_eval_roots(spec, 256)
        inv_pows = [_pow_seq(pow(e, -1, q), 256, q, start=r_mont) for e in eval_roots]
        for j in range(256):
            terms = [(inv_pows[i][j], f"f_{i}") for i in range(256)]
            eqs.append(f"eqmod (out_{j} * 256) ({_linear_comb_expr(terms)}) ({q})")
        return eqs
    raise ValueError(f"no algebraic postcondition registered for {spec.proc_name}")


class _SimdCLBuilder:
    def __init__(self, spec: SimdKernelSpec) -> None:
        self.spec = spec
        self.elem_bits = 16 if spec.elem_type == "sint16" else 32
        self.elem_bytes = self.elem_bits // 8
        self.q = spec.modulus
        self.r_inv = pow(1 << self.elem_bits, -1, self.q)
        self.stmts: list[str] = []
        self.tmp_id = 0
        self.cut_count = 0
        # Signed native memory slots: param_name -> list of 256 SSA vars of type sint16 or sint32.
        self.mem: dict[str, list[str]] = {
            p: [f"{p}_{i}" for i in range(256)] for p in spec.params
        }
        # Provenance maps enabling exact SMT->Singular bridges:
        #   mulhw_lo[hi_var] = (lo_var, prod_x, prod_y) from VPMULHW
        #   barrett_prod[var] = (qhat_var, q_const) from VPMULLW/VMUL(qhat, 3329)
        #   mont_diff[var] = (prod_var, t_var, q_const) from VSUB/VPSUBQ(a*b, t*q)
        #   wide_prod[var] = (x_var, y_var) from VPMULDQ/VSMULL
        self.mulhw_lo: dict[str, tuple[str, str, str]] = {}
        self.barrett_prod: dict[str, tuple[str, int]] = {}
        self.mont_diff: dict[str, tuple[str, str, int]] = {}
        self.wide_prod: dict[str, tuple[str, str]] = {}
        # Symbolic mod-q linear forms (var -> {input_var: coeff mod q}) and conservative signed
        # interval bounds (var -> (lo, hi)) for per-layer NTT/INTT ecut + rcut directives.
        self.lin: dict[str, dict[str, int] | None] = {}
        self.rng: dict[str, tuple[int, int]] = {}
        for p, (lo, hi) in zip(spec.params, spec.in_bounds):
            for i in range(256):
                self.rng[f"{p}_{i}"] = (lo, hi)
        if len(spec.params) == 1:
            p0 = spec.params[0]
            for i in range(256):
                self.lin[f"{p0}_{i}"] = {f"{p0}_{i}": 1}
        self._dst_written: set[int] = set()
        self._const_val: dict[str, int] = {}

    def _get_rng(self, tok: str) -> tuple[int, int] | None:
        if tok in self.rng:
            return self.rng[tok]
        cv = self._cval(tok)
        if cv is not None:
            return (cv, cv)
        return None

    def fresh(self, prefix: str = "s") -> str:
        self.tmp_id += 1
        return f"{prefix}_{self.tmp_id}"

    def emit(self, s: str) -> None:
        self.stmts.append(f"  {s}")

    def const_s(self, val: int, bits: int) -> str:
        lo, hi = -(1 << (bits - 1)), (1 << (bits - 1)) - 1
        mask = (1 << bits) - 1
        v = val & mask
        if v > hi:
            v -= 1 << bits
        tok = f"({v})@sint{bits}" if v < 0 else f"{v}@sint{bits}"
        self._const_val[tok] = v
        return tok

    def const_u(self, val: int, bits: int) -> str:
        v = val & ((1 << bits) - 1)
        tok = f"{v}@uint{bits}"
        self._const_val[tok] = v
        return tok

    def _cval(self, tok: str) -> int | None:
        if tok in self._const_val:
            return self._const_val[tok]
        if "@" in tok:
            vs, ty = tok.split("@", 1)
            v = int(vs.strip("()"), 0)
            bits = int(ty[4:])
            if ty.startswith("sint"):
                v &= (1 << bits) - 1
                if v >= (1 << (bits - 1)):
                    v -= 1 << bits
            return v
        return None

    def _lin_add(self, a: str, b: str, sign: int = 1) -> dict[str, int] | None:
        la, lb = self.lin.get(a), self.lin.get(b)
        if la is None or lb is None:
            return None
        out = dict(la)
        q = self.q
        for k, v in lb.items():
            nv = (out.get(k, 0) + sign * v) % q
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
        return out

    def _lin_scale(self, a: str, scale_mod_q: int) -> dict[str, int] | None:
        la = self.lin.get(a)
        if la is None:
            return None
        q = self.q
        s = scale_mod_q % q
        if s == 0:
            return {}
        return {k: (v * s) % q for k, v in la.items() if (v * s) % q != 0}

    def load_mem_lanes(self, base_name: str, byte_off: int, n_lanes: int, lane_bits: int) -> list[str]:
        if lane_bits == self.elem_bits:
            idx0 = byte_off // self.elem_bytes
            return [self.mem[base_name][idx0 + i] for i in range(n_lanes)]
        if lane_bits == 32 and self.elem_bits == 16:
            idx0 = byte_off // 2
            out = []
            for i in range(n_lanes):
                lo_s = self.mem[base_name][idx0 + 2 * i]
                hi_s = self.mem[base_name][idx0 + 2 * i + 1]
                lo_u, hi_u, jv, sv = (self.fresh() for _ in range(4))
                self.emit(f"cast {lo_u}@uint16 {lo_s};")
                self.emit(f"cast {hi_u}@uint16 {hi_s};")
                self.emit(f"join {jv}@uint32 {hi_u} {lo_u};")
                self.emit(f"cast {sv}@sint32 {jv};")
                out.append(sv)
            return out
        raise ValueError(f"unsupported load lane_bits={lane_bits} for elem_bits={self.elem_bits}")

    def store_mem_lanes(self, base_name: str, byte_off: int, vals: list[str], lane_bits: int) -> None:
        if lane_bits == self.elem_bits:
            idx0 = byte_off // self.elem_bytes
            for i, v in enumerate(vals):
                self.mem[base_name][idx0 + i] = v
                if base_name == self.spec.params[0]:
                    self._dst_written.add(idx0 + i)
        elif lane_bits == 32 and self.elem_bits == 16:
            idx0 = byte_off // 2
            for i, v in enumerate(vals):
                uv, hi_u, lo_u, hi_s, lo_s = (self.fresh() for _ in range(5))
                self.emit(f"cast {uv}@uint32 {v};")
                self.emit(f"spl {hi_u}@uint16 {lo_u}@uint16 {uv} 16;")
                self.emit(f"cast {lo_s}@sint16 {lo_u};")
                self.emit(f"cast {hi_s}@sint16 {hi_u};")
                self.mem[base_name][idx0 + 2 * i] = lo_s
                self.mem[base_name][idx0 + 2 * i + 1] = hi_s
                if base_name == self.spec.params[0]:
                    self._dst_written.add(idx0 + 2 * i)
                    self._dst_written.add(idx0 + 2 * i + 1)
        else:
            raise ValueError(f"unsupported store lane_bits={lane_bits} for elem_bits={self.elem_bits}")

        # Emit an explicit per-layer cut whenever a full 256-coefficient layer pass completes in memory.
        if base_name == self.spec.params[0] and len(self._dst_written) == 256:
            self._dst_written.clear()
            if len(self.spec.params) == 1:
                self._emit_layer_cut()

    def _emit_layer_cut(self) -> None:
        p0 = self.spec.params[0]
        slots = self.mem[p0]
        if not all(self.lin.get(v) is not None for v in slots):
            return
        self.cut_count += 1
        eqs = []
        for i, v in enumerate(slots):
            lf = self.lin[v]
            assert lf is not None
            terms = [(coeff, name) for name, coeff in sorted(lf.items(), key=lambda kv: int(kv[0].split("_")[1]))]
            eqs.append(f"eqmod ({v}) ({_linear_comb_expr(terms)}) ({self.q})")
        self.emit(f"(* Layer {self.cut_count} algebraic cut for {self.spec.proc_name} *)")
        self.emit(f"ecut and [{', '.join(eqs)}];")
        ty = self.spec.elem_type
        min_v = -(1 << (self.elem_bits - 1))
        max_v = (1 << (self.elem_bits - 1)) - 1
        rpreds: list[str] = []
        for v in slots:
            iv = self._get_rng(v)
            if iv is None:
                rpreds = []
                break
            lo, hi = iv
            if lo < min_v or hi > max_v:
                rpreds = []
                break
            lo_s = f"({lo})@{ty}" if lo < 0 else f"{lo}@{ty}"
            hi_s = f"({hi})@{ty}" if hi < 0 else f"{hi}@{ty}"
            rpreds.append(f"{lo_s} <=s {v}")
            rpreds.append(f"{v} <=s {hi_s}")
        if rpreds:
            self.emit(f"(* Layer {self.cut_count} range cut for {self.spec.proc_name} *)")
            self.emit(f"rcut and [{', '.join(rpreds)}];")

    def add_sub_signed(self, op: str, a: list[str], b: list[str], bits: int) -> list[str]:
        ty = f"sint{bits}"
        out = []
        for x, y in zip(a, b):
            if op == "sub" and bits == 16 and y in self.barrett_prod:
                # Barrett final subtraction: x - low16(qhat * 3329) wraps intermediate at |qhat|=10
                # (10*3329=33290 > 32767) while final (x - qhat*3329) fits in sint16 [-1664, 1664].
                qhat, q_c = self.barrett_prod[y]
                ux, uy, bf, ures, res = (self.fresh() for _ in range(5))
                x32, qh32, qhm, diff32, res32 = (self.fresh() for _ in range(5))
                self.emit(f"cast {ux}@uint16 {x};")
                self.emit(f"cast {uy}@uint16 {y};")
                self.emit(f"subs {bf}@bit {ures}@uint16 {ux} {uy};")
                self.emit(f"cast {res}@sint16 {ures};")
                self.emit(f"vpc {x32}@sint32 {x};")
                self.emit(f"vpc {qh32}@sint32 {qhat};")
                self.emit(f"mul {qhm}@sint32 {qh32} {q_c}@sint32;")
                self.emit(f"sub {diff32}@sint32 {x32} {qhm};")
                self.emit(f"vpc {res32}@sint32 {res};")
                self.emit(f"assert true && {res32} = {diff32};")
                self.emit(f"assume ({res} = {x} - {qhat} * {q_c}) && true;")
                self.lin[res] = self.lin.get(x)
                half_q = self.q // 2
                self.rng[res] = (-half_q, half_q)
                out.append(res)
                continue

            if op == "sub" and bits == 16 and x in self.mulhw_lo and y in self.mulhw_lo:
                # Kyber-CryptoLine Seiler VPMULHW Montgomery subtraction:
                #   x * 65536 + lo1 = a * z,  y * 65536 + lo2 = t * q,  lo1 == lo2.
                lo1, px, py = self.mulhw_lo[x]
                lo2, _, _ = self.mulhw_lo[y]
                res = self.fresh("m")
                self.emit(f"sub {res}@sint16 {x} {y};")
                self.emit(f"assert true && {lo1} = {lo2};")
                self.emit(f"assume ({lo1} = {lo2}) && true;")
                c_py = self._cval(py)
                c_px = self._cval(px)
                if c_py is not None:
                    self.lin[res] = self._lin_scale(px, (c_py * self.r_inv) % self.q)
                elif c_px is not None:
                    self.lin[res] = self._lin_scale(py, (c_px * self.r_inv) % self.q)
                self.rng[res] = (-(self.q - 1), self.q - 1)
                out.append(res)
                continue

            v = self.fresh("v")
            self.emit(f"{op} {v}@{ty} {x} {y};")
            if op == "sub" and x in self.wide_prod and y in self.wide_prod:
                ya, yb = self.wide_prod[y]
                if self._cval(ya) == self.q or self._cval(yb) == self.q:
                    self.mont_diff[v] = (x, y, self.q)
            self.lin[v] = self._lin_add(x, y, 1 if op == "add" else -1)
            rx, ry = self._get_rng(x), self._get_rng(y)
            if rx is not None and ry is not None:
                if op == "add":
                    self.rng[v] = (rx[0] + ry[0], rx[1] + ry[1])
                else:
                    self.rng[v] = (rx[0] - ry[1], rx[1] - ry[0])
            out.append(v)
        return out

    def mul_low_signed(self, a: list[str], b: list[str], bits: int) -> list[str]:
        out = []
        for x, y in zip(a, b):
            if bits == 32 and self.elem_bits == 16:
                # Widened 16-bit operands multiplied in 32-bit signed lanes (e.g. NEON ML-KEM INTT):
                # exact non-overflowing signed product directly visible to Singular.
                res = self.fresh("p")
                self.emit(f"mul {res}@sint32 {x} {y};")
                self.wide_prod[res] = (x, y)
                out.append(res)
                continue
            prod, hi, lo, res = (self.fresh() for _ in range(4))
            self.emit(f"mulj {prod}@sint{bits * 2} {x} {y};")
            self.emit(f"spl {hi}@sint{bits} {lo}@uint{bits} {prod} {bits};")
            self.emit(f"cast {res}@sint{bits} {lo};")
            cy = self._cval(y)
            cx = self._cval(x)
            if bits == 16 and cy == self.q:
                self.barrett_prod[res] = (x, self.q)
            elif bits == 16 and cx == self.q:
                self.barrett_prod[res] = (y, self.q)
            out.append(res)
        return out

    def mulhw_s16(self, a: list[str], b: list[str]) -> list[str]:
        out = []
        for x, y in zip(a, b):
            prod, hi, lo = (self.fresh() for _ in range(3))
            self.emit(f"mulj {prod}@sint32 {x} {y};")
            self.emit(f"spl {hi}@sint16 {lo}@uint16 {prod} 16;")
            self.mulhw_lo[hi] = (lo, x, y)
            out.append(hi)
        return out

    def smull_lanes(self, a: list[str], b: list[str], in_bits: int) -> list[str]:
        out_bits = in_bits * 2
        out = []
        for x, y in zip(a, b):
            prod = self.fresh("p")
            self.emit(f"mulj {prod}@sint{out_bits} {x} {y};")
            self.wide_prod[prod] = (x, y)
            out.append(prod)
        return out

    def sraw_lanes(self, a: list[str], shift: int, bits: int) -> list[str]:
        out = []
        for x in a:
            sh, disc = self.fresh("sa"), self.fresh("sd")
            self.emit(f"sars {sh}@sint{bits} {disc}@uint{shift} {x} {shift};")
            out.append(sh)
        return out

    def shrn_signed_lanes(self, a: list[str], shift: int, in_bits: int) -> list[str]:
        out_bits = in_bits // 2
        out = []
        for x in a:
            if shift == out_bits:
                hi, lo = self.fresh("mh"), self.fresh("ml")
                self.emit(f"spl {hi}@sint{out_bits} {lo}@uint{out_bits} {x} {shift};")
                if x in self.mont_diff:
                    # Montgomery exact division by 2^W: bridge lo == 0 from SMT into Singular!
                    self.emit(f"assert true && {lo} = 0@uint{out_bits};")
                    self.emit(f"assume ({lo} = 0) && true;")
                    p_var, _, _ = self.mont_diff[x]
                    px, py = self.wide_prod[p_var]
                    c_py, c_px = self._cval(py), self._cval(px)
                    if c_py is not None:
                        self.lin[hi] = self._lin_scale(px, (c_py * self.r_inv) % self.q)
                    elif c_px is not None:
                        self.lin[hi] = self._lin_scale(py, (c_px * self.r_inv) % self.q)
                    self.rng[hi] = (-(self.q - 1), self.q - 1)
                out.append(hi)
            else:
                sh, disc, hi, lo, res = (self.fresh() for _ in range(5))
                self.emit(f"sars {sh}@sint{in_bits} {disc}@uint{shift} {x} {shift};")
                self.emit(f"spl {hi}@sint{in_bits - out_bits} {lo}@uint{out_bits} {sh} {out_bits};")
                self.emit(f"cast {res}@sint{out_bits} {lo};")
                out.append(res)
        return out

    def sxtl_signed_lanes(self, a: list[str], in_bits: int) -> list[str]:
        out_bits = in_bits * 2
        out = []
        for x in a:
            ex = self.fresh("sx")
            self.emit(f"vpc {ex}@sint{out_bits} {x};")
            if x in self.lin:
                self.lin[ex] = self.lin[x]
            rx = self._get_rng(x)
            if rx is not None:
                self.rng[ex] = rx
            cx = self._cval(x)
            if cx is not None:
                self._const_val[ex] = cx
            out.append(ex)
        return out

    def finalize_proc(self, arch: str, symbol: str) -> str:
        dst_name = self.spec.params[0]
        # P_arch identity permutation binding: expose final dst coefficients as out_0..out_255.
        for i in range(256):
            self.emit(f"mov out_{i}@{self.spec.elem_type} {self.mem[dst_name][i]};")

        param_decls = [
            f"{self.spec.elem_type} {p}_{i}"
            for p in self.spec.params
            for i in range(256)
        ]
        pre_preds = []
        for p, (lo, hi) in zip(self.spec.params, self.spec.in_bounds):
            for i in range(256):
                pre_preds.append(f"({lo})@{self.spec.elem_type} <=s {p}_{i}")
                pre_preds.append(f"{p}_{i} <=s ({hi})@{self.spec.elem_type}")

        post_preds = []
        if self.spec.out_bounds is not None:
            olo, ohi = self.spec.out_bounds
            for i in range(256):
                post_preds.append(f"({olo})@{self.spec.elem_type} <=s out_{i}")
                post_preds.append(f"out_{i} <=s ({ohi})@{self.spec.elem_type}")
        elif self.spec.proc_name == "mldsa_pointwise_mont_accum":
            q = self.spec.modulus
            for i in range(256):
                self.emit(f"vpc dst64_{i}@sint64 dst_{i};")
                self.emit(f"vpc out64_{i}@sint64 out_{i};")
                self.emit(f"sub lo64_{i}@sint64 dst64_{i} {q}@sint64;")
                self.emit(f"add hi64_{i}@sint64 dst64_{i} {q}@sint64;")
                post_preds.append(f"lo64_{i} <s out64_{i}")
                post_preds.append(f"out64_{i} <s hi64_{i}")
        else:
            raise ValueError(f"missing out_bounds policy for {self.spec.proc_name}")

        alg_eqs = _build_algebraic_post(self.spec)
        ebexp = f"and [{', '.join(alg_eqs)}]"
        lines = [
            f"(* Auto-lifted Tier C {arch} SIMD assembly from linked ELF: {symbol} *)",
            "(* P_arch lane layout: identity bit-reversed FIPS 203/204 ordering [0..255] *)",
            f"proc {self.spec.proc_name}_{arch} ({', '.join(param_decls)}) =",
            "{",
            f"  true && and [{', '.join(pre_preds)}]",
            "}",
            *self.stmts,
            "{",
            f"  {ebexp} && and [{', '.join(post_preds)}]",
            "}",
        ]
        return "\n".join(lines) + "\n"


def _extract_amd64_rip_vaddr(pc: int, raw_hex: str) -> int:
    raw = bytes.fromhex(raw_hex)
    disp = struct.unpack_from("<i", raw, len(raw) - 4)[0]
    next_pc = pc + len(raw)
    return next_pc + disp


def _vec_as_signed_bits(b: _SimdCLBuilder, vec: tuple[int, list[str]], target_bits: int) -> list[str]:
    cur_bits, lanes = vec
    if cur_bits == target_bits:
        return lanes
    if cur_bits == 32 and target_bits == 64:
        out = []
        for i in range(0, len(lanes), 2):
            u0, u1, jv, sv = (b.fresh() for _ in range(4))
            b.emit(f"cast {u0}@uint32 {lanes[i]};")
            b.emit(f"cast {u1}@uint32 {lanes[i + 1]};")
            b.emit(f"join {jv}@uint64 {u1} {u0};")
            b.emit(f"cast {sv}@sint64 {jv};")
            out.append(sv)
        return out
    if cur_bits == 64 and target_bits == 32:
        out = []
        for x in lanes:
            if x in b.mont_diff:
                hi_s, lo_u, lo_s = b.fresh("mh"), b.fresh("ml"), b.fresh("ms")
                b.emit(f"spl {hi_s}@sint32 {lo_u}@uint32 {x} 32;")
                b.emit(f"assert true && {lo_u} = 0@uint32;")
                b.emit(f"assume ({lo_u} = 0) && true;")
                b.emit(f"cast {lo_s}@sint32 {lo_u};")
                p_var, _, _ = b.mont_diff[x]
                px, py = b.wide_prod[p_var]
                c_py, c_px = b._cval(py), b._cval(px)
                if c_py is not None:
                    b.lin[hi_s] = b._lin_scale(px, (c_py * b.r_inv) % b.q)
                elif c_px is not None:
                    b.lin[hi_s] = b._lin_scale(py, (c_px * b.r_inv) % b.q)
                b.rng[hi_s] = (-(b.q - 1), b.q - 1)
                out.extend([lo_s, hi_s])
            else:
                uv, hi_u, lo_u, hi_s, lo_s = (b.fresh() for _ in range(5))
                b.emit(f"cast {uv}@uint64 {x};")
                b.emit(f"spl {hi_u}@uint32 {lo_u}@uint32 {uv} 32;")
                b.emit(f"cast {lo_s}@sint32 {lo_u};")
                b.emit(f"cast {hi_s}@sint32 {hi_u};")
                out.extend([lo_s, hi_s])
        return out
    if cur_bits == 16 and target_bits == 32:
        out = []
        for i in range(0, len(lanes), 2):
            u0, u1, jv, sv = (b.fresh() for _ in range(4))
            b.emit(f"cast {u0}@uint16 {lanes[i]};")
            b.emit(f"cast {u1}@uint16 {lanes[i + 1]};")
            b.emit(f"join {jv}@uint32 {u1} {u0};")
            b.emit(f"cast {sv}@sint32 {jv};")
            out.append(sv)
        return out
    if cur_bits == 32 and target_bits == 16:
        out = []
        for x in lanes:
            uv, hi_u, lo_u, hi_s, lo_s = (b.fresh() for _ in range(5))
            b.emit(f"cast {uv}@uint32 {x};")
            b.emit(f"spl {hi_u}@uint16 {lo_u}@uint16 {uv} 16;")
            b.emit(f"cast {lo_s}@sint16 {lo_u};")
            b.emit(f"cast {hi_s}@sint16 {hi_u};")
            out.extend([lo_s, hi_s])
        return out
    if cur_bits == 64 and target_bits == 16:
        return _vec_as_signed_bits(b, (32, _vec_as_signed_bits(b, vec, 32)), 16)
    if cur_bits == 16 and target_bits == 64:
        return _vec_as_signed_bits(b, (32, _vec_as_signed_bits(b, vec, 32)), 64)
    raise ValueError(f"unsupported signed vector reinterpret {cur_bits} -> {target_bits}")


def _reg_num_amd64(tok: str) -> tuple[str, int]:
    t = tok.strip().upper()
    if t.startswith(("Y", "X")) and t[1:].isdigit():
        return t[0], int(t[1:])
    raise ValueError(f"expected XMM/YMM register, got {tok!r}")


def lift_simd_amd64(
    elf: Elf64Image,
    symbol: str,
    insns: list,
    contracts_path: str | Path | None = None,
) -> str:
    short = symbol.rsplit(".", 1)[-1]
    if short == "abi0":
        short = symbol.rsplit(".", 2)[-2]
    spec = load_simd_spec(short, contracts_path=contracts_path)
    abi_insns = _to_abi_tuples(insns)
    elf_abi_check.verify_raw_elf_bytes(elf.read_bytes, abi_insns, "amd64", symbol)
    elf_abi_check.verify_abi_bounds(abi_insns, "amd64", spec.abi_spec, symbol)
    b = _SimdCLBuilder(spec)

    ptr_regs: dict[str, tuple[str, object]] = {}
    # Vector state: idx 0..15 -> (lane_bits, list[str]) of signed lanes (or raw bytes for shufSwap).
    vecs: dict[int, tuple[int, list[str]]] = {}
    raw_masks: dict[int, list[int]] = {}
    clean_ymms: set[int] = set()
    saw_vzeroupper = False

    def write_vec(dst: int, val: tuple[int, list[str]], is_zero: bool = False) -> None:
        nonlocal saw_vzeroupper
        vecs[dst] = val
        raw_masks.pop(dst, None)
        if is_zero:
            clean_ymms.add(dst)
        else:
            clean_ymms.discard(dst)
        saw_vzeroupper = False

    for pc, raw_hex, op, ops in abi_insns:
        if "morestack" in ops.lower():
            raise ValueError(f"forbidden morestack in {symbol}")
        if op in ("RET", "NOP"):
            continue
        if op == "VZEROUPPER":
            saw_vzeroupper = True
            continue
        parts = [p.strip() for p in ops.split(",")] if ops else []

        if op == "MOVQ":
            disp, base = _parse_mem_amd64(parts[0])
            if base != "SP" or disp not in spec.param_slots:
                raise ValueError(f"unexpected MOVQ base {parts[0]} in {symbol}")
            ptr_regs[parts[1].upper()] = ("param", spec.param_slots[disp])
            continue

        if op == "LEAQ":
            vaddr = _extract_amd64_rip_vaddr(pc, raw_hex)
            ptr_regs[parts[1].upper()] = ("rodata", vaddr)
            continue

        if op in ("VPBROADCASTW", "VPBROADCASTD"):
            bits = 16 if op == "VPBROADCASTW" else 32
            vaddr = _extract_amd64_rip_vaddr(pc, raw_hex)
            val = _sval(elf.read_bytes(vaddr, bits // 8))
            kind, dst = _reg_num_amd64(parts[1])
            n_lanes = (256 if kind == "Y" else 128) // bits
            write_vec(dst, (bits, [b.const_s(val, bits)] * n_lanes))
            continue

        if op in ("VMOVDQU", "VMOVQ", "VMOVD"):
            is_load = parts[1].upper().startswith(("X", "Y"))
            if is_load:
                kind, dst = _reg_num_amd64(parts[1])
                if "(" not in parts[0]:
                    # RIP-relative RODATA shuffle mask (e.g. VMOVDQU shufSwap<>(SB), Y9)
                    vaddr = _extract_amd64_rip_vaddr(pc, raw_hex)
                    nbytes = 32 if kind == "Y" else 16
                    raw = list(elf.read_bytes(vaddr, nbytes))
                    write_vec(dst, (8, [b.const_u(x, 8) for x in raw]))
                    raw_masks[dst] = raw
                    continue
                disp, base = _parse_mem_amd64(parts[0])
                pk, pv = ptr_regs[base]
                nbytes = {"VMOVDQU": 32 if kind == "Y" else 16, "VMOVQ": 8, "VMOVD": 4}[op]
                if pk == "rodata":
                    raw = elf.read_bytes(int(pv) + disp, nbytes)
                    eb = b.elem_bytes
                    lanes = [b.const_s(_sval(raw[i : i + eb]), b.elem_bits) for i in range(0, nbytes, eb)]
                    write_vec(dst, (b.elem_bits, lanes))
                else:
                    n_lanes = nbytes // b.elem_bytes
                    write_vec(dst, (b.elem_bits, b.load_mem_lanes(str(pv), disp, n_lanes, b.elem_bits)))
            else:
                kind, src = _reg_num_amd64(parts[0])
                disp, base = _parse_mem_amd64(parts[1])
                pk, pv = ptr_regs[base]
                if pk != "param":
                    raise ValueError(f"store to non-param {base} in {symbol}")
                nbytes = {"VMOVDQU": 32 if kind == "Y" else 16, "VMOVQ": 8, "VMOVD": 4}[op]
                n_lanes = nbytes // b.elem_bytes
                lanes = _vec_as_signed_bits(b, vecs[src], b.elem_bits)[:n_lanes]
                b.store_mem_lanes(str(pv), disp, lanes, b.elem_bits)
            continue

        if op == "VMOVDQA":
            _, src = _reg_num_amd64(parts[0])
            _, dst = _reg_num_amd64(parts[1])
            write_vec(dst, vecs[src], is_zero=(src in clean_ymms))
            if src in raw_masks:
                raw_masks[dst] = raw_masks[src]
            continue

        if op == "VPXOR":
            kind, dst = _reg_num_amd64(parts[2])
            _, src2 = _reg_num_amd64(parts[1])
            _, src1 = _reg_num_amd64(parts[0])
            if src1 == src2 == dst:
                write_vec(dst, (64, [b.const_s(0, 64)] * (4 if kind == "Y" else 2)), is_zero=True)
                continue
            raise ValueError(f"unexpected non-zeroing VPXOR {ops} in {symbol}")

        if op in ("VPADDW", "VPSUBW", "VPMULLW", "VPMULHW", "VPADDD", "VPSUBD", "VPMULLD", "VPSUBQ"):
            bits = 16 if op.endswith("W") else (32 if op.endswith("D") else 64)
            _, dst = _reg_num_amd64(parts[2])
            _, src2 = _reg_num_amd64(parts[1])
            _, src1 = _reg_num_amd64(parts[0])
            a_l = _vec_as_signed_bits(b, vecs[src2], bits)
            b_l = _vec_as_signed_bits(b, vecs[src1], bits)
            n_lanes = min(len(a_l), len(b_l))
            a_l, b_l = a_l[:n_lanes], b_l[:n_lanes]
            if op == "VPMULHW":
                res = b.mulhw_s16(a_l, b_l)
            elif "MUL" in op:
                res = b.mul_low_signed(a_l, b_l, bits)
            else:
                res = b.add_sub_signed("add" if "ADD" in op else "sub", a_l, b_l, bits)
            write_vec(dst, (bits, res))
            continue

        if op == "VPMULDQ":
            _, dst = _reg_num_amd64(parts[2])
            _, src2 = _reg_num_amd64(parts[1])
            _, src1 = _reg_num_amd64(parts[0])
            a32 = _vec_as_signed_bits(b, vecs[src2], 32)
            b32 = _vec_as_signed_bits(b, vecs[src1], 32)
            n_even = min(len(a32), len(b32))
            if n_even % 2 == 1:
                a32 = a32 + [b.const_s(0, 32)]
                b32 = b32 + [b.const_s(0, 32)]
            ev_a = [a32[i] for i in range(0, len(a32), 2)]
            ev_b = [b32[i] for i in range(0, len(b32), 2)]
            write_vec(dst, (64, b.smull_lanes(ev_a, ev_b, 32)))
            continue

        if op == "VPSRAW":
            cnt = int(parts[0].lstrip("$"), 0)
            _, src = _reg_num_amd64(parts[1])
            _, dst = _reg_num_amd64(parts[2])
            a16 = _vec_as_signed_bits(b, vecs[src], 16)
            write_vec(dst, (16, b.sraw_lanes(a16, cnt, 16)))
            continue

        if op == "VPSRLQ":
            cnt = int(parts[0].lstrip("$"), 0)
            _, src = _reg_num_amd64(parts[1])
            _, dst = _reg_num_amd64(parts[2])
            cur_bits, lanes = vecs[src]
            if cnt != 32:
                raise ValueError(f"unsupported VPSRLQ shift {cnt} in {symbol}")
            if cur_bits == 32:
                # Shifting packed 32-bit lanes right by 32 within each 64-bit lane is a pure lane permutation:
                # [a0, a1, a2, a3, ...] -> [a1, 0, a3, 0, ...], preserving exact sint32 variables.
                padded = list(lanes) + ([b.const_s(0, 32)] if len(lanes) % 2 == 1 else [])
                out32: list[str] = []
                for i in range(0, len(padded), 2):
                    out32.extend([padded[i + 1], b.const_s(0, 32)])
                write_vec(dst, (32, out32))
            elif cur_bits == 64:
                # Extracting high 32-bit signed quotient from 64-bit Montgomery diff via spl (zero shr!).
                hi32 = b.shrn_signed_lanes(lanes, 32, 64)
                out32 = []
                for h in hi32:
                    out32.extend([h, b.const_s(0, 32)])
                write_vec(dst, (32, out32))
            else:
                raise ValueError(f"unsupported VPSRLQ source width {cur_bits} in {symbol}")
            continue

        if op == "VPSHUFB":
            # Pure 16-bit lane permutation when mask permutes aligned 2-byte pairs (e.g. shufSwap).
            _, mask_r = _reg_num_amd64(parts[0])
            _, src_r = _reg_num_amd64(parts[1])
            _, dst_r = _reg_num_amd64(parts[2])
            mask = raw_masks.get(mask_r)
            if mask is None:
                raise ValueError(f"VPSHUFB requires constant RODATA mask in {symbol}")
            src16 = _vec_as_signed_bits(b, vecs[src_r], 16)
            out16: list[str] = []
            for block in range(0, len(src16), 8):
                for j in range(8):
                    m0 = mask[block * 2 + 2 * j]
                    m1 = mask[block * 2 + 2 * j + 1]
                    if (m0 & 0x80) and (m1 & 0x80):
                        out16.append(b.const_s(0, 16))
                    elif (m0 & 0x80) == 0 and (m1 & 0x80) == 0 and ((m0 & 0x0F) & 1) == 0 and (m1 & 0x0F) == (m0 & 0x0F) + 1:
                        out16.append(src16[block + ((m0 & 0x0F) // 2)])
                    else:
                        raise ValueError(f"unaligned VPSHUFB mask pair ({m0}, {m1}) in {symbol}")
            write_vec(dst_r, (16, out16))
            continue

        if op in ("VPBLENDW", "VPBLENDD"):
            bits = 16 if op == "VPBLENDW" else 32
            imm = int(parts[0].lstrip("$"), 0)
            _, src2 = _reg_num_amd64(parts[1])  # bit=1 -> src2 (rm)
            _, src1 = _reg_num_amd64(parts[2])  # bit=0 -> src1 (vvvv)
            _, dst = _reg_num_amd64(parts[3])
            a_l = _vec_as_signed_bits(b, vecs[src1], bits)
            b_l = _vec_as_signed_bits(b, vecs[src2], bits)
            n_lanes = min(len(a_l), len(b_l))
            out = [b_l[i] if ((imm >> (i % 8)) & 1) else a_l[i] for i in range(n_lanes)]
            write_vec(dst, (bits, out))
            continue

        raise ValueError(f"unsupported amd64 SIMD instruction {op} {ops} in {symbol}")

    if not saw_vzeroupper or clean_ymms != set(range(16)):
        dirty = sorted(set(range(16)) - clean_ymms)
        raise ValueError(
            f"missing live Y0..Y15 VPXOR + VZEROUPPER epilogue in {symbol} "
            f"(saw_vzeroupper={saw_vzeroupper}, dirty_ymms={dirty})"
        )
    return b.finalize_proc("amd64", symbol)


def _parse_arm64_vspec(tok: str) -> tuple[int, str, int]:
    """Parse V26.H8 / V4.S4 / V28.H[0] -> (vreg_num, lane_kind, count_or_idx)."""
    t = tok.strip().upper()
    if t.startswith("["):
        t = t[1:]
    if t.endswith("]") and "[" not in t:
        t = t[:-1]
    t = t.strip()
    m = re.match(r"^V(\d+)\.([BHSD])(\d+|\[(\d+)\])$", t)
    if not m:
        raise ValueError(f"unsupported arm64 vector operand {tok!r}")
    vnum = int(m.group(1))
    kind = m.group(2)
    cnt = int(m.group(4)) if m.group(4) is not None else int(m.group(3))
    return vnum, kind, cnt


_ARM_KIND_BITS = {"B": 8, "H": 16, "S": 32, "D": 64}


def lift_simd_arm64(
    elf: Elf64Image,
    symbol: str,
    insns: list,
    contracts_path: str | Path | None = None,
) -> str:
    short = symbol.rsplit(".", 1)[-1]
    if short == "abi0":
        short = symbol.rsplit(".", 2)[-2]
    spec = load_simd_spec(short, contracts_path=contracts_path)
    abi_insns = _to_abi_tuples(insns)
    elf_abi_check.verify_raw_elf_bytes(elf.read_bytes, abi_insns, "arm64", symbol)
    elf_abi_check.verify_abi_bounds(abi_insns, "arm64", spec.abi_spec, symbol)
    b = _SimdCLBuilder(spec)

    gp: dict[str, tuple[str, object, int]] = {}
    vecs: dict[int, tuple[int, list[str]]] = {}
    raw_const_d0: dict[int, int] = {}
    clean_vs: set[int] = set()

    def write_vec(dst: int, val: tuple[int, list[str]], is_zero: bool = False) -> None:
        vecs[dst] = val
        raw_const_d0.pop(dst, None)
        if is_zero:
            clean_vs.add(dst)
        else:
            clean_vs.discard(dst)

    for pc, _raw_hex, op, ops in abi_insns:
        if "morestack" in ops.lower():
            raise ValueError(f"forbidden morestack in {symbol}")
        if op in ("RET", "NOP"):
            continue
        parts = [p.strip() for p in ops.split(",")] if ops else []

        if op == "MOVD":
            src, dst = parts[0], parts[1].upper()
            if src.startswith("$"):
                gp[dst] = ("const", "", int(src[1:], 0))
            elif "(RSP)" in src:
                off = int(src.split("(")[0], 0)
                if off not in spec.param_slots:
                    raise ValueError(f"unexpected arm64 RSP slot offset {off} in {symbol}")
                gp[dst] = ("param", spec.param_slots[off], 0)
            else:
                gp[dst] = gp[src.upper()]
            continue

        if op == "MOVK":
            m = re.match(r"^\$\((\d+)<<(\d+)\)$", parts[0].replace(" ", ""))
            imm, shift = (int(m.group(1)), int(m.group(2))) if m else (int(parts[0].lstrip("$"), 0), 0)
            dst = parts[1].upper()
            _, _, cur = gp[dst]
            val = (cur & ~(0xFFFF << shift)) | ((imm & 0xFFFF) << shift)
            gp[dst] = ("const", "", val)
            continue

        if op == "ADRP":
            imm = int(parts[0].split("(")[0], 0)
            base_page = (pc & ~0xFFF) + imm
            gp[parts[1].upper()] = ("rodata", "", base_page)
            continue

        if op == "ADD":
            imm = int(parts[0].lstrip("$"), 0)
            src, dst = parts[1].upper(), parts[2].upper()
            kind, name, off = gp[src]
            gp[dst] = (kind, name, off + imm)
            continue

        if op == "VMOV":
            if parts[0].upper().startswith("V"):
                snum, _, _ = _parse_arm64_vspec(parts[0])
                dnum, _, _ = _parse_arm64_vspec(parts[1])
                write_vec(dnum, vecs[snum], is_zero=(snum in clean_vs))
                if snum in raw_const_d0:
                    raw_const_d0[dnum] = raw_const_d0[snum]
                continue
            _, _, val = gp[parts[0].upper()]
            vnum, _, _ = _parse_arm64_vspec(parts[1])
            write_vec(vnum, (64, [b.const_s(val, 64), b.const_s(0, 64)]))
            raw_const_d0[vnum] = val
            continue

        if op == "VDUP":
            snum, _, sidx = _parse_arm64_vspec(parts[0])
            dnum, dkind, dcnt = _parse_arm64_vspec(parts[1])
            bits = _ARM_KIND_BITS[dkind]
            if snum in raw_const_d0 and sidx == 0:
                val = raw_const_d0[snum]
                write_vec(dnum, (bits, [b.const_s(val, bits)] * dcnt))
                continue
            lanes = _vec_as_signed_bits(b, vecs[snum], bits)
            write_vec(dnum, (bits, [lanes[sidx]] * dcnt), is_zero=(snum in clean_vs))
            continue

        if op == "VLD1R":
            reg = parts[0].strip("()").upper()
            vnum, kind, cnt = _parse_arm64_vspec(parts[1])
            bits = _ARM_KIND_BITS[kind]
            pk, _, off = gp[reg]
            if pk != "rodata":
                raise ValueError(f"VLD1R from non-rodata {reg} in {symbol}")
            val = _sval(elf.read_bytes(off, bits // 8))
            write_vec(vnum, (bits, [b.const_s(val, bits)] * cnt))
            continue

        if op == "VLD1":
            m = re.match(r"^\(([A-Z0-9]+)\),\s*\[([^\]]+)\]$", ops)
            if not m:
                raise ValueError(f"malformed VLD1 {ops} in {symbol}")
            reg = m.group(1)
            vspecs = [s.strip() for s in m.group(2).split(",")]
            pk, pname, off = gp[reg]
            cur_off = off
            for vs in vspecs:
                vnum, kind, cnt = _parse_arm64_vspec(vs)
                bits = _ARM_KIND_BITS[kind]
                eb = bits // 8
                if pk == "rodata":
                    raw = elf.read_bytes(cur_off, cnt * eb)
                    lanes = [b.const_s(_sval(raw[i : i + eb]), bits) for i in range(0, cnt * eb, eb)]
                else:
                    lanes = b.load_mem_lanes(str(pname), cur_off, cnt, bits)
                write_vec(vnum, (bits, lanes))
                cur_off += cnt * eb
            continue

        if op == "VLD2":
            m = re.match(r"^\(([A-Z0-9]+)\),\s*\[([^\]]+)\]$", ops)
            if not m:
                raise ValueError(f"malformed VLD2 {ops} in {symbol}")
            reg = m.group(1)
            vspecs = [s.strip() for s in m.group(2).split(",")]
            v0, k0, c0 = _parse_arm64_vspec(vspecs[0])
            v1, _, _ = _parse_arm64_vspec(vspecs[1])
            bits = _ARM_KIND_BITS[k0]
            pk, pname, off = gp[reg]
            if pk != "param":
                raise ValueError(f"VLD2 from non-param {reg} in {symbol}")
            if bits == 32 and b.elem_bits == 16:
                # VLD2.S2 on int16 array deinterleaves contiguous 2xint16 pairs directly without cast/join.
                raw16 = b.load_mem_lanes(str(pname), off, 4 * c0, 16)
                l0, l1 = [], []
                for i in range(c0):
                    l0.extend([raw16[4 * i], raw16[4 * i + 1]])
                    l1.extend([raw16[4 * i + 2], raw16[4 * i + 3]])
                write_vec(v0, (16, l0))
                write_vec(v1, (16, l1))
            else:
                interleaved = b.load_mem_lanes(str(pname), off, 2 * c0, bits)
                write_vec(v0, (bits, [interleaved[2 * i] for i in range(c0)]))
                write_vec(v1, (bits, [interleaved[2 * i + 1] for i in range(c0)]))
            continue

        if op == "VST1":
            m = re.match(r"^\[([^\]]+)\],\s*\(([A-Z0-9]+)\)$", ops)
            if not m:
                raise ValueError(f"malformed VST1 {ops} in {symbol}")
            vspecs = [s.strip() for s in m.group(1).split(",")]
            reg = m.group(2)
            pk, pname, off = gp[reg]
            if pk != "param":
                raise ValueError(f"VST1 to non-param {reg} in {symbol}")
            cur_off = off
            for vs in vspecs:
                vnum, kind, cnt = _parse_arm64_vspec(vs)
                bits = _ARM_KIND_BITS[kind]
                lanes = _vec_as_signed_bits(b, vecs[vnum], bits)[:cnt]
                b.store_mem_lanes(str(pname), cur_off, lanes, bits)
                cur_off += cnt * (bits // 8)
            continue

        if op == "VST2":
            m = re.match(r"^\(([A-Z0-9]+)\),\s*\[([^\]]+)\]$", ops)
            if m:
                reg, vlist = m.group(1), m.group(2)
            else:
                m2 = re.match(r"^\[([^\]]+)\],\s*\(([A-Z0-9]+)\)$", ops)
                if not m2:
                    raise ValueError(f"malformed VST2 {ops} in {symbol}")
                vlist, reg = m2.group(1), m2.group(2)
            vspecs = [s.strip() for s in vlist.split(",")]
            v0, k0, c0 = _parse_arm64_vspec(vspecs[0])
            v1, _, _ = _parse_arm64_vspec(vspecs[1])
            bits = _ARM_KIND_BITS[k0]
            pk, pname, off = gp[reg]
            if pk != "param":
                raise ValueError(f"VST2 to non-param {reg} in {symbol}")
            if bits == 32 and b.elem_bits == 16:
                l0 = _vec_as_signed_bits(b, vecs[v0], 16)[: 2 * c0]
                l1 = _vec_as_signed_bits(b, vecs[v1], 16)[: 2 * c0]
                interleaved = []
                for i in range(c0):
                    interleaved.extend([l0[2 * i], l0[2 * i + 1], l1[2 * i], l1[2 * i + 1]])
                b.store_mem_lanes(str(pname), off, interleaved, 16)
            else:
                l0 = _vec_as_signed_bits(b, vecs[v0], bits)[:c0]
                l1 = _vec_as_signed_bits(b, vecs[v1], bits)[:c0]
                interleaved = []
                for a_i, b_i in zip(l0, l1):
                    interleaved.extend([a_i, b_i])
                b.store_mem_lanes(str(pname), off, interleaved, bits)
            continue

        if op == "VEOR":
            s1, _, _ = _parse_arm64_vspec(parts[0])
            s2, _, _ = _parse_arm64_vspec(parts[1])
            dn, _, _ = _parse_arm64_vspec(parts[2])
            if s1 == s2 == dn:
                write_vec(dn, (64, [b.const_s(0, 64), b.const_s(0, 64)]), is_zero=True)
                continue
            raise ValueError(f"unexpected non-zeroing VEOR {ops} in {symbol}")

        if op == "VORR":
            s1, _, _ = _parse_arm64_vspec(parts[0])
            s2, _, _ = _parse_arm64_vspec(parts[1])
            dn, _, _ = _parse_arm64_vspec(parts[2])
            if s1 == s2:
                write_vec(dn, vecs[s1], is_zero=(s1 in clean_vs))
                continue
            raise ValueError(f"unexpected VORR {ops} in {symbol}")

        if op in ("VADD", "VSUB", "VMUL"):
            # Plan 9 ARM64: VSUB Rm, Rn, Rd => Rd = Rn - Rm
            s1, k1, c1 = _parse_arm64_vspec(parts[0])
            s2, _, _ = _parse_arm64_vspec(parts[1])
            dn, _, _ = _parse_arm64_vspec(parts[2])
            bits = _ARM_KIND_BITS[k1]
            a_l = _vec_as_signed_bits(b, vecs[s2], bits)[:c1]
            b_l = _vec_as_signed_bits(b, vecs[s1], bits)[:c1]
            if op == "VMUL":
                write_vec(dn, (bits, b.mul_low_signed(a_l, b_l, bits)))
            else:
                write_vec(dn, (bits, b.add_sub_signed("add" if op == "VADD" else "sub", a_l, b_l, bits)))
            continue

        if op in ("VSMULL", "VSMULL2"):
            s1, k1, c1 = _parse_arm64_vspec(parts[0])
            s2, _, _ = _parse_arm64_vspec(parts[1])
            dn, dk, _ = _parse_arm64_vspec(parts[2])
            in_bits = _ARM_KIND_BITS[k1]
            out_bits = _ARM_KIND_BITS[dk]
            l1 = _vec_as_signed_bits(b, vecs[s1], in_bits)
            l2 = _vec_as_signed_bits(b, vecs[s2], in_bits)
            half = c1 // 2 if op == "VSMULL2" else c1
            lo_idx = half if op == "VSMULL2" else 0
            write_vec(dn, (out_bits, b.smull_lanes(l2[lo_idx : lo_idx + half], l1[lo_idx : lo_idx + half], in_bits)))
            continue

        if op in ("VSHRN", "VSHRN2"):
            shift = int(parts[0].lstrip("$"), 0)
            sn, sk, sc = _parse_arm64_vspec(parts[1])
            dn, dk, _ = _parse_arm64_vspec(parts[2])
            in_bits = _ARM_KIND_BITS[sk]
            out_bits = _ARM_KIND_BITS[dk]
            src_l = _vec_as_signed_bits(b, vecs[sn], in_bits)[:sc]
            narrow = b.shrn_signed_lanes(src_l, shift, in_bits)
            if op == "VSHRN2":
                prev = _vec_as_signed_bits(b, vecs[dn], out_bits)[:sc]
                write_vec(dn, (out_bits, prev + narrow))
            else:
                write_vec(dn, (out_bits, narrow))
            continue

        if op in ("VSXTL", "VSXTL2", "VSSHLL", "VSSHLL2"):
            idx_off = 1 if parts[0].startswith("$") else 0
            if idx_off == 1 and int(parts[0].lstrip("$"), 0) != 0:
                raise ValueError(f"unsupported non-zero VSSHLL shift {ops} in {symbol}")
            sn, sk, sc = _parse_arm64_vspec(parts[idx_off])
            dn, dk, _ = _parse_arm64_vspec(parts[idx_off + 1])
            in_bits = _ARM_KIND_BITS[sk]
            out_bits = _ARM_KIND_BITS[dk]
            l_in = _vec_as_signed_bits(b, vecs[sn], in_bits)
            half = sc // 2 if op.endswith("2") else sc
            lo_idx = half if op.endswith("2") else 0
            write_vec(dn, (out_bits, b.sxtl_signed_lanes(l_in[lo_idx : lo_idx + half], in_bits)))
            continue

        raise ValueError(f"unsupported arm64 SIMD instruction {op} {ops} in {symbol}")

    if clean_vs != set(range(32)):
        dirty = sorted(set(range(32)) - clean_vs)
        raise ValueError(f"missing live V0..V31 VEOR epilogue in {symbol} (dirty_vs={dirty})")
    return b.finalize_proc("arm64", symbol)
