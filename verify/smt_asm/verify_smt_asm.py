#!/usr/bin/env python3
"""Direct QF_BV / QF_UF+BV SMT equivalence verifier for non-algebraic assembly files:
  - internal/aegis256/aes_amd64_gen.s   (aesRoundAsm, aegisUpdateAsm)
  - internal/aegis256/aes_arm64_gen.s   (aesRoundAsm, aegisUpdateAsm)
  - internal/keccak/perm4x_amd64_gen.s  (keccakF1600RoundX4AVX2)
  - internal/keccak/perm4x_arm64_gen.s  (keccakF1600x1SHA3_24, keccakF1600x1SHA3_12, keccakF1600x2SHA3_24)

Compiles real linked linux/{amd64,arm64} ELFs, disassembles machine code with
`go tool objdump`, decodes ARMv8.2-SHA3 machine words directly from ELF opcodes,
reads `.rodata` round constants directly from ELF PT_LOAD segments, lifts every
instruction to SMT-LIB2, verifies vector register wiping before RET, proves
equivalence against the AEGIS-256 spec and Lean-exported `spec_keccak_f1600_round_ok`
on both Bitwuzla and Z3, and executes negative mutation checks to ensure non-vacuity.
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCALAR_SMT2 = ROOT / "spec" / "generated" / "scalar_mvp.smt2"

FIPS202_RC = (
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
    0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
)

FORBIDDEN_OPS = frozenset({
    "DIV", "IDIV", "DIVQ", "IDIVQ", "SDIV", "UDIV",
    "CALL", "BL", "BLR", "BR",
    "JMP", "JE", "JNE", "JG", "JGE", "JL", "JLE", "JA", "JAE", "JB", "JBE",
    "B", "BEQ", "BNE", "BLT", "BGE", "BLE", "BGT", "CBZ", "CBNZ", "TBZ", "TBNZ",
})

OBJDUMP_LINE_RE = re.compile(
    r"^\s+\S+:\d+\s+0x([0-9a-f]+)\s+([0-9a-f]+)\s+([A-Z0-9.?]+)\s*(.*)$"
)

ZERO128 = "#x00000000000000000000000000000000"
ZERO64 = "#x0000000000000000"


class ELFReader:
    """Minimal ELF64 little-endian PT_LOAD virtual-address reader."""

    def __init__(self, path: Path) -> None:
        self.data = path.read_bytes()
        if self.data[:4] != b"\x7fELF" or self.data[4] != 2 or self.data[5] != 1:
            raise RuntimeError(f"{path}: expected 64-bit little-endian ELF")
        e_phoff = struct.unpack_from("<Q", self.data, 32)[0]
        e_phentsize, e_phnum = struct.unpack_from("<HH", self.data, 54)
        self.segments: list[tuple[int, int, int, int]] = []
        for idx in range(e_phnum):
            off = e_phoff + idx * e_phentsize
            p_type, _p_flags, p_offset, p_vaddr, _p_paddr, p_filesz, _p_memsz, _p_align = (
                struct.unpack_from("<IIQQQQQQ", self.data, off)
            )
            if p_type == 1 and p_filesz > 0:  # PT_LOAD
                self.segments.append((p_vaddr, p_vaddr + p_filesz, p_offset, p_filesz))

    def read_u64_le(self, va: int) -> int:
        for vstart, vend, foff, _ in self.segments:
            if vstart <= va and va + 8 <= vend:
                off = foff + (va - vstart)
                return struct.unpack_from("<Q", self.data, off)[0]
        raise RuntimeError(f"ELF virtual address 0x{va:x} not mapped in PT_LOAD")


def compile_and_disassemble(
    pkg: str, arch: str, sym_regex: str, tmpdir: Path
) -> tuple[ELFReader, str]:
    bin_path = tmpdir / f"{pkg.replace('/', '_').strip('.')}_{arch}.test"
    env = dict(os.environ, CGO_ENABLED="0", GOOS="linux", GOARCH=arch)
    subprocess.run(
        ["go", "test", "-c", "-o", str(bin_path), pkg],
        cwd=ROOT,
        env=env,
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    dump = subprocess.check_output(
        ["go", "tool", "objdump", "-s", sym_regex, str(bin_path)],
        cwd=ROOT,
        text=True,
    )
    return ELFReader(bin_path), dump


def decode_arm64_sha3_word(word: int) -> tuple[str, str] | None:
    """Decode ARMv8.2-A SHA3 instructions directly from 32-bit little-endian machine word."""
    rd = word & 0x1F
    rn = (word >> 5) & 0x1F
    ra = (word >> 10) & 0x1F
    rm = (word >> 16) & 0x1F
    if (word & 0xFFE08000) == 0xCE000000:
        return ("EOR3", f"V{rd}, V{rn}, V{rm}, V{ra}")
    if (word & 0xFFE08000) == 0xCE200000:
        return ("BCAX", f"V{rd}, V{rn}, V{rm}, V{ra}")
    if (word & 0xFFE0FC00) == 0xCE608C00:
        return ("RAX1", f"V{rd}, V{rn}, V{rm}")
    if (word & 0xFFE00000) == 0xCE800000:
        imm6 = (word >> 10) & 0x3F
        return ("XAR", f"V{rd}, V{rn}, V{rm}, {imm6}")
    return None


def extract_insns(dump: str, sym: str, arch: str) -> list[tuple[int, str, str, str]]:
    """Return [(pc, raw_hex, op, operands)] for symbol up to and including RET."""
    insns: list[tuple[int, str, str, str]] = []
    in_sym = False
    for line in dump.splitlines():
        if line.startswith("TEXT "):
            if in_sym:
                break
            if line.startswith(f"TEXT {sym}(SB)") or line.startswith(f"TEXT {sym}.abi0(SB)"):
                in_sym = True
            continue
        if not in_sym:
            continue
        m = OBJDUMP_LINE_RE.match(line)
        if not m:
            continue
        pc = int(m.group(1), 16)
        raw_hex = m.group(2).lower()
        op = m.group(3)
        operands = m.group(4).strip()
        if op == "?":
            if arch == "arm64" and len(raw_hex) == 8:
                decoded = decode_arm64_sha3_word(int(raw_hex, 16))
                if decoded is not None:
                    op, operands = decoded
                else:
                    raise RuntimeError(f"unrecognized arm64 opcode 0x{raw_hex} in {sym}: {line}")
            else:
                raise RuntimeError(f"unrecognized opcode '?' in {sym}: {line}")
        if op in FORBIDDEN_OPS:
            raise RuntimeError(f"forbidden op {op} in straight-line leaf {sym}: {line}")
        insns.append((pc, raw_hex, op, operands))
        if arch == "amd64" and op == "VZEROUPPER" and raw_hex == "c5f877c3":
            insns.append((pc + 3, "c3", "RET", ""))
            break
        if op == "RET":
            break
    if not insns:
        raise RuntimeError(f"symbol {sym} not found in objdump output")
    if insns[-1][2] != "RET":
        raise RuntimeError(f"symbol {sym} did not end with RET (got {insns[-1][2]})")
    return insns


def split_ops(operands: str) -> list[str]:
    parts: list[str] = []
    cur: list[str] = []
    depth = 0
    for ch in operands:
        if ch in "([":
            depth += 1
            cur.append(ch)
        elif ch in ")]":
            depth -= 1
            cur.append(ch)
        elif ch == "," and depth == 0:
            parts.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    if cur:
        parts.append("".join(cur).strip())
    return parts


def parse_mem(tok: str) -> tuple[int, str] | None:
    m = re.match(r"^(-?(?:0x[0-9a-fA-F]+|\d+))?\(([A-Z0-9]+)\)$", tok.strip())
    if not m:
        return None
    off = int(m.group(1), 0) if m.group(1) else 0
    return off, m.group(2)


def reg_idx(tok: str, prefixes: tuple[str, ...]) -> int:
    name = tok.strip("[]").split(".")[0].upper()
    if name and name[0] in prefixes and name[1:].isdigit():
        return int(name[1:])
    raise RuntimeError(f"expected register with prefix {prefixes}, got {tok!r}")


def check_smt_parens(smt: str) -> None:
    depth = 0
    for ch in smt:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth < 0:
                raise RuntimeError("unbalanced ')' in generated SMT-LIB2")
    if depth != 0:
        raise RuntimeError(f"unbalanced '(' in generated SMT-LIB2 (depth={depth})")


def run_solvers(
    smt: str, label: str, solvers: list[tuple[str, list[str]]], expect: str = "unsat"
) -> None:
    check_smt_parens(smt)
    if not solvers:
        return
    for name, cmd in solvers:
        proc = subprocess.run(
            cmd,
            input=smt,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=60,
        )
        out = proc.stdout.strip().splitlines()
        result = out[-1].strip() if out else ""
        if proc.returncode != 0 or result != expect:
            raise RuntimeError(
                f"SMT {name} FAIL on {label}: got rc={proc.returncode} result={result!r} "
                f"(want {expect!r})\nstderr:\n{proc.stderr[:600]}"
            )


def load_lean_keccak_spec() -> str:
    txt = SCALAR_SMT2.read_text(encoding="utf-8")
    start = txt.index("(define-fun spec_rotl64")
    end = txt.index("(= o24 (spec_keccak_chi b24 b20 b21)))))))", start)
    spec = txt[start : end + len("(= o24 (spec_keccak_chi b24 b20 b21)))))))")]
    if "(define-fun spec_rotl64" not in spec or "(define-fun spec_keccak_f1600_round_ok" not in spec:
        raise RuntimeError("loaded Lean Keccak spec missing spec_rotl64 or spec_keccak_f1600_round_ok")
    return spec


# ---------------------------------------------------------------------------
# Part 1: AES-NI / ARMv8-AES QF_UF+BV Verifier (aesRoundAsm, aegisUpdateAsm)
# ---------------------------------------------------------------------------

def lift_aes_amd64(insns: list[tuple[int, str, str, str]], fn: str) -> tuple[dict[tuple[str, int], str], dict[int, str]]:
    """Symbolically lift amd64 aesRoundAsm / aegisUpdateAsm into QF_UF+BV expressions."""
    ptrs: dict[str, tuple[str, int]] = {}
    xregs: dict[int, str] = {}
    mem: dict[tuple[str, int], str] = {}

    if fn == "aesRoundAsm":
        arg_map = {8: "out", 16: "st", 24: "rk"}
        mem[("st", 0)] = "st0"
        mem[("rk", 0)] = "rk0"
    elif fn == "aegisUpdateAsm":
        arg_map = {8: "s", 16: "m"}
        for i in range(6):
            mem[("s", i * 16)] = f"s{i}"
        mem[("m", 0)] = "m0"
    else:
        raise RuntimeError(f"unknown AES function {fn}")

    for _pc, _hex, op, operands in insns:
        if op == "RET":
            break
        ops = split_ops(operands)
        if op == "MOVQ":
            mref = parse_mem(ops[0])
            if mref and mref[1] == "SP" and mref[0] in arg_map:
                ptrs[ops[1]] = (arg_map[mref[0]], 0)
            else:
                raise RuntimeError(f"unexpected MOVQ in {fn}: {operands}")
        elif op == "MOVDQU":
            m0, m1 = parse_mem(ops[0]), parse_mem(ops[1])
            if m0 is not None:
                base, boff = ptrs[m0[1]]
                xregs[reg_idx(ops[1], ("X",))] = mem[(base, boff + m0[0])]
            elif m1 is not None:
                base, boff = ptrs[m1[1]]
                mem[(base, boff + m1[0])] = xregs[reg_idx(ops[0], ("X",))]
            else:
                raise RuntimeError(f"unexpected MOVDQU in {fn}: {operands}")
        elif op in ("MOVDQA", "MOVO"):
            xregs[reg_idx(ops[1], ("X",))] = xregs[reg_idx(ops[0], ("X",))]
        elif op == "PXOR":
            src_i = reg_idx(ops[0], ("X",))
            dst_i = reg_idx(ops[1], ("X",))
            if src_i == dst_i:
                xregs[dst_i] = ZERO128
            else:
                xregs[dst_i] = f"(bvxor {xregs[dst_i]} {xregs[src_i]})"
        elif op == "AESENC":
            rk_i = reg_idx(ops[0], ("X",))
            st_i = reg_idx(ops[1], ("X",))
            xregs[st_i] = f"(bvxor (AESCore {xregs[st_i]}) {xregs[rk_i]})"
        else:
            raise RuntimeError(f"unsupported amd64 AES op {op} {operands} in {fn}")

    return mem, xregs


def lift_aes_arm64(
    insns: list[tuple[int, str, str, str]], fn: str
) -> tuple[dict[tuple[str, int], str], dict[int, str], list[str]]:
    """Symbolically lift arm64 aesRoundAsm / aegisUpdateAsm into QF_UF+BV expressions.
    Also returns every AESE key expression so SMT proves every AESE uses a zero key."""
    ptrs: dict[str, tuple[str, int]] = {}
    vregs: dict[int, str] = {}
    aese_pending: dict[int, str] = {}
    aese_keys: list[str] = []
    mem: dict[tuple[str, int], str] = {}

    if fn == "aesRoundAsm":
        arg_map = {8: "out", 16: "st", 24: "rk"}
        mem[("st", 0)] = "st0"
        mem[("rk", 0)] = "rk0"
    elif fn == "aegisUpdateAsm":
        arg_map = {8: "s", 16: "m"}
        for i in range(6):
            mem[("s", i * 16)] = f"s{i}"
        mem[("m", 0)] = "m0"
    else:
        raise RuntimeError(f"unknown AES function {fn}")

    for _pc, _hex, op, operands in insns:
        if op == "RET":
            break
        ops = split_ops(operands)
        if op == "MOVD":
            mref = parse_mem(ops[0])
            if mref and mref[1] == "RSP" and mref[0] in arg_map:
                ptrs[ops[1]] = (arg_map[mref[0]], 0)
            else:
                raise RuntimeError(f"unexpected MOVD in {fn}: {operands}")
        elif op == "ADD":
            imm = int(ops[0].lstrip("$"), 0)
            base, boff = ptrs[ops[1]]
            ptrs[ops[2]] = (base, boff + imm)
        elif op == "VLD1":
            mref = parse_mem(ops[0])
            if mref is None:
                raise RuntimeError(f"unexpected VLD1 in {fn}: {operands}")
            vtok = ops[1].strip()
            if not (vtok.startswith("[") and vtok.endswith("]")) or "," in vtok:
                raise RuntimeError(f"unexpected VLD1 register list in {fn}: {operands}")
            _require_b16_operands(fn, op, [vtok[1:-1]])
            base, boff = ptrs[mref[1]]
            dst = reg_idx(ops[1], ("V",))
            vregs[dst] = mem[(base, boff + mref[0])]
            aese_pending.pop(dst, None)
        elif op == "VST1":
            mref = parse_mem(ops[1])
            if mref is None:
                raise RuntimeError(f"unexpected VST1 in {fn}: {operands}")
            vtok = ops[0].strip()
            if not (vtok.startswith("[") and vtok.endswith("]")) or "," in vtok:
                raise RuntimeError(f"unexpected VST1 register list in {fn}: {operands}")
            _require_b16_operands(fn, op, [vtok[1:-1]])
            src = reg_idx(ops[0], ("V",))
            if src in aese_pending:
                raise RuntimeError(f"VST1 of unmixed AESE register V{src} in {fn}")
            base, boff = ptrs[mref[1]]
            mem[(base, boff + mref[0])] = vregs[src]
        elif op in ("VMOV", "VORR"):
            _require_b16_operands(fn, op, ops)
            if op == "VMOV":
                src, dst = reg_idx(ops[0], ("V",)), reg_idx(ops[1], ("V",))
            else:
                s0, s1, dst = reg_idx(ops[0], ("V",)), reg_idx(ops[1], ("V",)), reg_idx(ops[2], ("V",))
                if s0 != s1:
                    raise RuntimeError(f"non-move VORR in {fn}: {operands}")
                src = s0
            if src in aese_pending:
                raise RuntimeError(f"copy of unmixed AESE register V{src} in {fn}")
            vregs[dst] = vregs[src]
            aese_pending.pop(dst, None)
        elif op == "VEOR":
            _require_b16_operands(fn, op, ops)
            s0, s1, dst = reg_idx(ops[0], ("V",)), reg_idx(ops[1], ("V",)), reg_idx(ops[2], ("V",))
            if s0 in aese_pending or s1 in aese_pending:
                raise RuntimeError(f"VEOR on unmixed AESE register in {fn}: {operands}")
            if s0 == s1:
                vregs[dst] = ZERO128
            else:
                vregs[dst] = f"(bvxor {vregs[s1]} {vregs[s0]})"
            aese_pending.pop(dst, None)
        elif op == "AESE":
            _require_b16_operands(fn, op, ops)
            # Go arm64 syntax: AESE Vkey.B16, Vst.B16 -> Vst = SubBytes(ShiftRows(Vst ^ Vkey))
            key_i, st_i = reg_idx(ops[0], ("V",)), reg_idx(ops[1], ("V",))
            if key_i in aese_pending or st_i in aese_pending:
                raise RuntimeError(f"nested AESE without AESMC in {fn}")
            aese_keys.append(vregs[key_i])
            st_val = vregs.pop(st_i, None)
            if st_val is None:
                raise RuntimeError(f"AESE read uninitialized or invalidated register V{st_i} in {fn}")
            aese_pending[st_i] = st_val
        elif op == "AESMC":
            _require_b16_operands(fn, op, ops)
            src_i, dst_i = reg_idx(ops[0], ("V",)), reg_idx(ops[1], ("V",))
            if src_i not in aese_pending:
                raise RuntimeError(f"AESMC without preceding AESE in {fn}: {operands}")
            st_expr = aese_pending.pop(src_i)
            vregs[dst_i] = f"(AESCore {st_expr})"
            aese_pending.pop(dst_i, None)
        else:
            raise RuntimeError(f"unsupported arm64 AES op {op} {operands} in {fn}")

    if aese_pending:
        raise RuntimeError(f"unconsumed AESE registers at RET in {fn}: {sorted(aese_pending)}")
    return mem, vregs, aese_keys


def build_aes_smt(
    fn: str,
    arch: str,
    mem_out: dict[tuple[str, int], str],
    vregs: dict[int, str],
    aese_keys: list[str],
) -> str:
    lines = [
        "(set-logic QF_UFBV)",
        "(declare-fun AESCore ((_ BitVec 128)) (_ BitVec 128))",
        "(define-fun AESRound ((st (_ BitVec 128)) (rk (_ BitVec 128))) (_ BitVec 128) (bvxor (AESCore st) rk))",
    ]
    if fn == "aesRoundAsm":
        lines.extend([
            "(declare-const st0 (_ BitVec 128))",
            "(declare-const rk0 (_ BitVec 128))",
        ])
        obligations = [f"(= {mem_out[('out', 0)]} (AESRound st0 rk0))"]
    else:
        for i in range(6):
            lines.append(f"(declare-const s{i} (_ BitVec 128))")
        lines.append("(declare-const m0 (_ BitVec 128))")
        expected = [
            "(AESRound s5 (bvxor s0 m0))",
            "(AESRound s0 s1)",
            "(AESRound s1 s2)",
            "(AESRound s2 s3)",
            "(AESRound s3 s4)",
            "(AESRound s4 s5)",
        ]
        obligations = [f"(= {mem_out[('s', i * 16)]} {expected[i]})" for i in range(6)]

    # Explicitly prove every ARM64 AESE key operand is 0.
    for kexpr in aese_keys:
        obligations.append(f"(= {kexpr} {ZERO128})")

    # Prove every vector register is wiped to zero before RET.
    nregs = 16 if arch == "amd64" else 32
    for r in range(nregs):
        if r not in vregs:
            raise RuntimeError(f"{fn} ({arch}): vector register {r} was not wiped before RET")
        obligations.append(f"(= {vregs[r]} {ZERO128})")

    lines.append(f"(assert (not (and {' '.join(obligations)})))")
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def verify_aes_suite(tmpdir: Path, solvers: list[tuple[str, list[str]]]) -> int:
    queries = 0
    for arch in ("amd64", "arm64"):
        _elf, dump = compile_and_disassemble(
            "./internal/aegis256", arch, "aesRoundAsm|aegisUpdateAsm", tmpdir
        )
        for fn in ("aesRoundAsm", "aegisUpdateAsm"):
            sym = f"gosuda.org/pqc/internal/aegis256.{fn}"
            insns = extract_insns(dump, sym, arch)
            if arch == "amd64":
                mem_out, regs = lift_aes_amd64(insns, fn)
                aese_keys: list[str] = []
            else:
                mem_out, regs, aese_keys = lift_aes_arm64(insns, fn)
            smt = build_aes_smt(fn, arch, mem_out, regs, aese_keys)
            run_solvers(smt, f"aegis256.{fn} ({arch})", solvers, expect="unsat")
            queries += 1

            # Negative mutation check on every AES symbol -> must be SAT.
            bad_out = dict(mem_out)
            if fn == "aesRoundAsm":
                bad_out[("out", 0)] = f"(bvxor {bad_out[('out', 0)]} #x00000000000000000000000000000001)"
            else:
                bad_out[("s", 0)], bad_out[("s", 16)] = bad_out[("s", 16)], bad_out[("s", 0)]
            bad_smt = build_aes_smt(fn, arch, bad_out, regs, aese_keys)
            run_solvers(bad_smt, f"NEGATIVE aegis256.{fn} ({arch})", solvers, expect="sat")
    return queries


# ---------------------------------------------------------------------------
# Part 2: Keccak-f[1600] QF_BV Verifier (perm4x_amd64_gen.s, perm4x_arm64_gen.s)
# ---------------------------------------------------------------------------

def _bv64(val: int) -> str:
    return f"#x{val & 0xFFFFFFFFFFFFFFFF:016x}"


def _rol64(expr: str, r: int) -> str:
    r %= 64
    if r == 0:
        return expr
    return f"(bvor (bvshl {expr} {_bv64(r)}) (bvlshr {expr} {_bv64(64 - r)}))"


def _ror64(expr: str, r: int) -> str:
    r %= 64
    if r == 0:
        return expr
    return f"(bvor (bvlshr {expr} {_bv64(r)}) (bvshl {expr} {_bv64(64 - r)}))"


def _slice_reachable_lets(
    lets: list[tuple[str, str]], roots: list[str]
) -> list[tuple[str, str]]:
    """Keep only let-bindings transitively referenced by roots, preserving topological order."""
    needed: set[str] = set()
    token_re = re.compile(r"\bt\d+\b")
    for r in roots:
        needed.update(token_re.findall(r))
    kept: list[tuple[str, str]] = []
    for nm, expr in reversed(lets):
        if nm in needed:
            kept.append((nm, expr))
            needed.update(token_re.findall(expr))
    kept.reverse()
    return kept


def verify_keccak_amd64(
    tmpdir: Path, lean_spec: str, solvers: list[tuple[str, list[str]]]
) -> int:
    _elf, dump = compile_and_disassemble(
        "./internal/keccak", "amd64", "keccakF1600RoundX4AVX2", tmpdir
    )
    insns = extract_insns(dump, "gosuda.org/pqc/internal/keccak.keccakF1600RoundX4AVX2", "amd64")

    # Symbolically execute the 256-bit AVX2 permutation across all 4 64-bit lanes simultaneously.
    lets: list[tuple[str, str]] = []
    uid = 0

    def bind(expr: str) -> str:
        nonlocal uid
        uid += 1
        nm = f"t{uid}"
        lets.append((nm, expr))
        return nm

    def load4(mem: dict[int, str], off: int) -> tuple[str, str, str, str]:
        return (mem[off], mem[off + 8], mem[off + 16], mem[off + 24])

    def store4(mem: dict[int, str], off: int, vals: tuple[str, str, str, str]) -> None:
        for l_idx in range(4):
            mem[off + l_idx * 8] = vals[l_idx]

    ptrs: dict[str, str] = {}
    yregs: dict[int, tuple[str, str, str, str]] = {}
    state_mem: dict[int, str] = {
        i * 32 + l_idx * 8: f"a{i}_l{l_idx}" for i in range(25) for l_idx in range(4)
    }
    tmp_mem: dict[int, str] = {}
    saw_vzeroupper = False

    for _pc, _hex, op, operands in insns:
        if op == "RET":
            break
        ops = split_ops(operands)
        if op in ("VPBROADCASTQ", "VMOVDQU", "VPXOR", "VPOR", "VPANDN", "VPSLLQ", "VPSRLQ"):
            saw_vzeroupper = False
        if op == "MOVQ":
            mref = parse_mem(ops[0])
            if mref == (8, "SP"):
                ptrs[ops[1]] = "state"
            elif mref == (16, "SP"):
                ptrs[ops[1]] = "tmp"
            else:
                raise RuntimeError(f"unexpected MOVQ in keccakF1600RoundX4AVX2: {operands}")
        elif op == "VPBROADCASTQ":
            mref = parse_mem(ops[0])
            if mref != (24, "SP"):
                raise RuntimeError(f"unexpected VPBROADCASTQ: {operands}")
            yregs[reg_idx(ops[1], ("Y",))] = ("rc", "rc", "rc", "rc")
        elif op == "VMOVDQU":
            m0, m1 = parse_mem(ops[0]), parse_mem(ops[1])
            if m0 is not None:
                buf = ptrs[m0[1]]
                mem = state_mem if buf == "state" else tmp_mem
                yregs[reg_idx(ops[1], ("Y",))] = load4(mem, m0[0])
            elif m1 is not None:
                buf = ptrs[m1[1]]
                mem = state_mem if buf == "state" else tmp_mem
                store4(mem, m1[0], yregs[reg_idx(ops[0], ("Y",))])
            else:
                raise RuntimeError(f"unexpected VMOVDQU: {operands}")
        elif op == "VPXOR":
            m0 = parse_mem(ops[0])
            s1 = reg_idx(ops[1], ("Y",))
            dst = reg_idx(ops[2], ("Y",))
            if m0 is not None:
                buf = ptrs[m0[1]]
                v0 = load4(state_mem if buf == "state" else tmp_mem, m0[0])
                v1 = yregs[s1]
                yregs[dst] = tuple(bind(f"(bvxor {v1[l_idx]} {v0[l_idx]})") for l_idx in range(4))  # type: ignore[assignment]
            else:
                s0 = reg_idx(ops[0], ("Y",))
                if s0 == s1:
                    yregs[dst] = (ZERO64, ZERO64, ZERO64, ZERO64)
                else:
                    v0, v1 = yregs[s0], yregs[s1]
                    yregs[dst] = tuple(bind(f"(bvxor {v1[l_idx]} {v0[l_idx]})") for l_idx in range(4))  # type: ignore[assignment]
        elif op == "VPOR":
            s0, s1, dst = reg_idx(ops[0], ("Y",)), reg_idx(ops[1], ("Y",)), reg_idx(ops[2], ("Y",))
            v0, v1 = yregs[s0], yregs[s1]
            yregs[dst] = tuple(bind(f"(bvor {v1[l_idx]} {v0[l_idx]})") for l_idx in range(4))  # type: ignore[assignment]
        elif op == "VPANDN":
            # Go/AT&T syntax: VPANDN src1, src2, dst => dst = (~src2) & src1
            s0, s1, dst = reg_idx(ops[0], ("Y",)), reg_idx(ops[1], ("Y",)), reg_idx(ops[2], ("Y",))
            v0, v1 = yregs[s0], yregs[s1]
            yregs[dst] = tuple(bind(f"(bvand (bvnot {v1[l_idx]}) {v0[l_idx]})") for l_idx in range(4))  # type: ignore[assignment]
        elif op == "VPSLLQ":
            imm = int(ops[0].lstrip("$"), 0)
            s1, dst = reg_idx(ops[1], ("Y",)), reg_idx(ops[2], ("Y",))
            v1 = yregs[s1]
            yregs[dst] = tuple(bind(f"(bvshl {v1[l_idx]} {_bv64(imm)})") for l_idx in range(4))  # type: ignore[assignment]
        elif op == "VPSRLQ":
            imm = int(ops[0].lstrip("$"), 0)
            s1, dst = reg_idx(ops[1], ("Y",)), reg_idx(ops[2], ("Y",))
            v1 = yregs[s1]
            yregs[dst] = tuple(bind(f"(bvlshr {v1[l_idx]} {_bv64(imm)})") for l_idx in range(4))  # type: ignore[assignment]
        elif op == "VZEROUPPER":
            saw_vzeroupper = True
        else:
            raise RuntimeError(f"unsupported AVX2 op {op} {operands}")

    if not saw_vzeroupper:
        raise RuntimeError("keccakF1600RoundX4AVX2 missing VZEROUPPER before RET")
    zero4 = (ZERO64, ZERO64, ZERO64, ZERO64)
    for r in range(16):
        if yregs.get(r) != zero4:
            raise RuntimeError(f"keccakF1600RoundX4AVX2 failed to wipe Y{r}")

    # Declare all 100 lane input symbols so any cross-lane contamination is immediately detectable.
    all_in_vars = [f"a{i}_l{l_idx}" for i in range(25) for l_idx in range(4)]
    queries = 0
    for lane in range(4):
        lane_in = [f"a{i}_l{lane}" for i in range(25)]
        lane_out = [state_mem[i * 32 + lane * 8] for i in range(25)]
        lane_lets = _slice_reachable_lets(lets, lane_out)
        smt = build_keccak_round_smt(
            lean_spec, lane_lets, lane_in, "rc", lane_out, extra_decls=all_in_vars
        )
        run_solvers(smt, f"keccakF1600RoundX4AVX2 lane {lane} (amd64)", solvers, expect="unsat")
        queries += 1

        if lane == 0:
            # Negative mutation: leak lane 1 word 0 into lane 0 output -> proves cross-lane non-interference.
            bad_out = list(lane_out)
            bad_out[0] = state_mem[0 * 32 + 1 * 8]
            bad_lets = _slice_reachable_lets(lets, bad_out)
            bad_smt = build_keccak_round_smt(
                lean_spec, bad_lets, lane_in, "rc", bad_out, extra_decls=all_in_vars
            )
            run_solvers(bad_smt, "NEGATIVE keccakF1600RoundX4AVX2 cross-lane (amd64)", solvers, expect="sat")
    return queries


def build_keccak_round_smt(
    lean_spec: str,
    lets: list[tuple[str, str]],
    in_vars: list[str],
    rc_expr: str,
    out_exprs: list[str],
    extra_decls: list[str] | None = None,
) -> str:
    lines = ["(set-logic QF_BV)", lean_spec]
    decls = extra_decls if extra_decls is not None else in_vars
    for v in decls:
        lines.append(f"(declare-const {v} (_ BitVec 64))")
    if rc_expr == "rc":
        lines.append("(declare-const rc (_ BitVec 64))")
    body = (
        f"(not (spec_keccak_f1600_round_ok "
        f"{' '.join(in_vars)} {rc_expr} {' '.join(out_exprs)}))"
    )
    prefix = "".join(f"(let (({nm} {expr}))\n" for nm, expr in lets)
    suffix = ")" * len(lets)
    lines.append(f"(assert\n{prefix}{body}{suffix}\n)")
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def _resolve_arm64_adrp_add(insns: list[tuple[int, str, str, str]]) -> tuple[int, int]:
    """Locate ADRP + ADD loading R1 from keccakRC<> and return (index_after, target_va)."""
    for idx in range(len(insns) - 1):
        pc0, _h0, op0, ops0 = insns[idx]
        _pc1, _h1, op1, ops1 = insns[idx + 1]
        if op0 == "ADRP" and op1 == "ADD":
            p0 = split_ops(ops0)
            p1 = split_ops(ops1)
            if p0[1] == "R1" and p1[1] == "R1" and p1[2] == "R1":
                m = re.match(r"^(-?(?:0x[0-9a-fA-F]+|\d+))\(PC\)$", p0[0])
                if not m:
                    raise RuntimeError(f"unexpected ADRP operand: {ops0}")
                page_off = int(m.group(1), 0)
                add_imm = int(p1[0].lstrip("$"), 0)
                va = ((pc0 & ~0xFFF) + page_off) + add_imm
                return idx + 2, va
    raise RuntimeError("ADRP+ADD R1 round-constant table load not found")


def _require_b16_operands(fn: str, op: str, ops: list[str]) -> None:
    """Require full 128-bit .B16 vector arrangement on every operand (fail closed on .B8)."""
    for tok in ops:
        if not tok.strip().upper().endswith(".B16"):
            raise RuntimeError(f"{fn}: expected .B16 128-bit lane suffix on {op}, got {tok!r}")


def _verify_arm64_keccak_load_store_wipe(
    insns: list[tuple[int, str, str, str]], start_idx: int, lanes: int
) -> tuple[int, int]:
    """Verify exact prologue loads (state -> V0..V24), epilogue stores (V0..V24 -> state),
    and complete V0..V31 zeroization before RET. Returns (first_round_idx, epilogue_idx)."""
    idx = start_idx
    if lanes == 1:
        for i in range(25):
            _pc, _h, op, operands = insns[idx]
            ops = split_ops(operands)
            m = parse_mem(ops[0])
            if op != "FMOVD" or m != (i * 8, "R0") or ops[1] != f"F{i}":
                raise RuntimeError(f"x1 prologue mismatch at lane {i}: {op} {operands}")
            idx += 1
        first_round = idx
    else:
        # x2: MOVD R0, R2; 6x VLD1.P 64(R2), [V4k..V4k+3]; VLD1 (R2), [V24.D2]
        if insns[idx][2] != "MOVD" or insns[idx][3] != "R0, R2":
            raise RuntimeError(f"x2 prologue expected MOVD R0, R2, got {insns[idx]}")
        idx += 1
        for blk in range(6):
            op, operands = insns[idx][2], insns[idx][3]
            want = f"64(R2), [V{blk*4}.D2, V{blk*4+1}.D2, V{blk*4+2}.D2, V{blk*4+3}.D2]"
            if op != "VLD1.P" or operands != want:
                raise RuntimeError(f"x2 prologue VLD1.P mismatch: got {op} {operands}, want {want}")
            idx += 1
        if insns[idx][2] != "VLD1" or insns[idx][3] != "(R2), [V24.D2]":
            raise RuntimeError(f"x2 prologue VLD1 mismatch: {insns[idx]}")
        idx += 1
        first_round = idx

    # Walk backward from RET: expect 32 VEOR Vi.B16, Vi.B16, Vi.B16 wiping V0..V31.
    ret_idx = len(insns) - 1
    wipe_start = ret_idx - 32
    wiped: set[int] = set()
    for k in range(wipe_start, ret_idx):
        op, operands = insns[k][2], insns[k][3]
        ops = split_ops(operands)
        if op != "VEOR":
            raise RuntimeError(f"expected VEOR wipe before RET, got {op} {operands}")
        _require_b16_operands("keccak epilogue", op, ops)
        s0, s1, dst = reg_idx(ops[0], ("V",)), reg_idx(ops[1], ("V",)), reg_idx(ops[2], ("V",))
        if s0 != s1 or s1 != dst:
            raise RuntimeError(f"non-zeroing VEOR in epilogue: {operands}")
        wiped.add(dst)
    if wiped != set(range(32)):
        raise RuntimeError(f"incomplete V0..V31 wipe before RET: missing {sorted(set(range(32)) - wiped)}")

    # Verify epilogue stores immediately preceding wipes.
    if lanes == 1:
        epilogue_idx = wipe_start - 25
        for i in range(25):
            op, operands = insns[epilogue_idx + i][2], insns[epilogue_idx + i][3]
            ops = split_ops(operands)
            m = parse_mem(ops[1])
            if op != "FMOVD" or ops[0] != f"F{i}" or m != (i * 8, "R0"):
                raise RuntimeError(f"x1 epilogue mismatch at lane {i}: {op} {operands}")
    else:
        epilogue_idx = wipe_start - 8
        if insns[epilogue_idx][2] != "MOVD" or insns[epilogue_idx][3] != "R0, R2":
            raise RuntimeError(f"x2 epilogue expected MOVD R0, R2, got {insns[epilogue_idx]}")
        for blk in range(6):
            op, operands = insns[epilogue_idx + 1 + blk][2], insns[epilogue_idx + 1 + blk][3]
            want = f"[V{blk*4}.D2, V{blk*4+1}.D2, V{blk*4+2}.D2, V{blk*4+3}.D2], 64(R2)"
            if op != "VST1.P" or operands != want:
                raise RuntimeError(f"x2 epilogue VST1.P mismatch: got {op} {operands}, want {want}")
        if insns[epilogue_idx + 7][2] != "VST1" or insns[epilogue_idx + 7][3] != "[V24.D2], (R2)":
            raise RuntimeError(f"x2 epilogue VST1 mismatch: {insns[epilogue_idx + 7]}")

    return first_round, epilogue_idx


def verify_keccak_arm64_symbol(
    elf: ELFReader,
    dump: str,
    fn: str,
    expected_rounds: int,
    rc_start_idx: int,
    lanes: int,
    lean_spec: str,
    solvers: list[tuple[str, list[str]]],
) -> int:
    sym = f"gosuda.org/pqc/internal/keccak.{fn}"
    insns = extract_insns(dump, sym, "arm64")
    if insns[0][2] != "MOVD" or insns[0][3] != "8(RSP), R0":
        raise RuntimeError(f"{fn}: expected MOVD 8(RSP), R0 prologue, got {insns[0]}")

    after_rc_load, rc_va = _resolve_arm64_adrp_add(insns)
    # Verify exact .rodata round constants in the linked ELF binary against FIPS 202.
    elf_rcs = [elf.read_u64_le(rc_va + r * 8) for r in range(expected_rounds)]
    want_rcs = list(FIPS202_RC[rc_start_idx : rc_start_idx + expected_rounds])
    if elf_rcs != want_rcs:
        raise RuntimeError(f"{fn}: ELF .rodata keccakRC mismatch at 0x{rc_va:x}")

    body_start, body_end = _verify_arm64_keccak_load_store_wipe(insns, after_rc_load, lanes)
    body = insns[body_start:body_end]

    # Split body into individual rounds delimited by `VLD1R.P 8(R1), [V25.D2]; VEOR V25.B16, V0.B16, V0.B16`.
    rounds: list[list[tuple[int, str, str, str]]] = []
    cur: list[tuple[int, str, str, str]] = []
    i = 0
    while i < len(body):
        cur.append(body[i])
        if body[i][2] == "VLD1R.P":
            if body[i][3] != "8(R1), [V25.D2]":
                raise RuntimeError(f"{fn}: unexpected VLD1R.P operands: {body[i][3]}")
            if i + 1 >= len(body) or body[i + 1][2] != "VEOR":
                raise RuntimeError(f"{fn}: VLD1R.P not followed by iota VEOR")
            cur.append(body[i + 1])
            rounds.append(cur)
            cur = []
            i += 2
            continue
        i += 1
    if cur:
        raise RuntimeError(f"{fn}: {len(cur)} trailing instructions after last round")
    if len(rounds) != expected_rounds:
        raise RuntimeError(f"{fn}: expected {expected_rounds} rounds, found {len(rounds)}")

    # Symbolically lift each round and prove equivalence against Lean spec_keccak_f1600_round_ok.
    # For x2, VLD1R.P duplicates the 64-bit RC into both D0 and D1 lanes, and every SHA3/NEON op
    # (EOR3, BCAX, RAX1, XAR, VORR, VEOR) acts identically lane-wise across both 64-bit lanes.
    queries = 0
    for r_idx, r_insns in enumerate(rounds):
        rc_val = elf_rcs[r_idx]
        lets: list[tuple[str, str]] = []
        uid = 0

        def bind(expr: str) -> str:
            nonlocal uid
            uid += 1
            nm = f"t{uid}"
            lets.append((nm, expr))
            return nm

        vregs: dict[int, str] = {k: f"a{k}" for k in range(25)}
        for _pc, _h, op, operands in r_insns:
            ops = split_ops(operands)
            if op == "EOR3":
                vd, vn, vm, va = (reg_idx(x, ("V",)) for x in ops)
                vregs[vd] = bind(f"(bvxor (bvxor {vregs[vn]} {vregs[vm]}) {vregs[va]})")
            elif op == "BCAX":
                vd, vn, vm, va = (reg_idx(x, ("V",)) for x in ops)
                vregs[vd] = bind(f"(bvxor {vregs[vn]} (bvand {vregs[vm]} (bvnot {vregs[va]})))")
            elif op == "RAX1":
                vd, vn, vm = (reg_idx(x, ("V",)) for x in ops)
                vregs[vd] = bind(f"(bvxor {vregs[vn]} {_rol64(vregs[vm], 1)})")
            elif op == "XAR":
                vd, vn, vm = (reg_idx(x, ("V",)) for x in ops[:3])
                imm6 = int(ops[3], 0)
                vregs[vd] = bind(_ror64(f"(bvxor {vregs[vn]} {vregs[vm]})", imm6))
            elif op == "VMOV":
                if lanes == 2:
                    _require_b16_operands(fn, op, ops)
                src, dst = reg_idx(ops[0], ("V",)), reg_idx(ops[1], ("V",))
                vregs[dst] = vregs[src]
            elif op == "VORR":
                if lanes == 2:
                    _require_b16_operands(fn, op, ops)
                s0, s1, dst = reg_idx(ops[0], ("V",)), reg_idx(ops[1], ("V",)), reg_idx(ops[2], ("V",))
                if s0 != s1:
                    raise RuntimeError(f"{fn}: unexpected non-move VORR {operands}")
                vregs[dst] = vregs[s0]
            elif op == "VEOR":
                if lanes == 2:
                    _require_b16_operands(fn, op, ops)
                s0, s1, dst = reg_idx(ops[0], ("V",)), reg_idx(ops[1], ("V",)), reg_idx(ops[2], ("V",))
                vregs[dst] = bind(f"(bvxor {vregs[s1]} {vregs[s0]})")
            elif op == "VLD1R.P":
                vregs[25] = _bv64(rc_val)
            else:
                raise RuntimeError(f"{fn}: unsupported arm64 Keccak op {op} {operands}")

        smt = build_keccak_round_smt(
            lean_spec, lets, [f"a{k}" for k in range(25)], _bv64(rc_val), [vregs[k] for k in range(25)]
        )
        run_solvers(smt, f"{fn} round {r_idx} (arm64)", solvers, expect="unsat")
        queries += 1

        if r_idx == 0:
            wrong_rc = FIPS202_RC[0] if rc_start_idx != 0 else FIPS202_RC[1]
            bad_smt = build_keccak_round_smt(
                lean_spec, lets, [f"a{k}" for k in range(25)], _bv64(wrong_rc), [vregs[k] for k in range(25)]
            )
            run_solvers(bad_smt, f"NEGATIVE {fn} wrong RC (arm64)", solvers, expect="sat")

    return queries


def verify_keccak_suite(tmpdir: Path, solvers: list[tuple[str, list[str]]]) -> int:
    lean_spec = load_lean_keccak_spec()
    queries = verify_keccak_amd64(tmpdir, lean_spec, solvers)
    elf_arm64, dump_arm64 = compile_and_disassemble(
        "./internal/keccak",
        "arm64",
        "keccakF1600x1SHA3_24|keccakF1600x1SHA3_12|keccakF1600x2SHA3_24",
        tmpdir,
    )
    queries += verify_keccak_arm64_symbol(
        elf_arm64, dump_arm64, "keccakF1600x1SHA3_24", 24, 0, 1, lean_spec, solvers
    )
    queries += verify_keccak_arm64_symbol(
        elf_arm64, dump_arm64, "keccakF1600x1SHA3_12", 12, 12, 1, lean_spec, solvers
    )
    queries += verify_keccak_arm64_symbol(
        elf_arm64, dump_arm64, "keccakF1600x2SHA3_24", 24, 0, 2, lean_spec, solvers
    )
    return queries


def detect_solvers(require_solvers: bool) -> list[tuple[str, list[str]]]:
    found: list[tuple[str, list[str]]] = []
    bw = shutil.which("bitwuzla")
    z3 = shutil.which("z3")
    if bw:
        found.append(("bitwuzla", [bw]))
    if z3:
        found.append(("z3", [z3, "-in"]))
    if require_solvers and len(found) < 2:
        missing = [nm for nm, p in (("bitwuzla", bw), ("z3", z3)) if not p]
        raise SystemExit(f"smt_asm FAIL: missing required solvers {missing} (--require-solvers)")
    return found


def main() -> None:
    parser = argparse.ArgumentParser(description="Direct QF_BV / QF_UFBV SMT verifier for AES & Keccak assembly.")
    parser.add_argument("--require-solvers", action="store_true", help="Fail if bitwuzla or z3 is not in PATH.")
    args = parser.parse_args()

    solvers = detect_solvers(args.require_solvers)
    with tempfile.TemporaryDirectory(prefix="pqc-smt-asm-") as td:
        tmpdir = Path(td)
        aes_q = verify_aes_suite(tmpdir, solvers)
        keccak_q = verify_keccak_suite(tmpdir, solvers)

    if solvers:
        solver_desc = "+".join(name for name, _ in solvers)
        print(
            f"smt_asm PASS: verified 4 .s files / 8 ELF symbols "
            f"({aes_q} AES QF_UFBV + {keccak_q} Keccak QF_BV queries + 8 negative mutations) via {solver_desc}"
        )
    else:
        print(
            f"smt_asm STRUCTURAL_ONLY: lifted 4 .s files / 8 ELF symbols "
            f"({aes_q} AES + {keccak_q} Keccak SMT-LIB2 obligations generated; "
            f"solvers not in PATH; SMT queries and negative mutations skipped)"
        )


if __name__ == "__main__":
    main()
