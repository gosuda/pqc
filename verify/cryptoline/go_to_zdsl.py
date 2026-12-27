#!/usr/bin/env python3
"""Layer 3 CryptoLine lifter: translates linked Linux ELF disassembly of verified
Go ABIInternal scalar leaves and Tier C AVX2/NEON assembly leaves (amd64 and arm64)
into valid CryptoLine (.cl) procedures with P_arch bindings, carry/high-half wrapping
safety (adds/subs/mull), exact algebraic + range postconditions, and fail-closed checks."""

from __future__ import annotations

import re
import sys
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import simd_lifter  # noqa: E402

GO_OBJDUMP_LINE_RE = re.compile(
    r"^\s+\S+:\d+\s+0x([0-9a-f]+)\s+([0-9a-f]+)\s+([A-Z0-9.?]+)\s*(.*)$"
)
GNU_OBJDUMP_LINE_RE = re.compile(
    r"^\s*([0-9a-f]+):\s+([0-9a-f ]+?)\s{2,}([a-z0-9.]+)\s*(.*)$"
)

FORBIDDEN_OPS = frozenset({
    "DIV", "IDIV", "DIVL", "IDIVL", "DIVQ", "IDIVQ", "DIVW", "IDIVW",
    "SDIV", "UDIV", "SDIVW", "UDIVW",
    "CALL", "BL", "BLR", "BR",
    "JMP", "JE", "JNE", "JG", "JGE", "JL", "JLE", "JA", "JAE", "JB", "JBE",
    "JZ", "JNZ", "JS", "JNS", "B", "BEQ", "BNE", "BLT", "BGE", "BLE", "BGT",
    "CBZ", "CBNZ", "TBZ", "TBNZ",
})

AMD64_LEGACY_PREFIXES = frozenset({
    0xF0, 0xF2, 0xF3, 0x2E, 0x36, 0x3E, 0x26, 0x64, 0x65, 0x66, 0x67,
})

AMD64_REG64 = {
    "AX": "rax", "EAX": "rax", "AL": "rax",
    "BX": "rbx", "EBX": "rbx", "BL": "rbx",
    "CX": "rcx", "ECX": "rcx", "CL": "rcx",
    "DX": "rdx", "EDX": "rdx", "DL": "rdx",
    "SI": "rsi", "ESI": "rsi",
    "DI": "rdi", "EDI": "rdi",
    "BP": "rbp", "EBP": "rbp",
    "SP": "rsp", "RSP": "rsp",
    "R8": "r8", "R9": "r9", "R10": "r10", "R11": "r11",
    "R12": "r12", "R13": "r13", "R14": "r14", "R15": "r15",
}


def decode_amd64_prefixes(hex_bytes: str) -> tuple[bool, bool, bytes]:
    """Decode x86-64 legacy prefixes and optional REX byte, returning (has_66, has_rex_w, opcode_tail)."""
    raw = bytes.fromhex(hex_bytes)
    i = 0
    has_66 = False
    while i < len(raw) and raw[i] in AMD64_LEGACY_PREFIXES:
        if raw[i] == 0x66:
            has_66 = True
        i += 1
    has_rex_w = False
    if i < len(raw) and 0x40 <= raw[i] <= 0x4F:
        has_rex_w = bool(raw[i] & 0x08)
        i += 1
    return has_66, has_rex_w, raw[i:]


@dataclass(frozen=True)
class KernelSig:
    proc_name: str
    params: tuple[tuple[str, str], ...]  # (cl_type, name)
    ret_type: str
    pre_rbexp: str
    post_ebexp: str
    post_rbexp: str
    post_epilogue: tuple[str, ...] = ()


def _compress_spec(name: str, proc: str, d: int, ret_ty: str) -> KernelSig:
    two_d = 1 << d
    two_d1 = 1 << (d + 1)
    wrap_lo = 6658 * two_d
    return KernelSig(
        proc, (("uint16", "x"),), ret_ty,
        "x <u 3329@uint16",
        f"eqmod (post_r * 6658 + post_rem) (post_x * {two_d1} + 3329) ({wrap_lo})",
        f"and [r <u {two_d}@{ret_ty}, post_rem <u 6658@uint64]",
        (
            "vpc post_x@uint64 x;",
            f"mul post_xs@uint64 post_x {two_d1}@uint64;",
            "add post_num@uint64 post_xs 3329@uint64;",
            "vpc post_r@uint64 r;",
            f"subb post_nowrap@bit post_wdiff@uint64 post_num {wrap_lo}@uint64;",
            f"cmov post_q@uint64 post_nowrap post_r {two_d}@uint64;",
            f"assert true && or [and [post_nowrap = 1@bit, post_q = post_r], and [post_nowrap = 0@bit, post_r = 0@uint64, post_q = {two_d}@uint64]];",
            f"assume eqmod (post_q) (post_r) ({two_d}) && true;",
            "mul post_q6658@uint64 post_q 6658@uint64;",
            "sub post_rem@uint64 post_num post_q6658;",
        ),
    )


def _decompress_spec(proc: str, d: int, in_ty: str) -> KernelSig:
    two_d = 1 << d
    half = 1 << (d - 1)
    return KernelSig(
        proc, ((in_ty, "y"),), "uint16",
        f"y <u {two_d}@{in_ty}",
        f"(post_r * {two_d} + post_rem = post_y * 3329 + {half})",
        f"and [r <u 3329@uint16, post_rem <u {two_d}@uint32]",
        (
            "vpc post_y@uint32 y;",
            "vpc post_r@uint32 r;",
            "mul post_p@uint32 post_y 3329@uint32;",
            f"add post_num@uint32 post_p {half}@uint32;",
            f"mul post_lo@uint32 post_r {two_d}@uint32;",
            "assert true && post_lo <=u post_num;",
            "sub post_rem@uint32 post_num post_lo;",
        ),
    )


def _usehint_spec(proc: str, gamma2: int, m: int) -> KernelSig:
    two_g2 = 2 * gamma2
    bound = two_g2 + 1
    return KernelSig(
        proc, (("uint8", "h"), ("uint32", "a")), "uint32",
        "and [h <u 2@uint8, a <u 8380417@uint32]",
        f"eqmod (post_r64 * {two_g2} + post_diff) (post_a64) (8380417)",
        f"and [r <u {m}@uint32, (-{bound})@sint64 <=s post_diff, post_diff <=s {bound}@sint64]",
        (
            "vpc post_r64@sint64 r;",
            "vpc post_a64@sint64 a;",
            f"mul post_prod@sint64 post_r64 {two_g2}@sint64;",
            "sub post_raw@sint64 post_a64 post_prod;",
            "sub post_hi_t@sint64 4190208@sint64 post_raw;",
            "sars post_hi_m@sint64 post_d_hi@uint63 post_hi_t 63;",
            "and post_hi_adj@sint64 post_hi_m 8380417@sint64;",
            "assert true && or [post_hi_adj = 0@sint64, post_hi_adj = 8380417@sint64];",
            "assume eqmod (post_hi_adj) (0) (8380417) && true;",
            "sub post_c1@sint64 post_raw post_hi_adj;",
            "add post_lo_t@sint64 post_c1 4190208@sint64;",
            "sars post_lo_m@sint64 post_d_lo@uint63 post_lo_t 63;",
            "and post_lo_adj@sint64 post_lo_m 8380417@sint64;",
            "assert true && or [post_lo_adj = 0@sint64, post_lo_adj = 8380417@sint64];",
            "assume eqmod (post_lo_adj) (0) (8380417) && true;",
            "add post_diff@sint64 post_c1 post_lo_adj;",
        ),
    )


KERNEL_SPECS: dict[str, KernelSig] = {
    "MontgomeryReduce": KernelSig(
        "montgomery_reduce", (("sint32", "a"),), "sint16",
        "and [(-109084672)@sint32 <=s a, a <s 109084672@sint32]",
        "eqmod (r * 65536) (a) (3329)",
        "and [(-3329)@sint16 <s r, r <s 3329@sint16]",
        (
            "spl br_ahi@sint16 br_a16@uint16 a 16;",
            "cast br_a16s@sint16 br_a16;",
            "mulj br_tf@sint32 br_a16s (-3327)@sint16;",
            "spl br_thi@sint16 br_tlo@uint16 br_tf 16;",
            "cast br_t@sint16 br_tlo;",
            "vpc br_t32@sint32 br_t;",
            "vpc br_r32@sint32 r;",
            "mul br_tq@sint32 br_t32 3329@sint32;",
            "sub br_lhs@sint32 a br_tq;",
            "mul br_rhs@sint32 br_r32 65536@sint32;",
            "assert true && br_lhs = br_rhs;",
            "assume (a - br_t32 * 3329 = r * 65536) && true;",
        ),
    ),
    "BarrettReduce": KernelSig(
        "barrett_reduce", (("sint16", "a"),), "sint16",
        "true",
        "eqmod (r) (a) (3329)",
        "and [(-1664)@sint16 <=s r, r <=s 1664@sint16]",
        (
            "vpc br_a32@sint32 a;",
            "mul br_va@sint32 20159@sint32 br_a32;",
            "add br_sum@sint32 br_va 33554432@sint32;",
            "sars br_qh@sint32 br_lo@uint26 br_sum 26;",
            "mul br_tq@sint32 br_qh 3329@sint32;",
            "vpc br_r32@sint32 r;",
            "add br_chk@sint32 br_r32 br_tq;",
            "assert true && br_chk = br_a32;",
            "assume (r + br_qh * 3329 = a) && true;",
        ),
    ),
    "MLKEMCanonicalize": KernelSig(
        "mlkem_canonicalize", (("sint16", "a"),), "uint16",
        "true",
        "eqmod (r) (a) (3329)",
        "r <u 3329@uint16",
        (
            "vpc br_a32@sint32 a;",
            "mul br_va@sint32 20159@sint32 br_a32;",
            "add br_sum@sint32 br_va 33554432@sint32;",
            "sars br_qh@sint32 br_lo@uint26 br_sum 26;",
            "mul br_tq@sint32 br_qh 3329@sint32;",
            "sub br_diff@sint32 br_a32 br_tq;",
            "sars br_m@sint32 br_mlo@uint31 br_diff 31;",
            "add br_k@sint32 br_qh br_m;",
            "mul br_kq@sint32 br_k 3329@sint32;",
            "vpc br_r32@sint32 r;",
            "add br_chk@sint32 br_r32 br_kq;",
            "assert true && br_chk = br_a32;",
            "assume (r + br_k * 3329 = a) && true;",
        ),
    ),
    "MLKEMPack12Pair": KernelSig(
        "mlkem_pack12_pair", (("uint16", "t0"), ("uint16", "t1")), "uint32",
        "and [t0 <u 3329@uint16, t1 <u 3329@uint16]",
        "(r = post_a0 + post_a1 * 4096)",
        "and [r <u 16777216@uint32, post_r_lo32 = post_a0, post_r_hi32 = post_a1]",
        (
            "vpc post_a0@uint32 t0;",
            "vpc post_a1@uint32 t1;",
            "mul post_hi@uint32 post_a1 4096@uint32;",
            "add post_sum@uint32 post_a0 post_hi;",
            "assert true && r = post_sum;",
            "assume (r = post_a0 + post_a1 * 4096) && true;",
            "spl post_r_hi@uint20 post_r_lo@uint12 r 12;",
            "vpc post_r_lo32@uint32 post_r_lo;",
            "vpc post_r_hi32@uint32 post_r_hi;",
        ),
    ),
    "Compress1": _compress_spec("Compress1", "compress1", 1, "uint8"),
    "Decompress1": KernelSig(
        "decompress1", (("uint8", "y"),), "uint16",
        "y <u 2@uint8",
        "(r = y * 1665)",
        "r <u 3329@uint16",
        (
            "vpc post_y16@uint16 y;",
            "mul post_exp@uint16 post_y16 1665@uint16;",
            "assert true && r = post_exp;",
            "assume (r = y * 1665) && true;",
        ),
    ),
    "Compress4": _compress_spec("Compress4", "compress4", 4, "uint8"),
    "Decompress4": _decompress_spec("decompress4", 4, "uint8"),
    "Compress5": _compress_spec("Compress5", "compress5", 5, "uint8"),
    "Decompress5": _decompress_spec("decompress5", 5, "uint8"),
    "Compress10": _compress_spec("Compress10", "compress10", 10, "uint16"),
    "Decompress10": _decompress_spec("decompress10", 10, "uint16"),
    "Compress11": _compress_spec("Compress11", "compress11", 11, "uint16"),
    "Decompress11": _decompress_spec("decompress11", 11, "uint16"),
    "MLDSAMontgomeryReduce": KernelSig(
        "mldsa_montgomery_reduce", (("sint64", "a"),), "sint32",
        "and [(-17996808470921216)@sint64 <=s a, a <s 17996808470921216@sint64]",
        "eqmod (r * 4294967296) (a) (8380417)",
        "and [(-8380417)@sint32 <s r, r <s 8380417@sint32]",
        (
            "spl br_ahi@sint32 br_a32@uint32 a 32;",
            "cast br_a32s@sint32 br_a32;",
            "mulj br_tf@sint64 br_a32s 58728449@sint32;",
            "spl br_thi@sint32 br_tlo@uint32 br_tf 32;",
            "cast br_t@sint32 br_tlo;",
            "vpc br_t64@sint64 br_t;",
            "vpc br_r64@sint64 r;",
            "mul br_tq@sint64 br_t64 8380417@sint64;",
            "sub br_lhs@sint64 a br_tq;",
            "mul br_rhs@sint64 br_r64 4294967296@sint64;",
            "assert true && br_lhs = br_rhs;",
            "assume (a - br_t64 * 8380417 = r * 4294967296) && true;",
        ),
    ),
    "MLDSAReduce32": KernelSig(
        "mldsa_reduce32", (("sint32", "a"),), "sint32",
        "a <=s 2143289343@sint32",
        "eqmod (r) (a) (8380417)",
        "and [(-6283009)@sint32 <=s r, r <=s 6283008@sint32]",
        (
            "add br_sum@sint32 a 4194304@sint32;",
            "sars br_t@sint32 br_lo@uint23 br_sum 23;",
            "vpc br_a64@sint64 a;",
            "vpc br_t64@sint64 br_t;",
            "vpc br_r64@sint64 r;",
            "mul br_tq@sint64 br_t64 8380417@sint64;",
            "add br_chk@sint64 br_r64 br_tq;",
            "assert true && br_chk = br_a64;",
            "assume (r + br_t64 * 8380417 = a) && true;",
        ),
    ),
    "MLDSAFreeze": KernelSig(
        "mldsa_freeze", (("sint32", "a"),), "uint32",
        "a <=s 2143289343@sint32",
        "eqmod (r) (a) (8380417)",
        "r <u 8380417@uint32",
        (
            "add br_sum@sint32 a 4194304@sint32;",
            "sars br_t@sint32 br_lo@uint23 br_sum 23;",
            "vpc br_a64@sint64 a;",
            "vpc br_t64@sint64 br_t;",
            "mul br_tq@sint64 br_t64 8380417@sint64;",
            "sub br_diff@sint64 br_a64 br_tq;",
            "sars br_m@sint64 br_mlo@uint63 br_diff 63;",
            "add br_k@sint64 br_t64 br_m;",
            "mul br_kq@sint64 br_k 8380417@sint64;",
            "vpc br_r64@sint64 r;",
            "add br_chk@sint64 br_r64 br_kq;",
            "assert true && br_chk = br_a64;",
            "assume (r + br_k * 8380417 = a) && true;",
        ),
    ),
    "MLDSAPower2RoundPacked": KernelSig(
        "mldsa_power2round_packed", (("uint32", "a"),), "uint64",
        "a <u 8380417@uint32",
        "(post_a1 * 8192 + post_a0 = a)",
        "and [post_a1 <u 1024@uint32, (-4095)@sint32 <=s post_a0, post_a0 <=s 4096@sint32]",
        (
            "spl post_a1@uint32 post_a0_u@uint32 r 32;",
            "cast post_a0@sint32 post_a0_u;",
            "vpc br_a64@sint64 a;",
            "vpc br_a1@sint64 post_a1;",
            "vpc br_a0@sint64 post_a0;",
            "mul br_hi@sint64 br_a1 8192@sint64;",
            "add br_rec@sint64 br_hi br_a0;",
            "assert true && br_rec = br_a64;",
            "assume (post_a1 * 8192 + post_a0 = a) && true;",
        ),
    ),
    "MLDSADecompose95232Packed": KernelSig(
        "mldsa_decompose95232_packed", (("uint32", "a"),), "uint64",
        "a <u 8380417@uint32",
        "eqmod (post_r1 * 190464 + post_r0) (a) (8380417)",
        "and [post_r1 <u 44@uint32, (-95232)@sint32 <=s post_r0, post_r0 <=s 95232@sint32]",
        (
            "spl post_r1@uint32 post_r0_u@uint32 r 32;",
            "cast post_r0@sint32 post_r0_u;",
            "vpc br_a64@sint64 a;",
            "vpc br_r1@sint64 post_r1;",
            "vpc br_r0@sint64 post_r0;",
            "mul br_hi@sint64 br_r1 190464@sint64;",
            "add br_rec@sint64 br_hi br_r0;",
            "sub br_diff@sint64 br_rec br_a64;",
            "assert true && or [br_diff = 0@sint64, br_diff = 8380417@sint64, br_diff = (-8380417)@sint64];",
            "assume eqmod (post_r1 * 190464 + post_r0) (a) (8380417) && true;",
        ),
    ),
    "MLDSADecompose261888Packed": KernelSig(
        "mldsa_decompose261888_packed", (("uint32", "a"),), "uint64",
        "a <u 8380417@uint32",
        "eqmod (post_r1 * 523776 + post_r0) (a) (8380417)",
        "and [post_r1 <u 16@uint32, (-261888)@sint32 <=s post_r0, post_r0 <=s 261888@sint32]",
        (
            "spl post_r1@uint32 post_r0_u@uint32 r 32;",
            "cast post_r0@sint32 post_r0_u;",
            "vpc br_a64@sint64 a;",
            "vpc br_r1@sint64 post_r1;",
            "vpc br_r0@sint64 post_r0;",
            "mul br_hi@sint64 br_r1 523776@sint64;",
            "add br_rec@sint64 br_hi br_r0;",
            "sub br_diff@sint64 br_rec br_a64;",
            "assert true && or [br_diff = 0@sint64, br_diff = 8380417@sint64, br_diff = (-8380417)@sint64];",
            "assume eqmod (post_r1 * 523776 + post_r0) (a) (8380417) && true;",
        ),
    ),
    "MLDSAUseHint95232": _usehint_spec("mldsa_usehint95232", 95232, 44),
    "MLDSAUseHint261888": _usehint_spec("mldsa_usehint261888", 261888, 16),
}


@dataclass(frozen=True)
class Insn:
    addr: str
    hex_bytes: str
    op: str
    ops: str


def parse_objdump_func(text: str, symbol: str) -> list[Insn]:
    insns: list[Insn] = []
    active = False
    for raw in text.splitlines():
        if raw.startswith("TEXT "):
            if active:
                break
            if f" {symbol}(SB)" in raw or f" {symbol}.abi0(SB)" in raw:
                active = True
            continue
        if raw.endswith(">:"):
            if active:
                break
            if f"<{symbol}>:" in raw or f"<{symbol}.abi0>:" in raw:
                active = True
            continue
        if not active:
            continue
        m = GO_OBJDUMP_LINE_RE.match(raw)
        if m:
            insns.append(Insn(m.group(1), m.group(2), m.group(3).upper(), m.group(4).strip()))
            if m.group(3).upper() == "RET":
                break
            continue
        m2 = GNU_OBJDUMP_LINE_RE.match(raw)
        if m2:
            op = m2.group(3).upper()
            insns.append(Insn(m2.group(1), m2.group(2).replace(" ", ""), op, m2.group(4).strip()))
            if op == "RET":
                break
    return insns


def _parse_int(tok: str) -> int:
    s = tok.strip()
    if s.startswith("$"):
        s = s[1:]
    if s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    if "<<" in s:
        lhs, rhs = s.split("<<", 1)
        return _parse_int(lhs) << _parse_int(rhs)
    return int(s, 0)


def _u64(v: int) -> str:
    return f"{v & 0xFFFFFFFFFFFFFFFF}@uint64"


def _u32(v: int) -> str:
    return f"{v & 0xFFFFFFFF}@uint32"


class _Lifter:
    def __init__(self, arch: str, symbol: str, declared: set[str]) -> None:
        self.arch = arch
        self.symbol = symbol
        self.tmp_id = 0
        self.declared: set[str] = set(declared)
        self.stmts: list[str] = []

    def fresh(self, prefix: str = "t") -> str:
        self.tmp_id += 1
        return f"{prefix}_{self.tmp_id}"

    def decl(self, name: str, ty: str = "uint64") -> str:
        self.declared.add(name)
        return f"{name}@{ty}"

    def emit(self, stmt: str) -> None:
        self.stmts.append(f"  {stmt}")

    def emit_wrap_arith(self, kind: str, dst: str, lhs: str, rhs: str, bits: int) -> None:
        """Emit carry/high-half wrapping add/sub/mul so cv never fails overflow safety."""
        ty = f"uint{bits}"
        res = self.fresh("w")
        if kind == "add":
            cf = self.fresh("cf")
            self.emit(f"adds {self.decl(cf, 'bit')} {self.decl(res, ty)} {lhs} {rhs};")
        elif kind == "sub":
            bf = self.fresh("bf")
            self.emit(f"subb {self.decl(bf, 'bit')} {self.decl(res, ty)} {lhs} {rhs};")
        elif kind == "mul":
            hi = self.fresh("mh")
            self.emit(f"mull {self.decl(hi, ty)} {self.decl(res, ty)} {lhs} {rhs};")
        else:
            raise ValueError(f"unsupported wrapping arithmetic op {kind}")
        if dst == res:
            return
        self.emit(f"mov {self.decl(dst, ty)} {res};")

    def _amd64_reg(self, tok: str) -> str:
        name = tok.strip().upper()
        if name not in AMD64_REG64:
            raise ValueError(f"unsupported amd64 operand {tok!r} in {self.symbol}")
        return AMD64_REG64[name]

    def _amd64_val32(self, tok: str) -> str:
        t = tok.strip()
        if t.startswith("$"):
            return _u32(_parse_int(t))
        r = self._amd64_reg(t)
        hi, lo = self.fresh("hi"), self.fresh("lo")
        self.emit(f"spl {self.decl(hi, 'uint32')} {self.decl(lo, 'uint32')} {r} 32;")
        return lo

    def _amd64_val64(self, tok: str) -> str:
        t = tok.strip()
        if t.startswith("$"):
            return _u64(_parse_int(t))
        return self._amd64_reg(t)

    def _amd64_store32(self, dst_reg: str, val32: str) -> None:
        self.emit(f"vpc {self.decl(dst_reg, 'uint64')} {val32};")

    def lift_amd64(self, insn: Insn) -> None:
        op = insn.op
        ops = insn.ops
        if "morestack" in ops.lower():
            raise ValueError(f"forbidden runtime.morestack in {self.symbol}")
        if op in FORBIDDEN_OPS:
            raise ValueError(f"forbidden instruction {op} {ops} in {self.symbol}")
        if op in ("RET", "NOP", "INT"):
            return

        parts = [p.strip() for p in ops.split(",")] if ops else []

        if op in ("MOVQ", "MOVL"):
            dst = self._amd64_reg(parts[1])
            if op == "MOVQ":
                self.emit(f"mov {self.decl(dst, 'uint64')} {self._amd64_val64(parts[0])};")
            else:
                v = self._amd64_val32(parts[0])
                self._amd64_store32(dst, v)
            return

        if op == "MOVSX":
            src = self._amd64_reg(parts[0])
            dst = self._amd64_reg(parts[1])
            _, _, opcode = decode_amd64_prefixes(insn.hex_bytes)
            if opcode[:2] == b"\x0f\xbe":
                width = 8
            elif opcode[:2] == b"\x0f\xbf":
                width = 16
            else:
                raise ValueError(f"unexpected MOVSX opcode {insn.hex_bytes!r} in {self.symbol}")
            hi, lo, s, sext = self.fresh(), self.fresh(), self.fresh(), self.fresh()
            self.emit(f"spl {self.decl(hi, f'uint{64 - width}')} {self.decl(lo, f'uint{width}')} {src} {width};")
            self.emit(f"cast {self.decl(s, f'sint{width}')} {lo};")
            self.emit(f"vpc {self.decl(sext, 'sint64')} {s};")
            self.emit(f"cast {self.decl(dst, 'uint64')} {sext};")
            return

        if op == "MOVSXD":
            src = self._amd64_reg(parts[0])
            dst = self._amd64_reg(parts[1])
            hi, lo, s, sext = self.fresh(), self.fresh(), self.fresh(), self.fresh()
            self.emit(f"spl {self.decl(hi, 'uint32')} {self.decl(lo, 'uint32')} {src} 32;")
            self.emit(f"cast {self.decl(s, 'sint32')} {lo};")
            self.emit(f"vpc {self.decl(sext, 'sint64')} {s};")
            self.emit(f"cast {self.decl(dst, 'uint64')} {sext};")
            return

        if op == "MOVZX":
            src = self._amd64_reg(parts[0])
            dst = self._amd64_reg(parts[1])
            _, _, opcode = decode_amd64_prefixes(insn.hex_bytes)
            if opcode[:2] == b"\x0f\xb6":
                width = 8
            elif opcode[:2] == b"\x0f\xb7":
                width = 16
            else:
                raise ValueError(f"unexpected MOVZX opcode {insn.hex_bytes!r} in {self.symbol}")
            hi, lo = self.fresh(), self.fresh()
            self.emit(f"spl {self.decl(hi, f'uint{64 - width}')} {self.decl(lo, f'uint{width}')} {src} {width};")
            self.emit(f"vpc {self.decl(dst, 'uint64')} {lo};")
            return

        if op in ("ADDL", "SUBL", "ANDL", "ORL", "XORL"):
            s = self._amd64_val32(parts[0])
            dst = self._amd64_reg(parts[1])
            d = self._amd64_val32(parts[1])
            res = self.fresh()
            if op == "ADDL":
                self.emit_wrap_arith("add", res, d, s, 32)
            elif op == "SUBL":
                self.emit_wrap_arith("sub", res, d, s, 32)
            else:
                cl_op = {"ANDL": "and", "ORL": "or", "XORL": "xor"}[op]
                self.emit(f"{cl_op} {self.decl(res, 'uint32')} {d} {s};")
            self._amd64_store32(dst, res)
            return

        if op in ("ADDQ", "SUBQ", "ANDQ", "ORQ", "XORQ"):
            s = self._amd64_val64(parts[0])
            dst = self._amd64_reg(parts[1])
            if op == "ADDQ":
                self.emit_wrap_arith("add", dst, dst, s, 64)
            elif op == "SUBQ":
                self.emit_wrap_arith("sub", dst, dst, s, 64)
            else:
                cl_op = {"ANDQ": "and", "ORQ": "or", "XORQ": "xor"}[op]
                self.emit(f"{cl_op} {self.decl(dst, 'uint64')} {dst} {s};")
            return

        if op in ("IMULL", "IMULQ"):
            bits = 32 if op == "IMULL" else 64
            if len(parts) == 3:
                imm, src_tok, dst_tok = parts
                lhs = self._amd64_val32(src_tok) if bits == 32 else self._amd64_val64(src_tok)
                rhs = _u32(_parse_int(imm)) if bits == 32 else _u64(_parse_int(imm))
                dst = self._amd64_reg(dst_tok)
            elif len(parts) == 2:
                lhs = self._amd64_val32(parts[1]) if bits == 32 else self._amd64_val64(parts[1])
                rhs = self._amd64_val32(parts[0]) if bits == 32 else self._amd64_val64(parts[0])
                dst = self._amd64_reg(parts[1])
            else:
                raise ValueError(f"unsupported {op} arity: {ops}")
            res = self.fresh()
            self.emit_wrap_arith("mul", res, lhs, rhs, bits)
            if bits == 32:
                self._amd64_store32(dst, res)
            else:
                self.emit(f"mov {self.decl(dst, 'uint64')} {res};")
            return

        if op in ("SHLL", "SHRL", "SARL", "SHLQ", "SHRQ", "SARQ"):
            cnt = _parse_int(parts[0])
            dst = self._amd64_reg(parts[1])
            bits = 32 if op.endswith("L") else 64
            val = self._amd64_val32(parts[1]) if bits == 32 else dst
            res = self.fresh()
            if op.startswith("SHL"):
                self.emit(f"shl {self.decl(res, f'uint{bits}')} {val} {cnt};")
            elif op.startswith("SHR"):
                lo = self.fresh("srlo")
                self.emit(f"shrs {self.decl(res, f'uint{bits}')} {self.decl(lo, f'uint{cnt}')} {val} {cnt};")
            else:
                sv, out_s, disc = self.fresh(), self.fresh(), self.fresh()
                self.emit(f"cast {self.decl(sv, f'sint{bits}')} {val};")
                self.emit(f"sars {self.decl(out_s, f'sint{bits}')} {self.decl(disc, f'uint{cnt}')} {sv} {cnt};")
                self.emit(f"cast {self.decl(res, f'uint{bits}')} {out_s};")
            if bits == 32:
                self._amd64_store32(dst, res)
            else:
                self.emit(f"mov {self.decl(dst, 'uint64')} {res};")
            return

        if op in ("NEGQ", "NOTQ", "DECQ", "INCQ"):
            dst = self._amd64_reg(parts[0])
            if op == "NEGQ":
                self.emit_wrap_arith("sub", dst, "0@uint64", dst, 64)
            elif op == "NOTQ":
                self.emit(f"not {self.decl(dst, 'uint64')} {dst};")
            elif op == "DECQ":
                self.emit_wrap_arith("sub", dst, dst, "1@uint64", 64)
            else:
                self.emit_wrap_arith("add", dst, dst, "1@uint64", 64)
            return

        if op in ("LEAL", "LEAQ"):
            dst = self._amd64_reg(parts[1])
            expr = self._lift_lea_expr(parts[0], 32 if op == "LEAL" else 64)
            if op == "LEAL":
                self._amd64_store32(dst, expr)
            else:
                self.emit(f"mov {self.decl(dst, 'uint64')} {expr};")
            return

        if op in ("TESTW", "TESTL", "TESTQ"):
            mask_bits = {"TESTW": 16, "TESTL": 32, "TESTQ": 64}[op]
            lhs = self._amd64_val64(parts[0])
            rhs = self._amd64_val64(parts[1])
            andv = self.fresh("tst")
            mask = (1 << mask_bits) - 1
            self.emit(f"and {self.decl(andv, 'uint64')} {lhs} {rhs};")
            if mask_bits < 64:
                self.emit(f"and {self.decl(andv, 'uint64')} {andv} {mask}@uint64;")
            self.emit(f"seteq {self.decl('flag_zf', 'bit')} {andv} 0@uint64;")
            return

        if op in ("CMOVNE", "CMOVEQ"):
            src = self._amd64_reg(parts[0])
            dst = self._amd64_reg(parts[1])
            has_66, has_rex_w, opcode = decode_amd64_prefixes(insn.hex_bytes)
            if opcode[:2] not in (b"\x0f\x44", b"\x0f\x45"):
                raise ValueError(f"unexpected {op} opcode {insn.hex_bytes!r} in {self.symbol}")
            cond = "flag_zf"
            if op == "CMOVNE":
                cond = self.fresh("nzf")
                self.emit(f"not {self.decl(cond, 'bit')} flag_zf;")
            if has_66 and not has_rex_w:
                shi, slo, dhi, dlo, sel = (self.fresh() for _ in range(5))
                self.emit(f"spl {self.decl(shi, 'uint48')} {self.decl(slo, 'uint16')} {src} 16;")
                self.emit(f"spl {self.decl(dhi, 'uint48')} {self.decl(dlo, 'uint16')} {dst} 16;")
                self.emit(f"cmov {self.decl(sel, 'uint16')} {cond} {slo} {dlo};")
                self.emit(f"join {self.decl(dst, 'uint64')} {dhi} {sel};")
            elif not has_rex_w:
                shi, slo, dhi, dlo, sel = (self.fresh() for _ in range(5))
                self.emit(f"spl {self.decl(shi, 'uint32')} {self.decl(slo, 'uint32')} {src} 32;")
                self.emit(f"spl {self.decl(dhi, 'uint32')} {self.decl(dlo, 'uint32')} {dst} 32;")
                self.emit(f"cmov {self.decl(sel, 'uint32')} {cond} {slo} {dlo};")
                self._amd64_store32(dst, sel)
            else:
                self.emit(f"cmov {self.decl(dst, 'uint64')} {cond} {src} {dst};")
            return

        raise ValueError(f"unsupported amd64 instruction {op} {ops} in {self.symbol}")

    def _lift_lea_expr(self, mem: str, bits: int) -> str:
        m = re.match(r"^(-?(?:0x)?[0-9a-fA-F]+)?\(([A-Z0-9]+)\)(?:\(([A-Z0-9]+)\*([1248])\))?$", mem)
        if not m:
            raise ValueError(f"unsupported LEA memory operand {mem!r} in {self.symbol}")
        disp_str, base_tok, idx_tok, scale_str = m.groups()
        cur = self._amd64_val32(base_tok) if bits == 32 else self._amd64_reg(base_tok)
        if idx_tok:
            idx = self._amd64_val32(idx_tok) if bits == 32 else self._amd64_reg(idx_tok)
            scale = int(scale_str)
            if scale > 1:
                scaled = self.fresh()
                self.emit_wrap_arith("mul", scaled, idx, f"{scale}@uint{bits}", bits)
                idx = scaled
            sumv = self.fresh()
            self.emit_wrap_arith("add", sumv, cur, idx, bits)
            cur = sumv
        if disp_str:
            disp = _parse_int(disp_str)
            if bits == 64 and disp > 0x7FFFFFFF:
                disp -= 1 << 32
            if disp != 0:
                sumv = self.fresh()
                imm = _u32(disp) if bits == 32 else _u64(disp)
                self.emit_wrap_arith("add", sumv, cur, imm, bits)
                cur = sumv
        return cur

    def _arm64_reg(self, tok: str) -> str:
        t = tok.strip().upper()
        if t == "ZR":
            return "0@uint64"
        if re.match(r"^R([0-9]|1[0-9]|2[0-9]|30)$", t):
            return f"x{t[1:]}"
        raise ValueError(f"unsupported arm64 register {tok!r} in {self.symbol}")

    def _arm64_val(self, tok: str, bits: int = 64) -> str:
        t = tok.strip()
        if t.startswith("$"):
            v = _parse_int(t)
            return _u32(v) if bits == 32 else _u64(v)
        for sym, kind in (("<<", "shl"), (">>", "shr"), ("->", "sar")):
            if sym in t:
                r_tok, cnt_tok = t.split(sym, 1)
                reg = self._arm64_reg(r_tok)
                cnt = _parse_int(cnt_tok)
                if bits == 32:
                    hi, lo = self.fresh(), self.fresh()
                    self.emit(f"spl {self.decl(hi, 'uint32')} {self.decl(lo, 'uint32')} {reg} 32;")
                    reg = lo
                out = self.fresh()
                if kind == "shl":
                    self.emit(f"shl {self.decl(out, f'uint{bits}')} {reg} {cnt};")
                elif kind == "shr":
                    lo = self.fresh("srlo")
                    self.emit(f"shrs {self.decl(out, f'uint{bits}')} {self.decl(lo, f'uint{cnt}')} {reg} {cnt};")
                else:
                    sv, os_, disc = self.fresh(), self.fresh(), self.fresh()
                    self.emit(f"cast {self.decl(sv, f'sint{bits}')} {reg};")
                    self.emit(f"sars {self.decl(os_, f'sint{bits}')} {self.decl(disc, f'uint{cnt}')} {sv} {cnt};")
                    self.emit(f"cast {self.decl(out, f'uint{bits}')} {os_};")
                return out
        reg = self._arm64_reg(t)
        if bits == 32:
            if reg == "0@uint64":
                return "0@uint32"
            hi, lo = self.fresh(), self.fresh()
            self.emit(f"spl {self.decl(hi, 'uint32')} {self.decl(lo, 'uint32')} {reg} 32;")
            return lo
        return reg

    def lift_arm64(self, insn: Insn) -> None:
        op = insn.op
        ops = insn.ops
        if "morestack" in ops.lower():
            raise ValueError(f"forbidden runtime.morestack in {self.symbol}")
        if op in FORBIDDEN_OPS:
            raise ValueError(f"forbidden instruction {op} {ops} in {self.symbol}")
        if op in ("RET", "NOP"):
            return

        parts = [p.strip() for p in ops.split(",")] if ops else []

        if op == "MOVD":
            src = self._arm64_val(parts[0], 64)
            dst = self._arm64_reg(parts[1])
            self.emit(f"mov {self.decl(dst, 'uint64')} {src};")
            return

        if op == "MOVW":
            src = self._arm64_val(parts[0], 32)
            dst = self._arm64_reg(parts[1])
            self.emit(f"vpc {self.decl(dst, 'uint64')} {src};")
            return

        if op == "MOVK":
            m = re.match(r"^\$\((\d+)<<(\d+)\)$", parts[0].replace(" ", ""))
            if m:
                imm, shift = int(m.group(1)), int(m.group(2))
            else:
                imm, shift = _parse_int(parts[0]), 0
            dst = self._arm64_reg(parts[1])
            clear_mask = ~(0xFFFF << shift) & 0xFFFFFFFFFFFFFFFF
            ins_val = (imm & 0xFFFF) << shift
            self.emit(f"and {self.decl(dst, 'uint64')} {dst} {clear_mask}@uint64;")
            self.emit(f"or {self.decl(dst, 'uint64')} {dst} {ins_val}@uint64;")
            return

        if op in ("SXTH", "SXTW"):
            width = 16 if op == "SXTH" else 32
            src = self._arm64_reg(parts[0])
            dst = self._arm64_reg(parts[1])
            hi, lo, sv, sext = self.fresh(), self.fresh(), self.fresh(), self.fresh()
            self.emit(f"spl {self.decl(hi, f'uint{64 - width}')} {self.decl(lo, f'uint{width}')} {src} {width};")
            self.emit(f"cast {self.decl(sv, f'sint{width}')} {lo};")
            self.emit(f"vpc {self.decl(sext, 'sint64')} {sv};")
            self.emit(f"cast {self.decl(dst, 'uint64')} {sext};")
            return

        if op in ("ADD", "SUB", "AND", "ORR", "EOR", "MUL", "ADDW", "SUBW", "ANDW", "ORRW", "EORW", "MULW"):
            bits = 32 if op.endswith("W") else 64
            base_op = op[:-1] if bits == 32 else op
            cl_op = {"ADD": "add", "SUB": "sub", "AND": "and", "ORR": "or", "EOR": "xor", "MUL": "mul"}[base_op]
            if len(parts) == 3:
                rhs = self._arm64_val(parts[0], bits)
                lhs = self._arm64_val(parts[1], bits)
                dst = self._arm64_reg(parts[2])
            else:
                rhs = self._arm64_val(parts[0], bits)
                lhs = self._arm64_val(parts[1], bits)
                dst = self._arm64_reg(parts[1])
            if bits == 32:
                res = self.fresh()
                if cl_op in ("add", "sub", "mul"):
                    self.emit_wrap_arith(cl_op, res, lhs, rhs, 32)
                else:
                    self.emit(f"{cl_op} {self.decl(res, 'uint32')} {lhs} {rhs};")
                self.emit(f"vpc {self.decl(dst, 'uint64')} {res};")
            elif cl_op in ("add", "sub", "mul"):
                self.emit_wrap_arith(cl_op, dst, lhs, rhs, 64)
            else:
                self.emit(f"{cl_op} {self.decl(dst, 'uint64')} {lhs} {rhs};")
            return

        if op in ("BIC", "BICW"):
            bits = 32 if op == "BICW" else 64
            rhs = self._arm64_val(parts[0], bits)
            lhs = self._arm64_val(parts[1], bits)
            dst = self._arm64_reg(parts[2])
            inv = self.fresh()
            self.emit(f"not {self.decl(inv, f'uint{bits}')} {rhs};")
            if bits == 32:
                res = self.fresh()
                self.emit(f"and {self.decl(res, 'uint32')} {lhs} {inv};")
                self.emit(f"vpc {self.decl(dst, 'uint64')} {res};")
            else:
                self.emit(f"and {self.decl(dst, 'uint64')} {lhs} {inv};")
            return

        if op in ("MVN", "MVNW"):
            bits = 32 if op == "MVNW" else 64
            src = self._arm64_val(parts[0], bits)
            dst = self._arm64_reg(parts[1])
            if bits == 32:
                res = self.fresh()
                self.emit(f"not {self.decl(res, 'uint32')} {src};")
                self.emit(f"vpc {self.decl(dst, 'uint64')} {res};")
            else:
                self.emit(f"not {self.decl(dst, 'uint64')} {src};")
            return

        if op in ("LSL", "LSR", "ASR", "LSLW", "LSRW", "ASRW"):
            bits = 32 if op.endswith("W") else 64
            cnt = _parse_int(parts[0])
            src = self._arm64_val(parts[1], bits)
            dst = self._arm64_reg(parts[2])
            res = self.fresh()
            if op.startswith("LSL"):
                self.emit(f"shl {self.decl(res, f'uint{bits}')} {src} {cnt};")
            elif op.startswith("LSR"):
                lo = self.fresh("srlo")
                self.emit(f"shrs {self.decl(res, f'uint{bits}')} {self.decl(lo, f'uint{cnt}')} {src} {cnt};")
            else:
                sv, os_, disc = self.fresh(), self.fresh(), self.fresh()
                self.emit(f"cast {self.decl(sv, f'sint{bits}')} {src};")
                self.emit(f"sars {self.decl(os_, f'sint{bits}')} {self.decl(disc, f'uint{cnt}')} {sv} {cnt};")
                self.emit(f"cast {self.decl(res, f'uint{bits}')} {os_};")
            if bits == 32:
                self.emit(f"vpc {self.decl(dst, 'uint64')} {res};")
            else:
                self.emit(f"mov {self.decl(dst, 'uint64')} {res};")
            return

        if op in ("MSUB", "MSUBW", "MADD", "MADDW"):
            bits = 32 if op.endswith("W") else 64
            rm = self._arm64_val(parts[0], bits)
            ra = self._arm64_val(parts[1], bits)
            rn = self._arm64_val(parts[2], bits)
            dst = self._arm64_reg(parts[3])
            prod, res = self.fresh(), self.fresh()
            self.emit_wrap_arith("mul", prod, rn, rm, bits)
            comb = "sub" if op.startswith("MSUB") else "add"
            self.emit_wrap_arith(comb, res, ra, prod, bits)
            if bits == 32:
                self.emit(f"vpc {self.decl(dst, 'uint64')} {res};")
            else:
                self.emit(f"mov {self.decl(dst, 'uint64')} {res};")
            return

        if op == "SBFX":
            lsb = _parse_int(parts[0])
            rn = self._arm64_val(parts[1], 64)
            width = _parse_int(parts[2])
            dst = self._arm64_reg(parts[3])
            sh = self.fresh()
            if lsb > 0:
                lo = self.fresh("srlo")
                self.emit(f"shrs {self.decl(sh, 'uint64')} {self.decl(lo, f'uint{lsb}')} {rn} {lsb};")
            else:
                self.emit(f"mov {self.decl(sh, 'uint64')} {rn};")
            hi, lo, sv, sext = self.fresh(), self.fresh(), self.fresh(), self.fresh()
            self.emit(f"spl {self.decl(hi, f'uint{64 - width}')} {self.decl(lo, f'uint{width}')} {sh} {width};")
            self.emit(f"cast {self.decl(sv, f'sint{width}')} {lo};")
            self.emit(f"vpc {self.decl(sext, 'sint64')} {sv};")
            self.emit(f"cast {self.decl(dst, 'uint64')} {sext};")
            return

        if op == "UBFX":
            lsb = _parse_int(parts[0])
            rn = self._arm64_val(parts[1], 64)
            width = _parse_int(parts[2])
            dst = self._arm64_reg(parts[3])
            sh = self.fresh()
            if lsb > 0:
                lo = self.fresh("srlo")
                self.emit(f"shrs {self.decl(sh, 'uint64')} {self.decl(lo, f'uint{lsb}')} {rn} {lsb};")
            else:
                self.emit(f"mov {self.decl(sh, 'uint64')} {rn};")
            mask = (1 << width) - 1
            self.emit(f"and {self.decl(dst, 'uint64')} {sh} {mask}@uint64;")
            return

        if op == "UBFIZ":
            lsb = _parse_int(parts[0])
            rn = self._arm64_val(parts[1], 64)
            width = _parse_int(parts[2])
            dst = self._arm64_reg(parts[3])
            mask = (1 << width) - 1
            masked = self.fresh()
            self.emit(f"and {self.decl(masked, 'uint64')} {rn} {mask}@uint64;")
            self.emit(f"shl {self.decl(dst, 'uint64')} {masked} {lsb};")
            return

        if op in ("TST", "TSTW"):
            bits = 32 if op == "TSTW" else 64
            lhs = self._arm64_val(parts[0], bits)
            rhs = self._arm64_val(parts[1], bits)
            andv = self.fresh("tst")
            self.emit(f"and {self.decl(andv, f'uint{bits}')} {lhs} {rhs};")
            zero = "0@uint32" if bits == 32 else "0@uint64"
            self.emit(f"seteq {self.decl('flag_zf', 'bit')} {andv} {zero};")
            return

        if op == "CSET":
            cond_name = parts[0].upper()
            dst = self._arm64_reg(parts[1])
            cond = "flag_zf"
            if cond_name == "NE":
                cond = self.fresh("nzf")
                self.emit(f"not {self.decl(cond, 'bit')} flag_zf;")
            elif cond_name != "EQ":
                raise ValueError(f"unsupported CSET condition {cond_name} in {self.symbol}")
            self.emit(f"cmov {self.decl(dst, 'uint64')} {cond} 1@uint64 0@uint64;")
            return

        if op == "CSEL":
            cond_name = parts[0].upper()
            rn = self._arm64_val(parts[1], 64)
            rm = self._arm64_val(parts[2], 64)
            dst = self._arm64_reg(parts[3])
            cond = "flag_zf"
            if cond_name == "NE":
                cond = self.fresh("nzf")
                self.emit(f"not {self.decl(cond, 'bit')} flag_zf;")
            elif cond_name != "EQ":
                raise ValueError(f"unsupported CSEL condition {cond_name} in {self.symbol}")
            self.emit(f"cmov {self.decl(dst, 'uint64')} {cond} {rn} {rm};")
            return

        raise ValueError(f"unsupported arm64 instruction {op} {ops} in {self.symbol}")


def _short_name(symbol: str) -> str:
    s = symbol.rsplit(".", 1)[-1]
    if s == "abi0":
        s = symbol.rsplit(".", 2)[-2]
    return s


def emit_zdsl(symbol: str, arch: str, insns: list[Insn], elf_path: str | Path | None = None) -> str:
    if arch not in ("amd64", "arm64"):
        raise ValueError(f"unsupported arch {arch!r}")
    if not insns:
        raise ValueError(f"empty instruction list for {symbol}")
    short = _short_name(symbol)
    if short in simd_lifter.SIMD_SPECS:
        if elf_path is None:
            raise ValueError(f"Tier C SIMD kernel {symbol} requires --elf <path> for RODATA extraction")
        elf = simd_lifter.Elf64Image(elf_path)
        if arch == "amd64":
            return simd_lifter.lift_simd_amd64(elf, symbol, insns)
        return simd_lifter.lift_simd_arm64(elf, symbol, insns)

    spec = KERNEL_SPECS.get(short)
    if spec is None:
        raise ValueError(f"no CryptoLine specification registered for kernel {symbol!r}")

    lifter = _Lifter(arch, symbol, {name for _, name in spec.params})
    abi_regs = ("rax", "rbx", "rcx", "rdi", "rsi") if arch == "amd64" else ("x0", "x1", "x2", "x3", "x4")

    for idx, (ty, pname) in enumerate(spec.params):
        reg = abi_regs[idx]
        if ty.startswith("sint"):
            tmp = lifter.fresh("in_s")
            lifter.emit(f"vpc {lifter.decl(tmp, 'sint64')} {pname};")
            lifter.emit(f"cast {lifter.decl(reg, 'uint64')} {tmp};")
        elif ty == "uint64":
            lifter.emit(f"mov {lifter.decl(reg, 'uint64')} {pname};")
        else:
            lifter.emit(f"vpc {lifter.decl(reg, 'uint64')} {pname};")

    for insn in insns:
        if arch == "amd64":
            lifter.lift_amd64(insn)
        else:
            lifter.lift_arm64(insn)

    ret_reg = abi_regs[0]
    ret_bits = int(spec.ret_type[4:])
    if ret_bits == 64:
        if spec.ret_type.startswith("sint"):
            lifter.emit(f"cast {lifter.decl('r', 'sint64')} {ret_reg};")
        else:
            lifter.emit(f"mov {lifter.decl('r', 'uint64')} {ret_reg};")
    else:
        hi, lo = lifter.fresh("rhi"), lifter.fresh("rlo")
        lifter.emit(f"spl {lifter.decl(hi, f'uint{64 - ret_bits}')} {lifter.decl(lo, f'uint{ret_bits}')} {ret_reg} {ret_bits};")
        if spec.ret_type.startswith("sint"):
            lifter.emit(f"cast {lifter.decl('r', spec.ret_type)} {lo};")
        else:
            lifter.emit(f"mov {lifter.decl('r', spec.ret_type)} {lo};")

    for ep in spec.post_epilogue:
        lifter.emit(ep)

    params_str = ", ".join(f"{ty} {name}" for ty, name in spec.params)
    lines = [
        f"(* Auto-lifted by go_to_zdsl.py from linked Linux/{arch} ELF: {symbol} *)",
        f"proc {spec.proc_name}_{arch} ({params_str}) =",
        "{",
        f"  true && {spec.pre_rbexp}",
        "}",
        *lifter.stmts,
        "{",
        f"  {spec.post_ebexp} && {spec.post_rbexp}",
        "}",
    ]
    return "\n".join(lines) + "\n"


def main(argv: list[str]) -> int:
    elf_path: str | None = None
    pos: list[str] = []
    i = 1
    while i < len(argv):
        if argv[i] == "--elf" and i + 1 < len(argv):
            elf_path = argv[i + 1]
            i += 2
        else:
            pos.append(argv[i])
            i += 1
    if len(pos) != 3:
        print("usage: go_to_zdsl.py [--elf <elf_path>] <objdump.txt> <symbol> <arch>", file=sys.stderr)
        return 2
    dump_path, symbol, arch = pos
    text = Path(dump_path).read_text(encoding="utf-8")
    insns = parse_objdump_func(text, symbol)
    sys.stdout.write(emit_zdsl(symbol, arch, insns, elf_path=elf_path))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
