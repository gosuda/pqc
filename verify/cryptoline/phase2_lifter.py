#!/usr/bin/env python3
"""Layer 3 CryptoLine real ELF instruction-by-instruction lifter and verifier for Phase 2:
  - sntrupPolyMulAcc16Asm (linux/amd64 AVX2, linux/arm64 NEON)
  - x448FeMulAsm          (linux/amd64 MULQ/ADDQ/ADCQ, linux/arm64 MUL/UMULH/ADDS/ADC)
  - x448FeSqrAsm          (linux/amd64 symmetric 36-mul, linux/arm64 symmetric 36-mul)
plus Layer 0 exported spec/generated/phase2_scalar.cl (all 25 Phase 2 & SNTRUP scalar procs)
and negative mutation tests proving instruction tampering fails verification."""

from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
import elf_abi_check  # noqa: E402
import simd_lifter  # noqa: E402
import test_lifter as cl_exec  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]

FORBIDDEN_BRANCH_OR_DIV = frozenset({
    "DIV", "IDIV", "DIVQ", "IDIVQ", "SDIV", "UDIV",
    "CALL", "BL", "BLR", "BR",
    "JMP", "JE", "JNE", "JG", "JGE", "JL", "JLE", "JA", "JAE", "JB", "JBE",
    "B", "BEQ", "BNE", "BLT", "BGE", "BLE", "BGT", "CBZ", "CBNZ", "TBZ", "TBNZ",
})

OBJDUMP_LINE_RE = re.compile(
    r"^\s+\S+:\d+\s+0x([0-9a-f]+)\s+([0-9a-f]+)\s+([A-Z0-9.?]+)\s*(.*)$"
)


def _fmt_signed_lit(val: int, ty: str) -> str:
    return f"({val})@{ty}" if val < 0 else f"{val}@{ty}"


def _uint64_exclusive_upper(bound: list[int] | tuple[int, int]) -> int:
    lo, hi = int(bound[0]), int(bound[1])
    if lo != 0 or hi <= 0:
        raise ValueError(f"expected unsigned [0, hi] bound, got {bound!r}")
    if (hi & (hi + 1)) == 0:
        return hi + 1
    if (hi & (hi - 1)) == 0:
        return hi
    return hi + 1


def _param_by_name(proc_json: dict[str, Any], name: str) -> dict[str, Any]:
    for p in proc_json.get("params", ()):
        if p.get("name") == name:
            return p
    raise ValueError(f"param {name!r} not found in contract for {proc_json.get('proc_name')!r}")


def extract_symbol_insns(dump_text: str, sym: str) -> list[tuple[int, str, str, str]]:
    insns: list[tuple[int, str, str, str]] = []
    in_sym = False
    for line in dump_text.splitlines():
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
        raw_hex, op, operands = m.group(2).lower(), m.group(3), m.group(4).strip()
        if op == "?":
            raise RuntimeError(f"unrecognized instruction '?' in {sym}: {line}")
        if op in FORBIDDEN_BRANCH_OR_DIV:
            raise RuntimeError(f"forbidden branch/call/div {op} in straight-line leaf {sym}: {line}")
        # Go's x86asm disassembler consumes trailing RET (0xc3) into VZEROUPPER (c5f877).
        if op == "VZEROUPPER" and raw_hex == "c5f877c3":
            insns.append((pc, "c5f877", "VZEROUPPER", ""))
            insns.append((pc + 3, "c3", "RET", ""))
            break
        insns.append((pc, raw_hex, op, operands))
        if op == "RET":
            break
    if not insns:
        raise RuntimeError(f"symbol {sym} not found in objdump output")
    if insns[-1][2] != "RET":
        raise RuntimeError(f"symbol {sym} does not end with RET (got {insns[-1][2]})")
    return insns


def _split_ops(operands: str) -> list[str]:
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


def _parse_mem_ref(tok: str) -> tuple[int, str] | None:
    m = re.match(r"^(-?(?:0x[0-9a-fA-F]+|\d+))?\(([A-Z0-9]+)\)$", tok.strip())
    if not m:
        return None
    off = int(m.group(1), 0) if m.group(1) else 0
    return off, m.group(2)


def _vreg_idx(tok: str) -> int:
    name = tok.strip("[]").split(".")[0].upper()
    if name[0] in ("X", "Y", "V") and name[1:].isdigit():
        return int(name[1:])
    raise RuntimeError(f"expected vector register, got {tok!r}")


def lift_sntrup_poly_mul_acc16(
    insns: list[tuple[int, str, str, str]],
    arch: str,
    elf: simd_lifter.Elf64Image | None = None,
    contracts_path: str | Path | None = None,
) -> str:
    """Instruction-by-instruction ELF lifter for sntrupPolyMulAcc16Asm (amd64 AVX2 / arm64 NEON)."""
    sym = "gosuda.org/pqc/conservative/internal/kernels.sntrupPolyMulAcc16Asm"
    proc_json = simd_lifter.load_proc_contract("sntrupPolyMulAcc16Asm", contracts_path=contracts_path)
    if elf is not None:
        elf_abi_check.verify_raw_elf_bytes(elf.read_bytes, insns, arch, sym)
    elf_abi_check.verify_abi_bounds(insns, arch, proc_json, sym)

    dst_p = _param_by_name(proc_json, "dst")
    a_p = _param_by_name(proc_json, "a")
    b_p = _param_by_name(proc_json, "b")
    dst_slot = int(dst_p["slot_offset"])
    a_slot = int(a_p["slot_offset"])
    b_slot = int(b_p["slot_offset"])
    n_lanes = int(dst_p["abi_bytes"]) // 4
    d_lo, d_hi = int(dst_p["in_bound"][0]), int(dst_p["in_bound"][1])
    out_lo, out_hi = int(dst_p["out_bound"][0]), int(dst_p["out_bound"][1])
    a_lo, a_hi = int(a_p["in_bound"][0]), int(a_p["in_bound"][1])
    b_lo, b_hi = int(b_p["in_bound"][0]), int(b_p["in_bound"][1])
    proc_name = str(proc_json["proc_name"])

    stmts: list[str] = [f"(* Instruction-by-instruction lift from linux/{arch} ELF sntrupPolyMulAcc16Asm ({len(insns)} insns) *)"]
    uid = 0

    def fresh(prefix: str) -> str:
        nonlocal uid
        uid += 1
        return f"{prefix}_{uid}"

    mem_dst = [f"d{i}" for i in range(n_lanes)]
    mem_a = [f"a{i}" for i in range(n_lanes)]
    ptrs: dict[str, tuple[str, int]] = {}
    sregs: dict[str, str] = {}
    vregs: dict[int, list[str]] = {}
    dirty_vregs: set[int] = set()
    saw_vzeroupper = False

    if arch == "amd64":
        ptrs["DI"] = ("dst", 0)
        ptrs["SI"] = ("a", 0)
        for _pc, _raw_hex, op, ops_s in insns:
            ops = _split_ops(ops_s)
            if op == "MOVQ":
                m = _parse_mem_ref(ops[0])
                if not m or m[1] != "SP":
                    raise RuntimeError(f"unexpected amd64 MOVQ in sntrup leaf: {ops_s}")
                if m[0] == dst_slot:
                    ptrs[ops[1]] = ("dst", 0)
                elif m[0] == a_slot:
                    ptrs[ops[1]] = ("a", 0)
                else:
                    raise RuntimeError(f"unexpected amd64 SP arg offset {m[0]} in sntrup leaf")
            elif op in ("MOVWLSX", "MOVSX"):
                m = _parse_mem_ref(ops[0])
                if not m or m[1] != "SP" or m[0] != b_slot:
                    raise RuntimeError(f"unexpected amd64 b arg load: {ops_s}")
                v = fresh("b32")
                stmts.append(f"vpc {v}@sint32 b;")
                sregs[ops[1]] = v
            elif op == "VMOVD":
                dst = _vreg_idx(ops[1])
                vregs[dst] = [sregs[ops[0]]]
                dirty_vregs.add(dst)
                saw_vzeroupper = False
            elif op == "VPBROADCASTD":
                src, dst = _vreg_idx(ops[0]), _vreg_idx(ops[1])
                vregs[dst] = [vregs[src][0]] * 8
                dirty_vregs.add(dst)
                saw_vzeroupper = False
            elif op == "VMOVDQU":
                m_src = _parse_mem_ref(ops[0])
                m_dst = _parse_mem_ref(ops[1])
                if m_src is not None:
                    base_kind, base_off = ptrs[m_src[1]]
                    byte_off = base_off + m_src[0]
                    dst = _vreg_idx(ops[1])
                    if base_kind == "a":
                        idx0 = byte_off // 2
                        vregs[dst] = mem_a[idx0 : idx0 + n_lanes]
                    elif base_kind == "dst":
                        idx0 = byte_off // 4
                        vregs[dst] = mem_dst[idx0 : idx0 + 8]
                    else:
                        raise RuntimeError(f"unsupported VMOVDQU load base {base_kind}")
                    dirty_vregs.add(dst)
                    saw_vzeroupper = False
                elif m_dst is not None:
                    base_kind, base_off = ptrs[m_dst[1]]
                    if base_kind != "dst":
                        raise RuntimeError(f"VMOVDQU store to non-dst {base_kind}")
                    src = _vreg_idx(ops[0])
                    idx0 = (base_off + m_dst[0]) // 4
                    lanes = vregs[src]
                    if len(lanes) != 8 or idx0 < 0 or idx0 + 8 > n_lanes:
                        raise RuntimeError(f"bad VMOVDQU store lanes={len(lanes)} idx0={idx0}")
                    mem_dst[idx0 : idx0 + 8] = lanes
                else:
                    raise RuntimeError(f"unexpected VMOVDQU operands: {ops_s}")
            elif op == "VPMOVSXWD":
                src, dst = _vreg_idx(ops[0]), _vreg_idx(ops[1])
                out: list[str] = []
                for lane in vregs[src][:8]:
                    v = fresh("sx")
                    stmts.append(f"vpc {v}@sint32 {lane};")
                    out.append(v)
                vregs[dst] = out
                dirty_vregs.add(dst)
                saw_vzeroupper = False
            elif op == "VEXTRACTI128":
                imm = int(ops[0].lstrip("$"), 0)
                if imm != 1:
                    raise RuntimeError(f"unexpected VEXTRACTI128 imm {imm}")
                src, dst = _vreg_idx(ops[1]), _vreg_idx(ops[2])
                vregs[dst] = list(vregs[src][8:16])
                dirty_vregs.add(dst)
                saw_vzeroupper = False
            elif op == "VPMULLD":
                s0, s1, dst = _vreg_idx(ops[0]), _vreg_idx(ops[1]), _vreg_idx(ops[2])
                out = []
                for x, y in zip(vregs[s0], vregs[s1]):
                    v = fresh("p")
                    stmts.append(f"mul {v}@sint32 {x} {y};")
                    out.append(v)
                vregs[dst] = out
                dirty_vregs.add(dst)
                saw_vzeroupper = False
            elif op == "VPADDD":
                m_src = _parse_mem_ref(ops[0])
                if m_src is not None:
                    base_kind, base_off = ptrs[m_src[1]]
                    if base_kind != "dst":
                        raise RuntimeError(f"VPADDD mem load from non-dst {base_kind}")
                    idx0 = (base_off + m_src[0]) // 4
                    lhs = mem_dst[idx0 : idx0 + 8]
                else:
                    lhs = vregs[_vreg_idx(ops[0])]
                rhs = vregs[_vreg_idx(ops[1])]
                dst = _vreg_idx(ops[2])
                out = []
                for x, y in zip(lhs, rhs):
                    v = fresh("sum")
                    stmts.append(f"add {v}@sint32 {x} {y};")
                    out.append(v)
                vregs[dst] = out
                dirty_vregs.add(dst)
                saw_vzeroupper = False
            elif op == "VPXOR":
                s0, s1, dst = _vreg_idx(ops[0]), _vreg_idx(ops[1]), _vreg_idx(ops[2])
                if s0 == s1 == dst:
                    vregs[dst] = ["0@sint32"] * 8
                    dirty_vregs.discard(dst)
                else:
                    raise RuntimeError(f"non-zeroing VPXOR in sntrup leaf: {ops_s}")
                saw_vzeroupper = False
            elif op == "XORQ" and len(ops) == 2 and ops[0] == ops[1]:
                sregs[ops[0]] = "0@sint32"
            elif op == "XORL" and len(ops) == 2 and ops[0] == ops[1]:
                sregs[ops[0]] = "0@sint32"
            elif op == "VZEROUPPER":
                saw_vzeroupper = True
            elif op in ("RET", "NOP"):
                continue
            else:
                raise RuntimeError(f"unsupported amd64 op in sntrup leaf: {op} {ops_s}")
        if dirty_vregs:
            raise RuntimeError(f"amd64 sntrupPolyMulAcc16Asm dirty vector regs at RET: {sorted(dirty_vregs)}")
        if not saw_vzeroupper:
            raise RuntimeError("amd64 sntrupPolyMulAcc16Asm missing VZEROUPPER before RET")
    else:
        ptrs["R0"] = ("dst", 0)
        ptrs["R1"] = ("a", 0)
        sregs["R2"] = "b"
        for _pc, _raw_hex, op, ops_s in insns:
            ops = _split_ops(ops_s)
            if op == "MOVD":
                if ops[0] == "ZR":
                    sregs[ops[1]] = "0@sint32"
                    continue
                m = _parse_mem_ref(ops[0])
                if not m or m[1] != "RSP":
                    raise RuntimeError(f"unexpected arm64 MOVD in sntrup leaf: {ops_s}")
                if m[0] == dst_slot:
                    ptrs[ops[1]] = ("dst", 0)
                elif m[0] == a_slot:
                    ptrs[ops[1]] = ("a", 0)
                else:
                    raise RuntimeError(f"unexpected arm64 RSP arg offset {m[0]}")
            elif op == "MOVH":
                m = _parse_mem_ref(ops[0])
                if not m or m[1] != "RSP" or m[0] != b_slot:
                    raise RuntimeError(f"unexpected arm64 MOVH b load: {ops_s}")
                sregs[ops[1]] = "b"
            elif op == "ADD" and len(ops) == 3:
                imm = int(ops[0].lstrip("$"), 0)
                base_kind, base_off = ptrs[ops[1]]
                ptrs[ops[2]] = (base_kind, base_off + imm)
            elif op == "VDUP":
                dst = _vreg_idx(ops[1])
                vregs[dst] = [sregs[ops[0]]] * 8
                dirty_vregs.add(dst)
            elif op == "VLD1":
                m = _parse_mem_ref(ops[0])
                if m is None:
                    raise RuntimeError(f"bad VLD1 operand: {ops_s}")
                base_kind, base_off = ptrs[m[1]]
                byte_off = base_off + m[0]
                spec = ops[1].strip("[]")
                dst = _vreg_idx(spec)
                arr = spec.split(".")[1]
                if arr == "H8" and base_kind == "a":
                    idx0 = byte_off // 2
                    vregs[dst] = mem_a[idx0 : idx0 + 8]
                elif arr == "S4" and base_kind == "dst":
                    idx0 = byte_off // 4
                    vregs[dst] = mem_dst[idx0 : idx0 + 4]
                else:
                    raise RuntimeError(f"unsupported VLD1 layout {arr} from {base_kind}")
                dirty_vregs.add(dst)
            elif op in ("VSMULL", "VSMULL2"):
                s0, s1, dst = _vreg_idx(ops[0]), _vreg_idx(ops[1]), _vreg_idx(ops[2])
                sl = slice(0, 4) if op == "VSMULL" else slice(4, 8)
                out = []
                for x, y in zip(vregs[s0][sl], vregs[s1][sl]):
                    v = fresh("p")
                    stmts.append(f"mulj {v}@sint32 {x} {y};")
                    out.append(v)
                vregs[dst] = out
                dirty_vregs.add(dst)
            elif op == "VADD":
                s0, s1, dst = _vreg_idx(ops[0]), _vreg_idx(ops[1]), _vreg_idx(ops[2])
                out = []
                for x, y in zip(vregs[s0], vregs[s1]):
                    v = fresh("sum")
                    stmts.append(f"add {v}@sint32 {x} {y};")
                    out.append(v)
                vregs[dst] = out
                dirty_vregs.add(dst)
            elif op == "VST1":
                src = _vreg_idx(ops[0])
                m = _parse_mem_ref(ops[1])
                if m is None:
                    raise RuntimeError(f"bad VST1 operand: {ops_s}")
                base_kind, base_off = ptrs[m[1]]
                if base_kind != "dst":
                    raise RuntimeError(f"VST1 to non-dst {base_kind}")
                idx0 = (base_off + m[0]) // 4
                lanes = vregs[src]
                if len(lanes) != 4 or idx0 < 0 or idx0 + 4 > n_lanes:
                    raise RuntimeError(f"bad VST1 store lanes={len(lanes)} idx0={idx0}")
                mem_dst[idx0 : idx0 + 4] = lanes
            elif op == "VEOR":
                s0, s1, dst = _vreg_idx(ops[0]), _vreg_idx(ops[1]), _vreg_idx(ops[2])
                if s0 == s1 == dst:
                    vregs[dst] = ["0@sint32"] * 4
                    dirty_vregs.discard(dst)
                else:
                    raise RuntimeError(f"non-zeroing VEOR in sntrup leaf: {ops_s}")
            elif op in ("RET", "NOP"):
                continue
            else:
                raise RuntimeError(f"unsupported arm64 op in sntrup leaf: {op} {ops_s}")
        if dirty_vregs:
            raise RuntimeError(f"arm64 sntrupPolyMulAcc16Asm dirty vector regs at RET: {sorted(dirty_vregs)}")

    for i in range(n_lanes):
        stmts.append(f"mov out_{i}@sint32 {mem_dst[i]};")

    params = ", ".join(
        [f"sint32 d{i}" for i in range(n_lanes)]
        + [f"sint16 a{i}" for i in range(n_lanes)]
        + ["sint16 b"]
    )
    d_lo_s, d_hi_s = _fmt_signed_lit(d_lo, "sint32"), _fmt_signed_lit(d_hi, "sint32")
    a_lo_s, a_hi_s = _fmt_signed_lit(a_lo, "sint16"), _fmt_signed_lit(a_hi, "sint16")
    b_lo_s, b_hi_s = _fmt_signed_lit(b_lo, "sint16"), _fmt_signed_lit(b_hi, "sint16")
    out_lo_s, out_hi_s = _fmt_signed_lit(out_lo, "sint32"), _fmt_signed_lit(out_hi, "sint32")
    pre_bounds = ", ".join(
        [f"{d_lo_s} <=s d{i}, d{i} <=s {d_hi_s}" for i in range(n_lanes)]
        + [f"{a_lo_s} <=s a{i}, a{i} <=s {a_hi_s}" for i in range(n_lanes)]
        + [f"{b_lo_s} <=s b, b <=s {b_hi_s}"]
    )
    post_eq = ", ".join(f"out_{i} = d{i} + a{i} * b" for i in range(n_lanes))
    post_rng = ", ".join(
        f"{out_lo_s} <=s out_{i}, out_{i} <=s {out_hi_s}" for i in range(n_lanes)
    )
    return (
        f"proc {proc_name}_{arch} ({params}) =\n"
        f"{{\n  true && and [{pre_bounds}]\n}}\n"
        + "\n".join("  " + ln for ln in stmts)
        + f"\n{{\n  and [{post_eq}] && and [{post_rng}]\n}}\n"
    )


def _amd64_addq_feeds_adcq(insns: list[tuple[int, str, str, str]], start_idx: int) -> bool:
    """Return True if an ADCQ consumes CF before another flag-clobbering instruction."""
    flag_setters = {"ADDQ", "SUBQ", "XORQ", "ANDQ", "ORQ", "MULQ", "SHRQ", "SHLQ", "RET"}
    for _pc, _raw_hex, op, _ in insns[start_idx + 1 :]:
        if op == "ADCQ":
            return True
        if op in flag_setters:
            return False
    return False


class _X448LifterState:
    def __init__(
        self,
        arch: str,
        is_sqr: bool,
        insn_count: int,
        n_limbs: int,
        limb_bits: int,
        slot_map: dict[int, str],
    ) -> None:
        self.arch = arch
        self.is_sqr = is_sqr
        self.n_limbs = n_limbs
        self.limb_bits = limb_bits
        self.limb_mask = (1 << limb_bits) - 1
        self.slot_map = slot_map
        leaf = "x448FeSqrAsm" if is_sqr else "x448FeMulAsm"
        self.stmts: list[str] = [
            f"(* Instruction-by-instruction lift from linux/{arch} ELF {leaf} ({insn_count} insns) *)"
        ]
        self.uid = 0
        self.mem: dict[tuple[str, int], str] = {}
        for i in range(n_limbs):
            self.mem[("a", i * 8)] = f"a{i}"
            if not is_sqr:
                self.mem[("b", i * 8)] = f"b{i}"
        self.dirty_stack: set[int] = set()
        self.spl56_cache: dict[str, tuple[str, str]] = {}  # var -> (hi_u64, lo_u64)
        self.hi8_vars: set[str] = set()
        self.shl8_vars: set[str] = set()
        self.mul_cache: dict[tuple[str, str], tuple[str, str]] = {}  # (a, b) -> (hi, lo)
        self.mull_count = 0
        self.want_mulls = (n_limbs * (n_limbs + 1)) // 2 if is_sqr else n_limbs * n_limbs
        self.hi_base = 8 if arch == "amd64" else 16
        self.rcut1_emitted = False
        self.rcut2_emitted = False

    def emit_rcut_slots(self, count: int, upper_shift: int, label: str) -> None:
        preds = []
        limit = 1 << upper_shift
        for k in range(count):
            off = self.hi_base + 16 * k
            v = self.read_mem("sp", off)
            preds.append(f"{v} <u {limit}@uint64")
        self.emit(f"(* {label} range cut *)")
        self.emit(f"rcut and [{', '.join(preds)}];")

    def fresh(self, prefix: str) -> str:
        self.uid += 1
        return f"{prefix}_{self.uid}"

    def emit(self, stmt: str) -> None:
        self.stmts.append(stmt)

    def split56(self, var: str) -> tuple[str, str]:
        if var in self.spl56_cache:
            return self.spl56_cache[var]
        hi8 = self.fresh("h8")
        lo56 = self.fresh("l56")
        hi64 = self.fresh("h64")
        lo64 = self.fresh("l64")
        self.emit(f"spl {hi8}@uint8 {lo56}@uint56 {var} 56;")
        self.emit(f"vpc {hi64}@uint64 {hi8};")
        self.emit(f"vpc {lo64}@uint64 {lo56};")
        self.spl56_cache[var] = (hi64, lo64)
        self.hi8_vars.add(hi64)
        return hi64, lo64

    def emit_or_disjoint_carry(self, a: str, b: str) -> str:
        out = self.fresh("c")
        self.emit(f"or {out}@uint64 {a} {b};")
        if (a in self.hi8_vars and b in self.shl8_vars) or (b in self.hi8_vars and a in self.shl8_vars):
            self.emit(f"assert true && {out} = {a} + {b};")
            self.emit(f"assume {out} = {a} + {b} && true;")
        return out

    def write_mem(self, base: str, off: int, val: str) -> None:
        self.mem[(base, off)] = val
        if base == "sp":
            if val == "0@uint64":
                self.dirty_stack.discard(off)
            else:
                self.dirty_stack.add(off)
            if (
                not self.rcut1_emitted
                and self.mull_count == self.want_mulls
                and off == self.hi_base + 16 * 14
            ):
                self.rcut1_emitted = True
                self.emit_rcut_slots(15, 52, "schoolbook partial products")

    def read_mem(self, base: str, off: int) -> str:
        key = (base, off)
        if key not in self.mem:
            raise RuntimeError(f"read from uninitialized {base}[{off}] in {self.arch} x448 leaf")
        return self.mem[key]

    def emit_mull_pair(self, lhs: str, rhs: str) -> tuple[str, str]:
        key = (lhs, rhs) if lhs <= rhs else (rhs, lhs)
        if key in self.mul_cache:
            return self.mul_cache[key]
        hi = self.fresh("mh")
        lo = self.fresh("ml")
        self.emit(f"mull {hi}@uint64 {lo}@uint64 {lhs} {rhs};")
        self.mull_count += 1
        self.mul_cache[key] = (hi, lo)
        return hi, lo


def _lift_x448_amd64(st: _X448LifterState, insns: list[tuple[int, str, str, str]]) -> None:
    ptrs: dict[str, str] = {"SP": "sp", "BP": "bp"}
    regs: dict[str, str] = {}
    cf: str | None = None
    sp_delta = 0

    def read_op(tok: str) -> tuple[str, str]:
        if tok.startswith("$"):
            iv = int(tok[1:], 0)
            return ("val", f"{iv}@uint64")
        m = _parse_mem_ref(tok)
        if m is not None:
            off, base = m
            if base == "SP" and off >= sp_delta:
                slot = off - sp_delta
                if slot in st.slot_map:
                    return ("ptr", st.slot_map[slot])
                raise RuntimeError(f"unexpected amd64 arg slot {off:#x} (delta={sp_delta})")
            return ("val", st.read_mem(ptrs[base], off))
        if tok in ptrs:
            return ("ptr", ptrs[tok])
        return ("val", regs[tok])

    mask_lit = f"{st.limb_mask}@uint64"
    for idx, (_pc, _raw_hex, op, ops_s) in enumerate(insns):
        ops = _split_ops(ops_s)
        if op in ("RET", "NOP"):
            continue
        if op == "PUSHQ" and ops == ["BP"]:
            sp_delta += 8
            continue
        if op == "POPQ" and ops == ["BP"]:
            sp_delta -= 8
            continue
        if op == "SUBQ" and len(ops) == 2 and ops[1] == "SP" and ops[0].startswith("$"):
            sp_delta += int(ops[0][1:], 0)
            continue
        if op == "ADDQ" and len(ops) == 2 and ops[1] == "SP" and ops[0].startswith("$"):
            sp_delta -= int(ops[0][1:], 0)
            continue
        if op == "MOVQ":
            src, dst = ops[0], ops[1]
            if src == "SP" and dst == "BP":
                continue
            kind, val = read_op(src)
            m_dst = _parse_mem_ref(dst)
            if m_dst is not None:
                if kind != "val":
                    raise RuntimeError(f"storing pointer {val} to mem in amd64 x448 leaf")
                st.write_mem(ptrs[m_dst[1]], m_dst[0], val)
            elif kind == "ptr":
                ptrs[dst] = val
                regs.pop(dst, None)
            else:
                regs[dst] = val
                ptrs.pop(dst, None)
                if not st.rcut2_emitted and st.rcut1_emitted and val == mask_lit:
                    st.rcut2_emitted = True
                    st.emit_rcut_slots(st.n_limbs, 54, "folded 8-limb accumulators")
        elif op == "XORQ":
            if ops[0] == ops[1]:
                regs[ops[1]] = "0@uint64"
                ptrs.pop(ops[1], None)
                cf = None
            else:
                _, v0 = read_op(ops[0])
                _, v1 = read_op(ops[1])
                res = st.fresh("x")
                st.emit(f"xor {res}@uint64 {v1} {v0};")
                regs[ops[1]] = res
                cf = None
        elif op == "MULQ":
            _, rhs = read_op(ops[0])
            hi = st.fresh("mh")
            lo = st.fresh("ml")
            st.emit(f"mull {hi}@uint64 {lo}@uint64 {regs['AX']} {rhs};")
            st.mull_count += 1
            regs["AX"] = lo
            regs["DX"] = hi
            cf = None
        elif op == "ADDQ":
            _, sv = read_op(ops[0])
            m_dst = _parse_mem_ref(ops[1])
            dv = st.read_mem(ptrs[m_dst[1]], m_dst[0]) if m_dst is not None else regs[ops[1]]
            res = st.fresh("s")
            if _amd64_addq_feeds_adcq(insns, idx):
                cf = st.fresh("cf")
                st.emit(f"adds {cf}@bit {res}@uint64 {dv} {sv};")
            else:
                st.emit(f"add {res}@uint64 {dv} {sv};")
                cf = None
            if m_dst is not None:
                st.write_mem(ptrs[m_dst[1]], m_dst[0], res)
            else:
                regs[ops[1]] = res
        elif op == "ADCQ":
            if cf is None:
                raise RuntimeError(f"ADCQ without live carry flag at insn {idx}: {ops_s}")
            _, sv = read_op(ops[0])
            m_dst = _parse_mem_ref(ops[1])
            dv = st.read_mem(ptrs[m_dst[1]], m_dst[0]) if m_dst is not None else regs[ops[1]]
            res = st.fresh("sh")
            st.emit(f"adc {res}@uint64 {dv} {sv} {cf};")
            cf = None
            if m_dst is not None:
                st.write_mem(ptrs[m_dst[1]], m_dst[0], res)
            else:
                regs[ops[1]] = res
        elif op == "ANDQ":
            _, mask_v = read_op(ops[0])
            dv = regs[ops[1]]
            if mask_v == mask_lit:
                _, lo56 = st.split56(dv)
                regs[ops[1]] = lo56
            else:
                res = st.fresh("a")
                st.emit(f"and {res}@uint64 {dv} {mask_v};")
                regs[ops[1]] = res
            cf = None
        elif op == "SHRQ":
            sh = int(ops[0].lstrip("$"), 0)
            dv = regs[ops[1]]
            if sh == st.limb_bits:
                hi8, _ = st.split56(dv)
                regs[ops[1]] = hi8
            else:
                res = st.fresh("sr")
                lo = st.fresh("srlo")
                st.emit(f"shrs {res}@uint64 {lo}@uint{sh} {dv} {sh};")
                regs[ops[1]] = res
            cf = None
        elif op == "SHLQ":
            sh = int(ops[0].lstrip("$"), 0)
            dv = regs[ops[1]]
            res = st.fresh("sl")
            st.emit(f"shl {res}@uint64 {dv} {sh};")
            if sh == 64 - st.limb_bits:
                st.shl8_vars.add(res)
            regs[ops[1]] = res
            cf = None
        elif op == "ORQ":
            _, sv = read_op(ops[0])
            dv = regs[ops[1]]
            regs[ops[1]] = st.emit_or_disjoint_carry(dv, sv)
            cf = None
        else:
            raise RuntimeError(f"unsupported amd64 op in x448 leaf: {op} {ops_s}")


def _lift_x448_arm64(st: _X448LifterState, insns: list[tuple[int, str, str, str]]) -> None:
    ptrs: dict[str, str] = {"RSP": "sp"}
    regs: dict[str, str] = {"ZR": "0@uint64"}
    cf: str | None = None
    sp_delta = 0
    pending_r20 = 0
    mask_lit = f"{st.limb_mask}@uint64"

    def read_reg_or_imm(tok: str) -> str:
        if tok.startswith("$"):
            return f"{int(tok[1:], 0)}@uint64"
        return regs[tok]

    for idx, (_pc, _raw_hex, op, ops_s) in enumerate(insns):
        ops = _split_ops(ops_s)
        if op in ("RET", "NOP"):
            continue
        if op in ("STP", "LDP"):
            if "R29" not in ops_s or "R30" not in ops_s or ("RSP" not in ops_s and "R20" not in ops_s):
                raise RuntimeError(f"unexpected non-frame {op} in x448 arm64 leaf at insn {idx}: {ops_s}")
            continue
        if op == "SUB" and len(ops) == 3 and ops[1] == "RSP" and ops[2] == "R20" and ops[0].startswith("$"):
            pending_r20 = int(ops[0][1:], 0)
            continue
        if op == "SUB" and len(ops) == 3 and ops[1] == "RSP" and ops[2] == "RSP" and ops[0].startswith("$"):
            sp_delta += int(ops[0][1:], 0)
            continue
        if op == "SUB" and ops[-1] == "R29":
            continue
        if op == "ADD" and len(ops) == 3 and ops[1] == "RSP" and ops[2] == "RSP" and ops[0].startswith("$"):
            sp_delta -= int(ops[0][1:], 0)
            continue
        if op == "ADD" and ops[-1] == "R29":
            continue
        if op == "MOVD":
            src, dst = ops[0], ops[1]
            if src == "R20" and dst == "RSP":
                sp_delta += pending_r20
                pending_r20 = 0
                continue
            if dst == "RSP" or src == "RSP":
                continue
            m_src = _parse_mem_ref(src)
            m_dst = _parse_mem_ref(dst)
            if m_src is not None:
                off, base = m_src
                if base == "RSP" and off >= sp_delta:
                    slot = off - sp_delta
                    if slot in st.slot_map:
                        ptrs[dst] = st.slot_map[slot]
                        regs.pop(dst, None)
                        continue
                    raise RuntimeError(f"unexpected arm64 arg slot {off} (delta={sp_delta})")
                val = st.read_mem(ptrs[base], off)
                regs[dst] = val
                ptrs.pop(dst, None)
            elif m_dst is not None:
                st.write_mem(ptrs[m_dst[1]], m_dst[0], read_reg_or_imm(src))
            else:
                regs[dst] = read_reg_or_imm(src)
                ptrs.pop(dst, None)
                if not st.rcut2_emitted and st.rcut1_emitted and regs[dst] == mask_lit:
                    st.rcut2_emitted = True
                    st.emit_rcut_slots(st.n_limbs, 54, "folded 8-limb accumulators")
        elif op == "MUL":
            _, lo = st.emit_mull_pair(regs[ops[0]], regs[ops[1]])
            regs[ops[2]] = lo
        elif op == "UMULH":
            hi, _ = st.emit_mull_pair(regs[ops[0]], regs[ops[1]])
            regs[ops[2]] = hi
        elif op == "ADDS":
            cf = st.fresh("cf")
            res = st.fresh("s")
            st.emit(f"adds {cf}@bit {res}@uint64 {regs[ops[1]]} {regs[ops[0]]};")
            regs[ops[2]] = res
        elif op == "ADC":
            if cf is None:
                raise RuntimeError(f"arm64 ADC without live carry flag at insn {idx}: {ops_s}")
            res = st.fresh("sh")
            st.emit(f"adc {res}@uint64 {regs[ops[1]]} {regs[ops[0]]} {cf};")
            regs[ops[2]] = res
        elif op == "ADD":
            sv = read_reg_or_imm(ops[0])
            res = st.fresh("a")
            st.emit(f"add {res}@uint64 {regs[ops[1]]} {sv};")
            regs[ops[2]] = res
        elif op == "AND":
            sv = read_reg_or_imm(ops[0])
            rn = regs[ops[1]]
            if sv == mask_lit:
                _, lo56 = st.split56(rn)
                regs[ops[2]] = lo56
            else:
                res = st.fresh("an")
                st.emit(f"and {res}@uint64 {rn} {sv};")
                regs[ops[2]] = res
        elif op == "LSR":
            sh = int(ops[0].lstrip("$"), 0)
            rn = regs[ops[1]]
            if sh == st.limb_bits:
                hi8, _ = st.split56(rn)
                regs[ops[2]] = hi8
            else:
                res = st.fresh("sr")
                lo = st.fresh("srlo")
                st.emit(f"shrs {res}@uint64 {lo}@uint{sh} {rn} {sh};")
                regs[ops[2]] = res
        elif op == "LSL":
            sh = int(ops[0].lstrip("$"), 0)
            rn = regs[ops[1]]
            res = st.fresh("sl")
            st.emit(f"shl {res}@uint64 {rn} {sh};")
            if sh == 64 - st.limb_bits:
                st.shl8_vars.add(res)
            regs[ops[2]] = res
        elif op == "ORR":
            sv = read_reg_or_imm(ops[0])
            regs[ops[2]] = st.emit_or_disjoint_carry(regs[ops[1]], sv)
        else:
            raise RuntimeError(f"unsupported arm64 op in x448 leaf: {op} {ops_s}")


def lift_x448_field_leaf(
    insns: list[tuple[int, str, str, str]],
    arch: str,
    is_sqr: bool,
    elf: simd_lifter.Elf64Image | None = None,
    contracts_path: str | Path | None = None,
) -> str:
    """Instruction-by-instruction ELF lifter for x448FeMulAsm (64-mul) and x448FeSqrAsm (36-mul)."""
    sym_short = "x448FeSqrAsm" if is_sqr else "x448FeMulAsm"
    sym = f"gosuda.org/pqc/internal/kernels.{sym_short}"
    proc_json = simd_lifter.load_proc_contract(sym_short, contracts_path=contracts_path)
    if elf is not None:
        elf_abi_check.verify_raw_elf_bytes(elf.read_bytes, insns, arch, sym)
    elf_abi_check.verify_abi_bounds(insns, arch, proc_json, sym)

    modulus = int(proc_json["modulus"])
    proc_name = str(proc_json["proc_name"])
    dst_p = _param_by_name(proc_json, "dst")
    a_p = _param_by_name(proc_json, "a")
    n_limbs = int(a_p["abi_bytes"]) // 8
    in_limit = _uint64_exclusive_upper(a_p["in_bound"])
    out_limit = _uint64_exclusive_upper(dst_p["out_bound"])
    limb_bits = (in_limit - 1).bit_length()
    slot_map = {int(p["slot_offset"]): str(p["name"]) for p in proc_json["params"]}

    st = _X448LifterState(arch, is_sqr, len(insns), n_limbs, limb_bits, slot_map)
    if arch == "amd64":
        _lift_x448_amd64(st, insns)
    else:
        _lift_x448_arm64(st, insns)

    if st.dirty_stack:
        raise RuntimeError(f"{arch} x448 leaf has unzeroed stack slots at RET: {sorted(st.dirty_stack)}")
    if st.mull_count != st.want_mulls:
        raise RuntimeError(
            f"{arch} x448 {'sqr' if is_sqr else 'mul'} lifted {st.mull_count} mull ops, want {st.want_mulls}"
        )
    for i in range(n_limbs):
        st.emit(f"mov out{i}@uint64 {st.read_mem('dst', i * 8)};")

    name = f"{proc_name}_{arch}"
    if is_sqr:
        params = ", ".join(f"uint64 a{i}" for i in range(n_limbs))
        pre_rng = ", ".join(f"a{i} <u {in_limit}@uint64" for i in range(n_limbs))
    else:
        b_p = _param_by_name(proc_json, "b")
        b_limit = _uint64_exclusive_upper(b_p["in_bound"])
        params = ", ".join(
            [f"uint64 a{i}" for i in range(n_limbs)] + [f"uint64 b{i}" for i in range(n_limbs)]
        )
        pre_rng = ", ".join(
            [f"a{i} <u {in_limit}@uint64" for i in range(n_limbs)]
            + [f"b{i} <u {b_limit}@uint64" for i in range(n_limbs)]
        )

    def poly_expr(prefix: str) -> str:
        return " + ".join(
            f"{prefix}{i} * {1 << (limb_bits * i)}" if i > 0 else f"{prefix}0"
            for i in range(n_limbs)
        )

    lhs = poly_expr("out")
    a_poly = poly_expr("a")
    b_poly = a_poly if is_sqr else poly_expr("b")
    post_rng = ", ".join(f"out{i} <u {out_limit}@uint64" for i in range(n_limbs))
    return (
        f"proc {name} ({params}) =\n"
        f"{{\n  true && and [{pre_rng}]\n}}\n"
        + "\n".join("  " + ln for ln in st.stmts)
        + f"\n{{\n  eqmod ({lhs}) (({a_poly}) * ({b_poly})) ({modulus}) && and [{post_rng}]\n}}\n"
    )


def _verify_phase2_scalar_cl(cl_spec: Path) -> int:
    procs = cl_exec._split_cl_procs(cl_spec.read_text(encoding="utf-8"))
    required = (
        "f3_freeze",
        "fq_freeze_4591",
        "fq_freeze_7177",
        "fq_freeze_7879",
        "divstep_inner",
        "hqc_gf_mul",
        "hqc_barrett_17669",
        "hqc_barrett_35851",
        "hqc_barrett_57637",
        "hqc_rm_hadamard_step",
        "hqc_ct_dup_check_step",
        "frodo_mac_4x8_lane",
        "x448_carry_step",
        "sntrup_fq_reduce64_4591",
        "sntrup_fq_reduce64_7177",
        "sntrup_fq_reduce64_7879",
        "sntrup_ntt_mont_mul",
        "sntrup_ntt_mont_mul_4p_p",
        "sntrup_ntt_reduce2p",
        "sntrup_ntt_sub2p",
        "sntrup_ntt_canon",
        "sntrup_ntt_from_i16",
        "sntrup_ntt_to_i64",
        "sntrup_r3_lincomb_pos",
        "sntrup_r3_lincomb_neg",
    )
    for req in required:
        if req not in procs:
            raise RuntimeError(f"missing proc {req} in {cl_spec}")

    for a in (-32768, -4, -3, -2, -1, 0, 1, 2, 3, 4, 32767):
        cl_exec._eval_cl_env(procs["f3_freeze"], {"a": ("sint16", a)})
    for pname, q in (("fq_freeze_4591", 4591), ("fq_freeze_7177", 7177), ("fq_freeze_7879", 7879)):
        for a in (-33554432, -q * 1000, -q, -1, 0, 1, q, 22957296, 33554432):
            cl_exec._eval_cl_env(procs[pname], {"a": ("sint32", a)})
    for d in (-4096, -1, 0, 1, 2, 4096):
        for g0 in (-4096, -1, 0, 1, 4096):
            cl_exec._eval_cl_env(procs["divstep_inner"], {"delta": ("sint32", d), "g0": ("sint16", g0)})
    for a, b in ((0, 0), (1, 1), (0x80, 0x02), (0x53, 0xCA), (0xFF, 0xFF)):
        cl_exec._eval_cl_env(procs["hqc_gf_mul"], {"a": ("uint8", a), "b": ("uint8", b)})
    for pname, n in (("hqc_barrett_17669", 17669), ("hqc_barrett_35851", 35851), ("hqc_barrett_57637", 57637)):
        for x in (0, 1, n - 1, n, n + 1, 2 * n, 16714729, 16777215):
            cl_exec._eval_cl_env(procs[pname], {"x": ("uint32", x)})
    for a, b in ((-16383, -16383), (-16383, 16383), (0, 0), (1234, -567), (16383, 16383)):
        cl_exec._eval_cl_env(procs["hqc_rm_hadamard_step"], {"a": ("sint16", a), "b": ("sint16", b)})
    for cand, ex, fd in ((0, 0, 0), (0, 1, 0), (0, 1, 1), (42, 42, 0), (65535, 65534, 0)):
        cl_exec._eval_cl_env(
            procs["hqc_ct_dup_check_step"],
            {"cand": ("uint32", cand), "existing": ("uint32", ex), "found": ("uint32", fd)},
        )
    for acc, a0, b0, a1, b1, a2, b2, a3, b3 in (
        (0, 0, 0, 0, 0, 0, 0, 0, 0),
        (1, 2, 3, 4, 5, 6, 7, 8, 9),
        (65535, 65535, 65535, 1, 1, 2, 3, 4, 5),
    ):
        cl_exec._eval_cl_env(
            procs["frodo_mac_4x8_lane"],
            {
                "acc": ("uint16", acc),
                "a0": ("uint16", a0), "b0": ("uint16", b0),
                "a1": ("uint16", a1), "b1": ("uint16", b1),
                "a2": ("uint16", a2), "b2": ("uint16", b2),
                "a3": ("uint16", a3), "b3": ("uint16", b3),
            },
        )
    for lo, hi, cin in (
        (0, 0, 0),
        (0, 1, 0),
        (0xFFFFFFFFFFFFFFFF, 0, 1),
        (0x8000000000000000, 36028797018963967, 4611686018427387903),
        (0xFFFFFFFFFFFFFFFF, 36028797018963967, 4611686018427387903),
    ):
        cl_exec._eval_cl_env(
            procs["x448_carry_step"],
            {"lo": ("uint64", lo), "hi": ("uint64", hi), "carryIn": ("uint64", cin)},
        )
    _verify_sntrup_scalar_cl(procs)
    return len(required)


def _verify_sntrup_scalar_cl(procs: dict[str, str]) -> None:
    ntt_p = 0x3FFFFFEE00000001
    ntt_two_p = 0x7FFFFFDC00000002
    ntt_four_p = 0xFFFFFFB800000004
    ntt_half_p = 0x1FFFFFF700000001
    for pname, q, bound in (
        ("sntrup_fq_reduce64_4591", 4591, 38000000000),
        ("sntrup_fq_reduce64_7177", 7177, 55000000000),
        ("sntrup_fq_reduce64_7879", 7879, 60000000000),
    ):
        for v in (-bound, -bound + 1, -q * 1000000, -q, -1, 0, 1, q, bound - 1, bound):
            cl_exec._eval_cl_env(procs[pname], {"v": ("sint64", v)})
    for a, b in ((0, 0), (1, 1), (ntt_p + 1, 2), (ntt_two_p - 1, ntt_two_p - 1)):
        cl_exec._eval_cl_env(procs["sntrup_ntt_mont_mul"], {"a": ("uint64", a), "b": ("uint64", b)})
    for a, b in ((0, 0), (ntt_four_p - 1, ntt_p - 1), (ntt_two_p + 5, 0x30C6396DC05CBB19)):
        cl_exec._eval_cl_env(procs["sntrup_ntt_mont_mul_4p_p"], {"a": ("uint64", a), "b": ("uint64", b)})
    for s in (0, 1, ntt_two_p - 1, ntt_two_p, ntt_four_p - 1):
        cl_exec._eval_cl_env(procs["sntrup_ntt_reduce2p"], {"s": ("uint64", s)})
    for u, v in ((0, 0), (0, ntt_two_p - 1), (ntt_two_p - 1, 0), (ntt_p, ntt_p), (ntt_two_p - 1, ntt_two_p - 1)):
        cl_exec._eval_cl_env(procs["sntrup_ntt_sub2p"], {"u": ("uint64", u), "v": ("uint64", v)})
    for v in (0, 1, ntt_p - 1, ntt_p, ntt_two_p - 1):
        cl_exec._eval_cl_env(procs["sntrup_ntt_canon"], {"v": ("uint64", v)})
    for v in (-32768, -3939, -1, 0, 1, 3939, 32767):
        cl_exec._eval_cl_env(procs["sntrup_ntt_from_i16"], {"v": ("sint16", v)})
    for x in (0, 1, ntt_half_p - 1, ntt_half_p, ntt_p - 1, ntt_p, ntt_p + ntt_half_p, ntt_two_p - 1):
        cl_exec._eval_cl_env(procs["sntrup_ntt_to_i64"], {"x": ("uint64", x)})
    r3_bits = ((0, 0), (1, 0), (0, 1))
    for gp, gm in r3_bits:
        for fp, fm in r3_bits:
            for fp0, fm0 in r3_bits:
                for gp0, gm0 in r3_bits:
                    env = {
                        "gp": ("uint64", gp), "gmRaw": ("uint64", gm),
                        "fp": ("uint64", fp), "fmRaw": ("uint64", fm),
                        "fp0": ("uint64", fp0), "fm0Raw": ("uint64", fm0),
                        "gp0": ("uint64", gp0), "gm0Raw": ("uint64", gm0),
                    }
                    cl_exec._eval_cl_env(procs["sntrup_r3_lincomb_pos"], env)
                    cl_exec._eval_cl_env(procs["sntrup_r3_lincomb_neg"], env)
    overlap_env = {
        "gp": ("uint64", 0xFFFF), "gmRaw": ("uint64", 0xFFFF),
        "fp": ("uint64", 0xAAAA), "fmRaw": ("uint64", 0xFFFF),
        "fp0": ("uint64", 0x5555), "fm0Raw": ("uint64", 0xFFFF),
        "gp0": ("uint64", 0x0F0F), "gm0Raw": ("uint64", 0xFFFF),
    }
    cl_exec._eval_cl_env(procs["sntrup_r3_lincomb_pos"], overlap_env)
    cl_exec._eval_cl_env(procs["sntrup_r3_lincomb_neg"], overlap_env)


def _verify_emitted_cl(fname: str, cl_src: str) -> None:
    procs = cl_exec._split_cl_procs(cl_src)
    assert len(procs) == 1, f"expected 1 proc in {fname}"
    proc = next(iter(procs.values()))
    if fname.startswith("sntrupPolyMulAcc16Asm_"):
        args: dict[str, tuple[str, int]] = {f"d{i}": ("sint32", i * 1000 - 7000) for i in range(16)}
        args.update({f"a{i}": ("sint16", i * 301 - 2200) for i in range(16)})
        args["b"] = ("sint16", -1937)
        cl_exec._eval_cl_env(proc, args)
    elif fname.startswith("x448FeMulAsm_"):
        proc_json = simd_lifter.load_proc_contract("x448FeMulAsm")
        limb_mask = _uint64_exclusive_upper(_param_by_name(proc_json, "a")["in_bound"]) - 1
        for a_in, b_in in (
            ([limb_mask] * 8, [limb_mask] * 8),
            ([1, 0, 0, 0, 0, 0, 0, 0], [limb_mask, 0, 1, 2, 3, 4, 5, 6]),
            ([(i * 0x123456789ABCDE + 17) & limb_mask for i in range(8)],
             [(i * 0xFEDCBA98765432 + 99) & limb_mask for i in range(8)]),
        ):
            args = {f"a{i}": ("uint64", a_in[i]) for i in range(8)}
            args.update({f"b{i}": ("uint64", b_in[i]) for i in range(8)})
            cl_exec._eval_cl_env(proc, args)
    elif fname.startswith("x448FeSqrAsm_"):
        proc_json = simd_lifter.load_proc_contract("x448FeSqrAsm")
        limb_mask = _uint64_exclusive_upper(_param_by_name(proc_json, "a")["in_bound"]) - 1
        for a_in in (
            [limb_mask] * 8,
            ([1, 2, 3, 4, 5, 6, 7, 8]),
            [(i * 0x123456789ABCDE + 17) & limb_mask for i in range(8)],
        ):
            args = {f"a{i}": ("uint64", a_in[i]) for i in range(8)}
            cl_exec._eval_cl_env(proc, args)


def _run_negative_mutation_tests(
    arch: str,
    snt_insns: list[tuple[int, str, str, str]],
    mul_insns: list[tuple[int, str, str, str]],
    sqr_insns: list[tuple[int, str, str, str]],
    cons_elf: simd_lifter.Elf64Image,
    root_elf: simd_lifter.Elf64Image,
) -> None:
    """Prove that mutating or dropping a single instruction, tampering ELF bytes, or reading OOB FAILS."""
    # 0a. Raw ELF byte tamper must raise ElfAbiError on every Phase 2 assembly leaf.
    for label, orig, elf_img, lift_fn in (
        ("sntrupPolyMulAcc16Asm", snt_insns, cons_elf, lambda ins, e: lift_sntrup_poly_mul_acc16(ins, arch, elf=e)),
        ("x448FeMulAsm", mul_insns, root_elf, lambda ins, e: lift_x448_field_leaf(ins, arch, is_sqr=False, elf=e)),
        ("x448FeSqrAsm", sqr_insns, root_elf, lambda ins, e: lift_x448_field_leaf(ins, arch, is_sqr=True, elf=e)),
    ):
        pc0, hex0, op0, ops0 = orig[0]
        tampered_hex = ("00" if hex0[:2] != "00" else "ff") + hex0[2:]
        bad_raw = [(pc0, tampered_hex, op0, ops0), *orig[1:]]
        try:
            lift_fn(bad_raw, elf_img)
            raise RuntimeError(f"negative test failed: tampered ELF byte in {arch} {label} was accepted")
        except elf_abi_check.ElfAbiError:
            pass

    # 0b. 1-byte OOB memory access must raise ElfAbiError on every Phase 2 assembly leaf.
    oob_snt = list(snt_insns)
    if arch == "amd64":
        for i, (pc, rh, op, ops_s) in enumerate(oob_snt):
            if op == "VMOVDQU" and "0(SI)" in ops_s:
                oob_snt[i] = (pc, rh, op, ops_s.replace("0(SI)", "1(SI)"))
                break
    else:
        for i, (pc, rh, op, ops_s) in enumerate(oob_snt):
            if op == "ADD" and "$16, R1, R3" in ops_s:
                oob_snt[i] = (pc, rh, op, "$17, R1, R3")
                break
    try:
        lift_sntrup_poly_mul_acc16(oob_snt, arch)
        raise RuntimeError(f"negative test failed: 1-byte OOB load in {arch} sntrupPolyMulAcc16Asm was accepted")
    except elf_abi_check.ElfAbiError:
        pass

    for label, orig, is_sqr in (("x448FeMulAsm", mul_insns, False), ("x448FeSqrAsm", sqr_insns, True)):
        oob_x = list(orig)
        mutated = False
        for i, (pc, rh, op, ops_s) in enumerate(oob_x):
            if arch == "amd64" and op == "MOVQ" and "0x38(SI)" in ops_s:
                oob_x[i] = (pc, rh, op, ops_s.replace("0x38(SI)", "0x39(SI)"))
                mutated = True
                break
            if arch == "arm64" and op == "MOVD" and "56(R1)" in ops_s:
                oob_x[i] = (pc, rh, op, ops_s.replace("56(R1)", "57(R1)"))
                mutated = True
                break
        if not mutated:
            raise RuntimeError(f"negative test setup failed: no 56-byte limb load found in {arch} {label}")
        try:
            lift_x448_field_leaf(oob_x, arch, is_sqr=is_sqr)
            raise RuntimeError(f"negative test failed: 1-byte OOB load in {arch} {label} was accepted")
        except elf_abi_check.ElfAbiError:
            pass

    # 1. Drop an arithmetic instruction from sntrupPolyMulAcc16Asm -> postcondition must fail.
    bad_snt = list(snt_insns)
    target_op = "VPADDD" if arch == "amd64" else "VADD"
    for i, (_pc, _rh, op, _) in enumerate(bad_snt):
        if op == target_op:
            bad_snt.pop(i)
            break
    failed = False
    try:
        cl_bad = lift_sntrup_poly_mul_acc16(bad_snt, arch)
        _verify_emitted_cl(f"sntrupPolyMulAcc16Asm_{arch}.cl", cl_bad)
    except (AssertionError, RuntimeError):
        failed = True
    if not failed:
        raise RuntimeError(f"negative test failed: dropped {target_op} in {arch} sntrupPolyMulAcc16Asm was accepted")

    # 2. Drop a vector register clear from sntrupPolyMulAcc16Asm -> epilogue check must fail.
    bad_snt_wipe = list(snt_insns)
    clear_op = "VPXOR" if arch == "amd64" else "VEOR"
    for i in range(len(bad_snt_wipe) - 1, -1, -1):
        if bad_snt_wipe[i][2] == clear_op:
            bad_snt_wipe.pop(i)
            break
    failed = False
    try:
        lift_sntrup_poly_mul_acc16(bad_snt_wipe, arch)
    except RuntimeError:
        failed = True
    if not failed:
        raise RuntimeError(f"negative test failed: dropped {clear_op} in {arch} sntrupPolyMulAcc16Asm was accepted")

    # 3. Mutate an addition in x448FeMulAsm & x448FeSqrAsm -> lifted CryptoLine eqmod must fail.
    for label, orig, is_sqr in (("x448FeMulAsm", mul_insns, False), ("x448FeSqrAsm", sqr_insns, True)):
        # 3a. Drop a stack-wipe zeroing instruction before RET -> must fail unzeroed stack check.
        bad_wipe = list(orig)
        wipe_op = "MOVQ" if arch == "amd64" else "MOVD"
        dropped_wipe = False
        for i in range(len(bad_wipe) - 1, -1, -1):
            _pc, _rh, op_i, ops_i = bad_wipe[i]
            if op_i == wipe_op and (ops_i.startswith("AX,") or ops_i.startswith("ZR,")) and ("(SP)" in ops_i or "(RSP)" in ops_i):
                bad_wipe.pop(i)
                dropped_wipe = True
                break
        if not dropped_wipe:
            raise RuntimeError(f"negative test setup failed: no stack-wipe insn found in {arch} {label}")
        failed = False
        try:
            lift_x448_field_leaf(bad_wipe, arch, is_sqr=is_sqr)
        except RuntimeError:
            failed = True
        if not failed:
            raise RuntimeError(f"negative test failed: dropped stack wipe in {arch} {label} was accepted")

        # 3b. Drop a fold ADDQ/ADCQ (or ADDS/ADC) pair -> lifted CryptoLine must fail postcondition.
        bad_fold = list(orig)
        add_op = "ADDQ" if arch == "amd64" else "ADDS"
        adc_op = "ADCQ" if arch == "amd64" else "ADC"
        # Pick an ADD+ADC pair near the middle (after multiplication accumulation).
        mid = len(bad_fold) // 2
        for i in range(mid, len(bad_fold) - 1):
            if bad_fold[i][2] == add_op and bad_fold[i + 1][2] == adc_op:
                del bad_fold[i : i + 2]
                break
        failed = False
        try:
            cl_bad = lift_x448_field_leaf(bad_fold, arch, is_sqr=is_sqr)
            _verify_emitted_cl(f"{label}_{arch}.cl", cl_bad)
        except (AssertionError, RuntimeError):
            failed = True
        if not failed:
            raise RuntimeError(f"negative test failed: dropped {add_op}/{adc_op} in {arch} {label} was accepted")


def verify_all_phase2_cryptoline(out_dir: Path | None = None) -> tuple[int, list[Path]]:
    cl_spec = ROOT / "spec/generated/phase2_scalar.cl"
    if not cl_spec.is_file() or cl_spec.stat().st_size == 0:
        raise RuntimeError(f"missing {cl_spec}")
    n_scalar = _verify_phase2_scalar_cl(cl_spec)

    emitted: list[Path] = []
    env = os.environ.copy()

    with tempfile.TemporaryDirectory() as tmp_s:
        tmp = Path(tmp_s)
        target_dir = out_dir if out_dir is not None else tmp
        for arch in ("amd64", "arm64"):
            elf = tmp / f"phase2_kernels_{arch}.test"
            root_elf = tmp / f"root_x448_kernels_{arch}.test"
            build_env = env.copy()
            build_env.update({"CGO_ENABLED": "0", "GOOS": "linux", "GOARCH": arch})
            subprocess.check_call(
                [
                    "go", "test",
                    "-c", "-o", str(elf), "./internal/kernels",
                ],
                cwd=str(ROOT / "conservative"),
                env=build_env,
            )
            subprocess.check_call(
                [
                    "go", "test",
                    "-c", "-o", str(root_elf), "./internal/kernels",
                ],
                cwd=str(ROOT),
                env=build_env,
            )
            dump = subprocess.check_output(
                ["go", "tool", "objdump", "-s", r"gosuda\.org/pqc/conservative/internal/kernels\.", str(elf)],
                cwd=str(ROOT / "conservative"),
                env=env,
                text=True,
            )
            root_dump = subprocess.check_output(
                ["go", "tool", "objdump", "-s", r"gosuda\.org/pqc/internal/kernels\.x448", str(root_elf)],
                cwd=str(ROOT),
                env=env,
                text=True,
            )
            cons_elf_img = simd_lifter.Elf64Image(elf)
            root_elf_img = simd_lifter.Elf64Image(root_elf)
            snt_insns = extract_symbol_insns(dump, "gosuda.org/pqc/conservative/internal/kernels.sntrupPolyMulAcc16Asm")
            mul_insns = extract_symbol_insns(root_dump, "gosuda.org/pqc/internal/kernels.x448FeMulAsm")
            sqr_insns = extract_symbol_insns(root_dump, "gosuda.org/pqc/internal/kernels.x448FeSqrAsm")

            for fname, cl_src in (
                (f"sntrupPolyMulAcc16Asm_{arch}.cl", lift_sntrup_poly_mul_acc16(snt_insns, arch, elf=cons_elf_img)),
                (f"x448FeMulAsm_{arch}.cl", lift_x448_field_leaf(mul_insns, arch, is_sqr=False, elf=root_elf_img)),
                (f"x448FeSqrAsm_{arch}.cl", lift_x448_field_leaf(sqr_insns, arch, is_sqr=True, elf=root_elf_img)),
            ):
                _verify_emitted_cl(fname, cl_src)
                p = target_dir / fname
                p.write_text(cl_src, encoding="utf-8")
                emitted.append(p)
            _run_negative_mutation_tests(arch, snt_insns, mul_insns, sqr_insns, cons_elf_img, root_elf_img)
    return n_scalar, emitted


def main() -> int:
    out_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else None
    n_scalar, emitted = verify_all_phase2_cryptoline(out_dir)
    print(
        f"cryptoline phase2 lifter PASS: verified {n_scalar} spec procs + {len(emitted)} real-ELF lifted "
        f"Tier C assembly leaves (+ negative mutation tests) on linux/{{amd64,arm64}}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
