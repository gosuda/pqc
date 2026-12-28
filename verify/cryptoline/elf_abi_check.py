#!/usr/bin/env python3
"""Shared linked-ELF raw-byte opcode cross-checker and ABI memory-offset bounds verifier.

Used across all 10 assembly files in Layer 3 CryptoLine (simd_lifter.py, phase2_lifter.py)
and Layer 3 SMT-ASM (verify_smt_asm.py) to complement Plan 9 static checks in ctaudit asm
at the post-assembler, post-link ELF machine-code level:
  1. verify_raw_elf_bytes: asserts ELF .text bytes match objdump hex byte-for-byte, rejects
     forbidden branch/call/div machine encodings, and cross-checks critical SIMD/AES/SHA3/RET
     opcodes against raw instruction bytes.
  2. verify_abi_bounds: tracks ABI0 argument pointers, local stack frame bounds, .rodata
     loads, and ARM64 post-increment cursors, failing closed on any out-of-bounds memory
     access, write to a read-only input buffer, or caller stack frame corruption.
"""

from __future__ import annotations

import re
from typing import Any, Callable


class ElfAbiError(RuntimeError):
    """Fail-closed error for raw ELF byte mismatch, forbidden encoding, or ABI OOB."""


AMD64_LEGACY_PREFIXES = frozenset({
    0xF0, 0xF2, 0xF3, 0x2E, 0x36, 0x3E, 0x26, 0x64, 0x65, 0x66, 0x67,
})

_MEM_RE = re.compile(r"^(-?(?:0x[0-9a-fA-F]+|\d+))?\(([A-Z0-9]+)\)$")
_RIP_MEM_RE = re.compile(r"^(?:0x[0-9a-fA-F]+|\d+)\(IP\)$")
_ABS_HEX_RE = re.compile(r"^0x[0-9a-fA-F]+$")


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


def _parse_mem(tok: str) -> tuple[int, str] | None:
    m = _MEM_RE.match(tok.strip())
    if not m:
        return None
    off = int(m.group(1), 0) if m.group(1) else 0
    return off, m.group(2)


def _strip_amd64_prefixes(raw: bytes) -> tuple[list[int], int | None, bytes]:
    i = 0
    prefixes: list[int] = []
    while i < len(raw) and raw[i] in AMD64_LEGACY_PREFIXES:
        prefixes.append(raw[i])
        i += 1
    rex: int | None = None
    if i < len(raw) and 0x40 <= raw[i] <= 0x4F:
        rex = raw[i]
        i += 1
    return prefixes, rex, raw[i:]


def _decode_vex(raw: bytes) -> tuple[int, int, bytes] | None:
    """Decode 2-byte (C5) or 3-byte (C4) VEX prefix, returning (map_sel, opcode, tail)."""
    if len(raw) >= 3 and raw[0] == 0xC5:
        return 1, raw[2], raw[3:]
    if len(raw) >= 4 and raw[0] == 0xC4:
        map_sel = raw[1] & 0x1F
        return map_sel, raw[3], raw[4:]
    return None


def _check_amd64_raw_opcode(raw: bytes, op: str, sym: str, pc: int) -> None:
    if not raw:
        raise ElfAbiError(f"{sym}@0x{pc:x}: empty raw bytes for {op}")

    # Check VEX-encoded vector instructions first (cannot be legacy branch/div).
    vex = _decode_vex(raw)
    if vex is not None:
        map_sel, vop, _tail = vex
        expected_vex = {
            "VZEROUPPER": (1, 0x77),
            "VPMULHW": (1, 0xE5),
            "VPMULLW": (1, 0xD5),
            "VPMULLD": (2, 0x40),
            "VPMULDQ": (2, 0x28),
            "VPXOR": (1, 0xEF),
            "VPOR": (1, 0xEB),
            "VPAND": (1, 0xDB),
            "VPANDN": (1, 0xDF),
            "VPADDW": (1, 0xFD),
            "VPSUBW": (1, 0xF9),
            "VPADDD": (1, 0xFE),
            "VPSUBD": (1, 0xFA),
            "VPADDQ": (1, 0xD4),
            "VPSUBQ": (1, 0xFB),
        }
        if op in expected_vex and (map_sel, vop) != expected_vex[op]:
            raise ElfAbiError(
                f"{sym}@0x{pc:x}: VEX opcode mismatch for {op}: got map={map_sel} op=0x{vop:02x}"
            )
        return

    prefixes, _rex, tail = _strip_amd64_prefixes(raw)
    if not tail:
        raise ElfAbiError(f"{sym}@0x{pc:x}: prefix-only instruction for {op}")
    b0 = tail[0]

    # Reject forbidden raw x86-64 branch / call / far-ret / loop / syscall / div machine encodings.
    if b0 in (0x9A, 0xC2, 0xCA, 0xCB, 0xCD, 0xE0, 0xE1, 0xE2, 0xE3, 0xE8, 0xE9, 0xEA, 0xEB) or (0x70 <= b0 <= 0x7F):
        raise ElfAbiError(f"{sym}@0x{pc:x}: forbidden x86-64 control-flow/int opcode 0x{b0:02x} ({op})")
    if b0 == 0x0F and len(tail) >= 2 and ((0x80 <= tail[1] <= 0x8F) or tail[1] in (0x05, 0x34)):
        raise ElfAbiError(f"{sym}@0x{pc:x}: forbidden x86-64 Jcc32/SYSCALL opcode 0x0f 0x{tail[1]:02x} ({op})")
    if b0 == 0xFF and len(tail) >= 2:
        modrm_reg = (tail[1] >> 3) & 0x7
        if modrm_reg in (2, 3, 4, 5):
            raise ElfAbiError(f"{sym}@0x{pc:x}: forbidden x86-64 indirect CALL/JMP 0xff /{modrm_reg} ({op})")
    if b0 in (0xF6, 0xF7) and len(tail) >= 2:
        modrm_reg = (tail[1] >> 3) & 0x7
        if modrm_reg in (6, 7):
            raise ElfAbiError(f"{sym}@0x{pc:x}: forbidden x86-64 DIV/IDIV 0x{b0:02x} /{modrm_reg} ({op})")

    # Cross-check critical scalar/AES/RET opcodes against raw machine bytes.
    if op == "RET":
        if b0 != 0xC3:
            raise ElfAbiError(f"{sym}@0x{pc:x}: RET expected 0xc3, got 0x{b0:02x}")
    elif op == "AESENC":
        if 0x66 not in prefixes or len(tail) < 3 or tail[:3] != bytes((0x0F, 0x38, 0xDC)):
            raise ElfAbiError(f"{sym}@0x{pc:x}: AESENC raw bytes mismatch: {raw.hex()}")
    elif op == "MULQ":
        if b0 != 0xF7 or len(tail) < 2 or ((tail[1] >> 3) & 0x7) != 4:
            raise ElfAbiError(f"{sym}@0x{pc:x}: MULQ raw bytes mismatch: {raw.hex()}")


def _check_arm64_raw_opcode(word: int, op: str, sym: str, pc: int) -> None:
    # Reject forbidden raw ARM64 branch / call / div encodings.
    if (word & 0xFC000000) == 0x14000000:
        raise ElfAbiError(f"{sym}@0x{pc:x}: forbidden arm64 B encoding 0x{word:08x} ({op})")
    if (word & 0xFC000000) == 0x94000000:
        raise ElfAbiError(f"{sym}@0x{pc:x}: forbidden arm64 BL encoding 0x{word:08x} ({op})")
    if (word & 0xFF000010) == 0x54000000:
        raise ElfAbiError(f"{sym}@0x{pc:x}: forbidden arm64 B.cond encoding 0x{word:08x} ({op})")
    if (word & 0x7E000000) == 0x34000000:
        raise ElfAbiError(f"{sym}@0x{pc:x}: forbidden arm64 CBZ/CBNZ encoding 0x{word:08x} ({op})")
    if (word & 0x7E000000) == 0x36000000:
        raise ElfAbiError(f"{sym}@0x{pc:x}: forbidden arm64 TBZ/TBNZ encoding 0x{word:08x} ({op})")
    if (word & 0xFFDFFC1F) == 0xD61F0000:
        raise ElfAbiError(f"{sym}@0x{pc:x}: forbidden arm64 BR/BLR encoding 0x{word:08x} ({op})")
    if (word & 0x7FE0FC00) == 0x1AC00800:
        raise ElfAbiError(f"{sym}@0x{pc:x}: forbidden arm64 UDIV/SDIV encoding 0x{word:08x} ({op})")

    # Cross-check critical ARM64 crypto/SHA3/RET opcodes against raw 32-bit word.
    if op == "RET":
        if word != 0xD65F03C0:
            raise ElfAbiError(f"{sym}@0x{pc:x}: RET word mismatch 0x{word:08x} (expected exact RET X30 0xd65f03c0)")
    elif op == "AESE":
        if (word & 0xFFFFFC00) != 0x4E284800:
            raise ElfAbiError(f"{sym}@0x{pc:x}: AESE word mismatch 0x{word:08x}")
    elif op == "AESMC":
        if (word & 0xFFFFFC00) != 0x4E286800:
            raise ElfAbiError(f"{sym}@0x{pc:x}: AESMC word mismatch 0x{word:08x}")
    elif op == "EOR3":
        if (word & 0xFFE08000) != 0xCE000000:
            raise ElfAbiError(f"{sym}@0x{pc:x}: EOR3 word mismatch 0x{word:08x}")
    elif op == "BCAX":
        if (word & 0xFFE08000) != 0xCE200000:
            raise ElfAbiError(f"{sym}@0x{pc:x}: BCAX word mismatch 0x{word:08x}")
    elif op == "RAX1":
        if (word & 0xFFE0FC00) != 0xCE608C00:
            raise ElfAbiError(f"{sym}@0x{pc:x}: RAX1 word mismatch 0x{word:08x}")
    elif op == "XAR":
        if (word & 0xFFE00000) != 0xCE800000:
            raise ElfAbiError(f"{sym}@0x{pc:x}: XAR word mismatch 0x{word:08x}")


def verify_raw_elf_bytes(
    elf_bytes_at_pc: Callable[[int, int], bytes],
    insns: list[tuple[int, str, str, str]],
    arch: str,
    sym: str,
) -> None:
    """Cross-check disassembled instructions against raw ELF .text bytes and opcode encodings."""
    if not insns:
        raise ElfAbiError(f"{sym}: empty instruction list")
    if arch not in ("amd64", "arm64"):
        raise ElfAbiError(f"{sym}: unsupported arch {arch!r}")

    for pc, raw_hex, op, _operands in insns:
        clean_hex = raw_hex.replace(" ", "").lower()
        if not clean_hex or len(clean_hex) % 2 != 0:
            raise ElfAbiError(f"{sym}@0x{pc:x}: invalid raw hex {raw_hex!r} for {op}")

        if arch == "amd64":
            want = bytes.fromhex(clean_hex)
            actual = elf_bytes_at_pc(pc, len(want))
            if actual != want:
                raise ElfAbiError(
                    f"{sym}@0x{pc:x}: ELF bytes mismatch for {op}: "
                    f"elf={actual.hex()} objdump={want.hex()}"
                )
            # Handle Go x86asm VZEROUPPER+RET fusion (c5f877c3).
            if op == "VZEROUPPER" and clean_hex == "c5f877c3":
                _check_amd64_raw_opcode(want[:3], "VZEROUPPER", sym, pc)
                _check_amd64_raw_opcode(want[3:], "RET", sym, pc + 3)
            else:
                _check_amd64_raw_opcode(want, op, sym, pc)
        else:
            if len(clean_hex) != 8:
                raise ElfAbiError(f"{sym}@0x{pc:x}: arm64 instruction hex must be 8 nibbles, got {clean_hex!r}")
            actual4 = elf_bytes_at_pc(pc, 4)
            if len(actual4) != 4:
                raise ElfAbiError(f"{sym}@0x{pc:x}: short arm64 ELF read ({len(actual4)} bytes)")
            word = int.from_bytes(actual4, "little")
            want_word = int(clean_hex, 16)
            if word != want_word:
                raise ElfAbiError(
                    f"{sym}@0x{pc:x}: arm64 ELF word mismatch for {op}: "
                    f"elf=0x{word:08x} objdump=0x{want_word:08x}"
                )
            _check_arm64_raw_opcode(word, op, sym, pc)


def _normalize_abi_spec(abi_spec: dict[str, Any], arch: str) -> tuple[int, dict[int, dict[str, Any]], dict[str, dict[str, Any]]]:
    """Normalize either an explicit abi_spec dict or a simd_contracts.json proc entry."""
    frame_raw = abi_spec.get("stack_frame_bytes", 0)
    if isinstance(frame_raw, dict):
        frame_bytes = int(frame_raw.get(arch, 0))
    else:
        frame_bytes = int(frame_raw)

    raw_args = abi_spec.get("args")
    if raw_args is None:
        # Derive ABI0 8-byte pointer/scalar slot offsets sequentially starting at +8.
        raw_args = []
        slot = 8
        for p in abi_spec.get("params", ()):
            entry = dict(p)
            entry.setdefault("slot_offset", slot)
            entry.setdefault("kind", "ptr")
            entry.setdefault("access", "rw")
            raw_args.append(entry)
            slot += int(entry.get("slot_stride", 8))

    slot_map: dict[int, dict[str, Any]] = {}
    name_map: dict[str, dict[str, Any]] = {}
    for entry in raw_args:
        slot_off = int(entry["slot_offset"])
        info = {
            "name": str(entry["name"]),
            "slot_offset": slot_off,
            "kind": str(entry.get("kind", "ptr")),
            "abi_bytes": int(entry["abi_bytes"]),
            "access": str(entry.get("access", "ro")),
        }
        slot_map[slot_off] = info
        name_map[info["name"]] = info
    return frame_bytes, slot_map, name_map


def _amd64_mem_width(op: str, other_tok: str, raw_hex: str = "") -> int:
    t = other_tok.strip().upper()
    if op in ("VMOVDQU", "VMOVDQA", "VPXOR", "VPOR", "VPAND", "VPANDN", "VPADDW", "VPSUBW", "VPADDD", "VPSUBD"):
        if t.startswith("Y"):
            return 32
        if t.startswith("X"):
            return 16
        return 32
    if op in ("MOVDQU", "MOVDQA", "MOVO", "PXOR", "AESENC"):
        return 16
    if op == "VPBROADCASTW":
        return 2
    if op == "VPBROADCASTD":
        return 4
    if op == "VPBROADCASTQ":
        return 8
    if op in ("MOVQ", "VMOVQ", "ADDQ", "ADCQ", "SUBQ", "SBBQ", "MULQ", "XORQ", "ANDQ", "ORQ"):
        return 8
    if op in ("MOVL", "VMOVD", "MOVLQZX", "ADDL", "SUBL"):
        return 4
    if op in ("MOVW", "MOVWLZX", "MOVWLSX", "MOVWQSX"):
        return 2
    if op in ("MOVB", "MOVBLZX", "MOVBQSX"):
        return 1
    if op in ("MOVSX", "MOVZX") and raw_hex:
        _, _, tail = _strip_amd64_prefixes(bytes.fromhex(raw_hex.replace(" ", "")))
        if len(tail) >= 2 and tail[0] == 0x0F:
            if tail[1] in (0xBE, 0xB6):
                return 1
            if tail[1] in (0xBF, 0xB7):
                return 2
    raise ElfAbiError(f"unsupported amd64 memory access width for {op} with {other_tok!r}")


def _arm64_vreg_list_bytes(vtok: str, op: str) -> int:
    s = vtok.strip()
    if s.startswith("[") and s.endswith("]"):
        elems = [e.strip() for e in s[1:-1].split(",") if e.strip()]
    else:
        elems = [s]
    if not elems:
        raise ElfAbiError(f"empty arm64 vector register list in {op}: {vtok!r}")
    if op in ("VLD1R", "VLD1R.P"):
        e0 = elems[0].upper()
        if ".B" in e0:
            return 1
        if ".H" in e0:
            return 2
        if ".S" in e0:
            return 4
        if ".D" in e0:
            return 8
        raise ElfAbiError(f"unsupported VLD1R lane specifier {e0!r}")
    total = 0
    for e in elems:
        eu = e.upper()
        if ".B16" in eu or ".H8" in eu or ".S4" in eu or ".D2" in eu:
            total += 16
        elif ".B8" in eu or ".H4" in eu or ".S2" in eu:
            total += 8
        elif ".D[" in eu:
            total += 8
        elif ".S[" in eu:
            total += 4
        elif ".H[" in eu:
            total += 2
        elif ".B[" in eu:
            total += 1
        else:
            raise ElfAbiError(f"unsupported arm64 vector width in {op}: {e!r}")
    return total


def _arm64_mem_width(op: str, other_tok: str) -> int:
    if op in ("VLD1", "VLD1.P", "VLD2", "VLD2.P", "VST1", "VST1.P", "VST2", "VST2.P", "VLD1R", "VLD1R.P"):
        return _arm64_vreg_list_bytes(other_tok, op)
    if op in ("MOVD", "MOVD.W", "MOVD.P", "FMOVD"):
        return 8
    if op in ("MOVW", "MOVWU", "FMOVS"):
        return 4
    if op in ("MOVH", "MOVHU"):
        return 2
    if op in ("MOVB", "MOVBU"):
        return 1
    if op in ("LDP", "STP"):
        return 16
    raise ElfAbiError(f"unsupported arm64 memory access width for {op} with {other_tok!r}")


def _check_region_access(
    region: str,
    eff_off: int,
    width: int,
    is_store: bool,
    frame_active: int,
    sp_arg_delta: int,
    local_hi: int,
    slot_map: dict[int, dict[str, Any]],
    name_map: dict[str, dict[str, Any]],
    arch: str,
    sym: str,
    pc: int,
    op: str,
) -> dict[str, Any] | None:
    """Validate one load/store against ABI regions. Returns arg info when loading an ABI0 arg slot."""
    if region == "sp":
        # Check caller ABI0 argument slot access (always read-only).
        arg_off = eff_off - sp_arg_delta
        if arg_off in slot_map and eff_off >= sp_arg_delta:
            if is_store:
                raise ElfAbiError(
                    f"{sym}@0x{pc:x}: {op} attempted write to caller ABI0 arg slot SP+{eff_off}"
                )
            info = slot_map[arg_off]
            if info["kind"] == "ptr" and width != 8:
                raise ElfAbiError(
                    f"{sym}@0x{pc:x}: {op} loaded pointer arg {info['name']} with width {width} != 8"
                )
            if info["kind"] == "scalar" and width > info["abi_bytes"]:
                raise ElfAbiError(
                    f"{sym}@0x{pc:x}: {op} loaded scalar arg {info['name']} width {width} > {info['abi_bytes']}"
                )
            return info

        # Check local stack frame bounds.
        if frame_active <= 0:
            raise ElfAbiError(
                f"{sym}@0x{pc:x}: {op} accessed stack SP+{eff_off} (width={width}) with zero local frame"
            )
        lo_guard = 8 if arch == "arm64" else 0
        if eff_off < lo_guard or eff_off + width > local_hi:
            raise ElfAbiError(
                f"{sym}@0x{pc:x}: {op} stack OOB SP+{eff_off}..{eff_off + width} "
                f"outside local frame [{lo_guard}, {local_hi})"
            )
        return None

    if region == "rodata":
        if is_store:
            raise ElfAbiError(f"{sym}@0x{pc:x}: {op} attempted write to read-only .rodata")
        ro_info = name_map.get("__rodata__")
        if eff_off < 0:
            raise ElfAbiError(f"{sym}@0x{pc:x}: {op} negative .rodata offset {eff_off}")
        if ro_info is not None and eff_off + width > ro_info["abi_bytes"]:
            raise ElfAbiError(
                f"{sym}@0x{pc:x}: {op} OOB .rodata load [{eff_off}, {eff_off + width}) outside [0, {ro_info['abi_bytes']})"
            )
        return None

    info = name_map.get(region)
    if info is None:
        raise ElfAbiError(f"{sym}@0x{pc:x}: {op} accessed unknown region {region!r}")
    if is_store and info["access"] != "rw":
        raise ElfAbiError(
            f"{sym}@0x{pc:x}: {op} attempted write to read-only parameter {region!r}"
        )
    if eff_off < 0 or eff_off + width > info["abi_bytes"]:
        raise ElfAbiError(
            f"{sym}@0x{pc:x}: {op} OOB {'store' if is_store else 'load'} on {region!r}: "
            f"[{eff_off}, {eff_off + width}) outside [0, {info['abi_bytes']})"
        )
    return None


def verify_abi_bounds(
    insns: list[tuple[int, str, str, str]],
    arch: str,
    abi_spec: dict[str, Any],
    sym: str,
) -> None:
    """Verify every memory load/store across a straight-line assembly ELF stays within ABI bounds."""
    if not insns:
        raise ElfAbiError(f"{sym}: empty instruction list")
    if arch not in ("amd64", "arm64"):
        raise ElfAbiError(f"{sym}: unsupported arch {arch!r}")

    declared_frame, slot_map, name_map = _normalize_abi_spec(abi_spec, arch)
    sp_reg = "SP" if arch == "amd64" else "RSP"
    ptrs: dict[str, tuple[str, int]] = {sp_reg: ("sp", 0)}
    frame_active = 0
    saved_fp = 0
    pending_r20_frame: int | None = None
    arm64_stp_saved = False

    for pc, raw_hex, op, operands in insns:
        if op in ("RET", "VZEROUPPER", "NOP"):
            continue
        ops = _split_ops(operands) if operands else []

        if arch == "amd64":
            # Track Go frame-pointer save/restore and local stack frame allocation.
            if op == "PUSHQ" and ops == ["BP"]:
                saved_fp += 8
                continue
            if op == "POPQ" and ops == ["BP"]:
                saved_fp -= 8
                if saved_fp < 0:
                    raise ElfAbiError(f"{sym}@0x{pc:x}: POPQ BP underflowed saved frame pointer")
                continue
            if op == "MOVQ" and ops == ["SP", "BP"]:
                continue
            if op == "SUBQ" and len(ops) == 2 and ops[1] == "SP" and ops[0].startswith("$"):
                imm = int(ops[0][1:], 0)
                frame_active += imm
                if frame_active > declared_frame:
                    raise ElfAbiError(
                        f"{sym}@0x{pc:x}: SUBQ frame {frame_active} exceeds declared {declared_frame}"
                    )
                continue
            if op == "ADDQ" and len(ops) == 2 and ops[1] == "SP" and ops[0].startswith("$"):
                imm = int(ops[0][1:], 0)
                frame_active -= imm
                if frame_active < 0:
                    raise ElfAbiError(f"{sym}@0x{pc:x}: ADDQ underflowed local frame ({frame_active})")
                continue

            # Track pointer arithmetic.
            if op == "ADDQ" and len(ops) == 2 and ops[0].startswith("$") and ops[1] in ptrs:
                base, boff = ptrs[ops[1]]
                ptrs[ops[1]] = (base, boff + int(ops[0][1:], 0))
                continue
            if op == "LEAQ" and len(ops) == 2:
                m0 = _parse_mem(ops[0])
                if m0 is not None and m0[1] in ptrs:
                    base, boff = ptrs[m0[1]]
                    ptrs[ops[1]] = (base, boff + m0[0])
                    continue
                if _RIP_MEM_RE.match(ops[0]) or _ABS_HEX_RE.match(ops[0]) or ops[0].endswith("(SB)"):
                    ptrs[ops[1]] = ("rodata", 0)
                    continue
            if op == "MOVQ" and len(ops) == 2 and _parse_mem(ops[0]) is None and _parse_mem(ops[1]) is None:
                if ops[0] in ptrs:
                    ptrs[ops[1]] = ptrs[ops[0]]
                else:
                    ptrs.pop(ops[1], None)
                continue

            # RIP-relative or absolute rodata loads (e.g., VPBROADCASTW 0x22c32, Y12).
            # Invalidate any tracked GPR pointer clobbered by loading a scalar from .rodata.
            if len(ops) >= 2 and (_RIP_MEM_RE.match(ops[0]) or _ABS_HEX_RE.match(ops[0])):
                if ops[-1] in ptrs:
                    ptrs.pop(ops[-1], None)
                continue

            # Inspect all memory operands.
            m0 = _parse_mem(ops[0]) if len(ops) >= 1 else None
            m1 = _parse_mem(ops[1]) if len(ops) >= 2 else None
            m2 = _parse_mem(ops[2]) if len(ops) >= 3 else None

            if m0 is not None:
                if m0[1] not in ptrs:
                    raise ElfAbiError(f"{sym}@0x{pc:x}: {op} load from untracked base reg {m0[1]!r} ({operands})")
                region, boff = ptrs[m0[1]]
                other = ops[-1] if len(ops) >= 2 else ""
                width = _amd64_mem_width(op, other, raw_hex=raw_hex)
                arg_info = _check_region_access(
                    region, boff + m0[0], width, False,
                    frame_active, frame_active + saved_fp, frame_active,
                    slot_map, name_map, arch, sym, pc, op,
                )
                if op == "MOVQ" and len(ops) == 2 and arg_info is not None and arg_info["kind"] == "ptr":
                    ptrs[ops[1]] = (arg_info["name"], 0)
                elif op in ("MOVQ", "MOVL", "MOVWLZX", "MOVWLSX", "MOVWQSX", "MOVSX", "MOVZX") and len(ops) == 2:
                    ptrs.pop(ops[1], None)
                elif op == "MULQ":
                    ptrs.pop("AX", None)
                    ptrs.pop("DX", None)
            elif m1 is not None and len(ops) == 2:
                if m1[1] not in ptrs:
                    raise ElfAbiError(f"{sym}@0x{pc:x}: {op} store to untracked base reg {m1[1]!r} ({operands})")
                region, boff = ptrs[m1[1]]
                width = _amd64_mem_width(op, ops[0], raw_hex=raw_hex)
                _check_region_access(
                    region, boff + m1[0], width, True,
                    frame_active, frame_active + saved_fp, frame_active,
                    slot_map, name_map, arch, sym, pc, op,
                )
            elif m1 is not None or m2 is not None:
                raise ElfAbiError(f"{sym}@0x{pc:x}: unexpected memory operand position in {op} {operands}")
            elif op == "MULQ":
                ptrs.pop("AX", None)
                ptrs.pop("DX", None)
            elif op == "POPQ" and len(ops) == 1:
                ptrs.pop(ops[0], None)
            elif len(ops) >= 1 and ops[-1] in ptrs and op not in ("CMPQ", "CMPL", "CMPW", "CMPB", "TESTQ", "TESTL", "TESTW", "TESTB"):
                # Fail closed: any unhandled instruction writing to a tracked GP pointer register invalidates it.
                ptrs.pop(ops[-1], None)

        else:  # arm64
            # Prologue/epilogue stack frame push/pop of LR/FP.
            if op == "MOVD.W" and len(ops) == 2 and ops[0] == "R30":
                m1 = _parse_mem(ops[1])
                if m1 is not None and m1[1] == "RSP" and m1[0] < 0:
                    frame_active += -m1[0]
                    if frame_active > declared_frame:
                        raise ElfAbiError(
                            f"{sym}@0x{pc:x}: MOVD.W frame {frame_active} exceeds declared {declared_frame}"
                        )
                    continue
            if op == "MOVD.P" and len(ops) == 2 and ops[1] == "R30":
                m0 = _parse_mem(ops[0])
                if m0 is not None and m0[1] == "RSP" and m0[0] > 0:
                    frame_active -= m0[0]
                    if frame_active < 0:
                        raise ElfAbiError(f"{sym}@0x{pc:x}: MOVD.P underflowed local frame ({frame_active})")
                    continue
            # Go arm64 frame prologue: SUB $N, RSP, R20; STP (R29, R30), -8(R20); MOVD R20, RSP; SUB $8, RSP, R29.
            if op == "SUB" and len(ops) == 3 and ops[1] == "RSP" and ops[2] == "R20" and ops[0].startswith("$"):
                imm = int(ops[0][1:], 0)
                if pending_r20_frame is not None or imm <= 0:
                    raise ElfAbiError(f"{sym}@0x{pc:x}: invalid arm64 R20 frame setup ({operands})")
                pending_r20_frame = imm
                continue
            if op == "STP" and len(ops) == 2 and ops[0].replace(" ", "") == "(R29,R30)" and ops[1] == "-8(R20)":
                if pending_r20_frame is None:
                    raise ElfAbiError(f"{sym}@0x{pc:x}: STP (R29, R30), -8(R20) without prior SUB $N, RSP, R20")
                arm64_stp_saved = True
                continue
            if op == "MOVD" and ops == ["R20", "RSP"]:
                if pending_r20_frame is None:
                    raise ElfAbiError(f"{sym}@0x{pc:x}: MOVD R20, RSP without prior SUB $N, RSP, R20")
                frame_active += pending_r20_frame
                pending_r20_frame = None
                max_allowed = (declared_frame + 16) if (arm64_stp_saved and declared_frame > 0) else declared_frame
                if frame_active > max_allowed:
                    raise ElfAbiError(
                        f"{sym}@0x{pc:x}: arm64 frame {frame_active} exceeds declared {declared_frame}"
                    )
                continue
            if op == "SUB" and len(ops) == 3 and ops == ["$8", "RSP", "R29"] and arm64_stp_saved and frame_active > 0:
                continue
            if op == "ADD" and len(ops) == 3 and ops[1] == "RSP" and ops[2] == "R29" and ops[0].startswith("$"):
                imm = int(ops[0][1:], 0)
                if arm64_stp_saved and frame_active > 0 and imm == frame_active - 8:
                    continue
            if op == "SUB" and len(ops) == 3 and ops[1] == "RSP" and ops[2] == "RSP" and ops[0].startswith("$"):
                imm = int(ops[0][1:], 0)
                frame_active += imm
                if frame_active > declared_frame:
                    raise ElfAbiError(
                        f"{sym}@0x{pc:x}: SUB frame {frame_active} exceeds declared {declared_frame}"
                    )
                continue
            if op == "ADD" and len(ops) == 3 and ops[1] == "RSP" and ops[2] == "RSP" and ops[0].startswith("$"):
                imm = int(ops[0][1:], 0)
                frame_active -= imm
                if frame_active < 0:
                    raise ElfAbiError(f"{sym}@0x{pc:x}: ADD underflowed local frame ({frame_active})")
                if frame_active == 0:
                    arm64_stp_saved = False
                continue

            # Track ADRP/ADD .rodata & pointer arithmetic.
            if op == "ADRP" and len(ops) == 2:
                ptrs[ops[1]] = ("rodata", 0)
                continue
            if op == "ADD" and len(ops) == 3 and ops[0].startswith("$") and ops[1] in ptrs:
                base, boff = ptrs[ops[1]]
                ptrs[ops[2]] = (base, boff + int(ops[0][1:], 0))
                continue
            if op == "MOVD" and len(ops) == 2 and _parse_mem(ops[0]) is None and _parse_mem(ops[1]) is None:
                if ops[0] in ptrs:
                    ptrs[ops[1]] = ptrs[ops[0]]
                else:
                    ptrs.pop(ops[1], None)
                continue
            if op == "MOVK" and len(ops) == 2:
                ptrs.pop(ops[1], None)
                continue

            local_hi = (
                min(frame_active - 8, 8 + declared_frame)
                if (arm64_stp_saved and declared_frame > 0)
                else frame_active
            )

            # Memory instructions on arm64. Note: Go objdump prints VST2 as `VST2 (Rn), [Va, Vb]`
            # with memory first, whereas VST1 prints `VST1 [Va], (Rn)` with memory second.
            m0 = _parse_mem(ops[0]) if len(ops) >= 1 else None
            m1 = _parse_mem(ops[1]) if len(ops) >= 2 else None

            if op.startswith("VST") and (m0 is not None or m1 is not None):
                mem, vtok = (m0, ops[1]) if m0 is not None else (m1, ops[0])
                assert mem is not None
                if mem[1] not in ptrs:
                    raise ElfAbiError(f"{sym}@0x{pc:x}: {op} store to untracked base reg {mem[1]!r} ({operands})")
                region, boff = ptrs[mem[1]]
                width = _arm64_mem_width(op, vtok)
                eff_off = boff if op.endswith(".P") else boff + mem[0]
                _check_region_access(
                    region, eff_off, width, True,
                    frame_active, frame_active, local_hi,
                    slot_map, name_map, arch, sym, pc, op,
                )
                if op.endswith(".P"):
                    ptrs[mem[1]] = (region, boff + mem[0])
            elif m0 is not None:
                if m0[1] not in ptrs:
                    raise ElfAbiError(f"{sym}@0x{pc:x}: {op} load from untracked base reg {m0[1]!r} ({operands})")
                region, boff = ptrs[m0[1]]
                width = _arm64_mem_width(op, ops[1] if len(ops) >= 2 else "")
                # Post-increment (VLD1.P N(Rn)) reads at [boff, boff+width) then advances Rn by N.
                eff_off = boff if op.endswith(".P") else boff + m0[0]
                arg_info = _check_region_access(
                    region, eff_off, width, False,
                    frame_active, frame_active, local_hi,
                    slot_map, name_map, arch, sym, pc, op,
                )
                if op.endswith(".P"):
                    ptrs[m0[1]] = (region, boff + m0[0])
                if op == "MOVD" and len(ops) == 2 and arg_info is not None and arg_info["kind"] == "ptr":
                    ptrs[ops[1]] = (arg_info["name"], 0)
                elif op == "LDP" and len(ops) == 2:
                    pair = ops[1].strip().strip("()")
                    for dst_r in (r.strip() for r in pair.split(",")):
                        ptrs.pop(dst_r, None)
                elif len(ops) >= 2 and ops[-1] in ptrs:
                    ptrs.pop(ops[-1], None)
            elif m1 is not None:
                if m1[1] not in ptrs:
                    raise ElfAbiError(f"{sym}@0x{pc:x}: {op} store to untracked base reg {m1[1]!r} ({operands})")
                region, boff = ptrs[m1[1]]
                width = _arm64_mem_width(op, ops[0])
                eff_off = boff if op.endswith(".P") else boff + m1[0]
                _check_region_access(
                    region, eff_off, width, True,
                    frame_active, frame_active, local_hi,
                    slot_map, name_map, arch, sym, pc, op,
                )
                if op.endswith(".P"):
                    ptrs[m1[1]] = (region, boff + m1[0])
            elif len(ops) >= 2 and ops[-1] in ptrs and op not in ("CMP", "CMN", "TST", "CCMP", "CCMN"):
                # Fail closed: any unhandled instruction writing to a tracked GP pointer register invalidates it.
                ptrs.pop(ops[-1], None)

    if frame_active != 0 or saved_fp != 0 or pending_r20_frame is not None:
        raise ElfAbiError(
            f"{sym}: unbalanced local stack frame at RET "
            f"(frame={frame_active}, saved_fp={saved_fp}, pending_r20={pending_r20_frame})"
        )


def _run_self_tests() -> None:
    # 1. amd64 valid + tampered ELF byte + forbidden branch + OOB + RO write.
    amd64_bytes = {
        0x1000: bytes.fromhex("488b7c2408"),  # MOVQ 0x8(SP), DI
        0x1005: bytes.fromhex("488b742410"),  # MOVQ 0x10(SP), SI
        0x100A: bytes.fromhex("f30f6f06"),    # MOVDQU 0(SI), X0
        0x100E: bytes.fromhex("f30f7f07"),    # MOVDQU X0, 0(DI)
        0x1012: bytes.fromhex("c3"),          # RET
    }
    valid_insns = [
        (0x1000, "488b7c2408", "MOVQ", "0x8(SP), DI"),
        (0x1005, "488b742410", "MOVQ", "0x10(SP), SI"),
        (0x100A, "f30f6f06", "MOVDQU", "0(SI), X0"),
        (0x100E, "f30f7f07", "MOVDQU", "X0, 0(DI)"),
        (0x1012, "c3", "RET", ""),
    ]
    spec = {
        "stack_frame_bytes": 0,
        "args": [
            {"name": "dst", "slot_offset": 8, "kind": "ptr", "abi_bytes": 16, "access": "rw"},
            {"name": "src", "slot_offset": 16, "kind": "ptr", "abi_bytes": 16, "access": "ro"},
        ],
    }
    verify_raw_elf_bytes(lambda pc, n: amd64_bytes[pc][:n], valid_insns, "amd64", "test_ok")
    verify_abi_bounds(valid_insns, "amd64", spec, "test_ok")

    # Negative 1: tampered ELF byte.
    try:
        verify_raw_elf_bytes(
            lambda pc, n: b"\x90" * n if pc == 0x1012 else amd64_bytes[pc][:n],
            valid_insns, "amd64", "test_bad_byte",
        )
        raise AssertionError("expected ElfAbiError on tampered ELF byte")
    except ElfAbiError:
        pass

    # Negative 2: hidden branch opcode byte disguised as NOP.
    try:
        verify_raw_elf_bytes(lambda _pc, _n: bytes.fromhex("eb02"), [(0x2000, "eb02", "NOP", "")], "amd64", "test_jmp")
        raise AssertionError("expected ElfAbiError on hidden JMP opcode")
    except ElfAbiError:
        pass

    # Negative 3: 1-byte OOB read on src (offset 1 + 16 = 17 > 16).
    oob_insns = list(valid_insns)
    oob_insns[2] = (0x100A, "f30f6f06", "MOVDQU", "0x1(SI), X0")
    try:
        verify_abi_bounds(oob_insns, "amd64", spec, "test_oob")
        raise AssertionError("expected ElfAbiError on 1-byte OOB load")
    except ElfAbiError:
        pass

    # Negative 4: write to read-only input buffer.
    ro_insns = list(valid_insns)
    ro_insns[3] = (0x100E, "f30f7f07", "MOVDQU", "X0, 0(SI)")
    try:
        verify_abi_bounds(ro_insns, "amd64", spec, "test_ro_write")
        raise AssertionError("expected ElfAbiError on write to RO input")
    except ElfAbiError:
        pass

    # 2. arm64 valid post-increment + forbidden UDIV word + stack OOB.
    arm64_words = {
        0x2000: 0xF94007E0,  # MOVD 8(RSP), R0
        0x2004: 0x4C407000,  # VLD1.P 16(R0), [V0.B16]
        0x2008: 0xD65F03C0,  # RET
    }
    arm64_insns = [
        (0x2000, "f94007e0", "MOVD", "8(RSP), R0"),
        (0x2004, "4c407000", "VLD1.P", "16(R0), [V0.B16]"),
        (0x2008, "d65f03c0", "RET", ""),
    ]
    arm_spec = {
        "stack_frame_bytes": 0,
        "args": [{"name": "buf", "slot_offset": 8, "kind": "ptr", "abi_bytes": 16, "access": "rw"}],
    }
    verify_raw_elf_bytes(
        lambda pc, _n: arm64_words[pc].to_bytes(4, "little"), arm64_insns, "arm64", "test_arm_ok"
    )
    verify_abi_bounds(arm64_insns, "arm64", arm_spec, "test_arm_ok")

    # Negative 5: second post-increment read goes OOB [16, 32) > 16.
    arm_oob = [
        (0x2000, "f94007e0", "MOVD", "8(RSP), R0"),
        (0x2004, "4c407000", "VLD1.P", "16(R0), [V0.B16]"),
        (0x2008, "4c407000", "VLD1.P", "16(R0), [V1.B16]"),
        (0x200C, "d65f03c0", "RET", ""),
    ]
    try:
        verify_abi_bounds(arm_oob, "arm64", arm_spec, "test_arm_oob")
        raise AssertionError("expected ElfAbiError on arm64 post-increment OOB")
    except ElfAbiError:
        pass

    # Negative 6: hidden ARM64 UDIV machine word.
    udiv_word = 0x9AC10800  # UDIV X0, X0, X1
    try:
        verify_raw_elf_bytes(
            lambda _pc, _n: udiv_word.to_bytes(4, "little"),
            [(0x3000, f"{udiv_word:08x}", "NOP", "")],
            "arm64", "test_arm_udiv",
        )
        raise AssertionError("expected ElfAbiError on hidden ARM64 UDIV word")
    except ElfAbiError:
        pass

    print("elf_abi_check.py self-tests PASS (2 positive + 6 negative mutation tests)")


if __name__ == "__main__":
    _run_self_tests()
