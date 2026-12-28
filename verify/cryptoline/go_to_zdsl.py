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
import elf_abi_check  # noqa: E402
import phase2_scalar_specs  # noqa: E402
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
    "SI": "rsi", "ESI": "rsi", "SIL": "rsi",
    "DI": "rdi", "EDI": "rdi", "DIL": "rdi",
    "BP": "rbp", "EBP": "rbp", "BPL": "rbp",
    "SP": "rsp", "RSP": "rsp", "SPL": "rsp",
    "R8": "r8", "R8B": "r8", "R8W": "r8", "R8D": "r8",
    "R9": "r9", "R9B": "r9", "R9W": "r9", "R9D": "r9",
    "R10": "r10", "R10B": "r10", "R10W": "r10", "R10D": "r10",
    "R11": "r11", "R11B": "r11", "R11W": "r11", "R11D": "r11",
    "R12": "r12", "R12B": "r12", "R12W": "r12", "R12D": "r12",
    "R13": "r13", "R13B": "r13", "R13W": "r13", "R13D": "r13",
    "R14": "r14", "R14B": "r14", "R14W": "r14", "R14D": "r14",
    "R15": "r15", "R15B": "r15", "R15W": "r15", "R15D": "r15",
}

AMD64_ABI_REGS = ("rax", "rbx", "rcx", "rdi", "rsi", "r8", "r9", "r10", "r11")
ARM64_ABI_REGS = tuple(f"x{i}" for i in range(16))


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
class LeanClContract:
    proc_name: str
    params: tuple[tuple[str, str], ...]
    pre_ebexp: str
    pre_rbexp: str
    post_ebexp: str
    post_rbexp: str


def _split_cl_top_level(s: str, sep: str) -> list[str]:
    parts: list[str] = []
    depth_p = 0
    depth_b = 0
    start = 0
    i = 0
    n = len(s)
    k = len(sep)
    while i < n:
        ch = s[i]
        if ch == "(":
            depth_p += 1
        elif ch == ")":
            depth_p -= 1
        elif ch == "[":
            depth_b += 1
        elif ch == "]":
            depth_b -= 1
        elif depth_p == 0 and depth_b == 0 and s[i : i + k] == sep:
            parts.append(s[start:i].strip())
            i += k
            start = i
            continue
        i += 1
    parts.append(s[start:].strip())
    return parts


def _normalize_cl_expr(expr: str) -> str:
    s = " ".join(expr.split())
    s = s.replace("[ ", "[").replace(" ]", "]").replace(" ,", ",")
    return s


def parse_lean_cl_contracts(path: str | Path) -> dict[str, LeanClContract]:
    """Parse Lean-exported CryptoLine (.cl) procedures into exact contract tuples."""
    src = Path(path).read_text(encoding="utf-8")
    contracts: dict[str, LeanClContract] = {}
    lines = src.splitlines()
    i = 0
    n = len(lines)
    header_re = re.compile(r"^proc\s+([A-Za-z0-9_]+)\s*\(([^)]*)\)\s*=$")

    while i < n:
        s = lines[i].strip()
        i += 1
        if not s or s.startswith("(*"):
            continue
        m = header_re.match(s)
        if not m:
            continue
        proc_name = m.group(1)
        params_raw = m.group(2).strip()
        params: list[tuple[str, str]] = []
        if params_raw:
            for item in params_raw.split(","):
                toks = item.strip().split()
                if len(toks) != 2:
                    raise ValueError(f"{path}: malformed parameter {item!r} in proc {proc_name}")
                params.append((toks[0], toks[1]))

        blocks: list[str] = []
        state = "seek_pre"
        cur: list[str] = []
        while i < n:
            ln = lines[i].strip()
            if state == "body" and header_re.match(ln):
                raise ValueError(f"{path}: proc {proc_name} missing postcondition block")
            i += 1
            if not ln or ln.startswith("(*"):
                continue
            if state == "seek_pre":
                if ln != "{":
                    raise ValueError(f"{path}: expected '{{' starting pre block in {proc_name}, got {ln!r}")
                state = "pre"
                cur = []
            elif state == "pre":
                if ln == "}":
                    blocks.append(_normalize_cl_expr(" ".join(cur)))
                    state = "body"
                else:
                    cur.append(ln)
            elif state == "body":
                if ln == "{":
                    state = "post"
                    cur = []
            elif state == "post":
                if ln == "}":
                    blocks.append(_normalize_cl_expr(" ".join(cur)))
                    break
                cur.append(ln)

        if len(blocks) != 2:
            raise ValueError(f"{path}: incomplete pre/post blocks in proc {proc_name}")
        pre_parts = _split_cl_top_level(blocks[0], "&&")
        post_parts = _split_cl_top_level(blocks[1], "&&")
        if len(pre_parts) != 2 or len(post_parts) != 2:
            raise ValueError(f"{path}: expected 'ebexp && rbexp' in proc {proc_name}")
        if proc_name in contracts:
            raise ValueError(f"{path}: duplicate proc {proc_name}")
        contracts[proc_name] = LeanClContract(
            proc_name=proc_name,
            params=tuple(params),
            pre_ebexp=pre_parts[0],
            pre_rbexp=pre_parts[1],
            post_ebexp=post_parts[0],
            post_rbexp=post_parts[1],
        )

    if not contracts:
        raise ValueError(f"{path}: no CryptoLine procedures found")
    return contracts


def _alpha_rename_cl_expr(expr: str, renames: dict[str, str] | None) -> str:
    if not renames:
        return expr
    out = expr
    for old, new in renames.items():
        out = re.sub(rf"\b{re.escape(old)}\b", new, out)
    return out


@dataclass(frozen=True)
class KernelSig:
    proc_name: str
    params: tuple[tuple[str, str], ...]  # (cl_type, name)
    ret_type: str
    pre_rbexp: str
    post_ebexp: str
    post_rbexp: str
    post_epilogue: tuple[str, ...] = ()
    pre_prologue: tuple[str, ...] = ()
    abi_arg_vars: tuple[tuple[str, str], ...] | None = None
    lift_mode: str = "u64"  # "u64", "s64_barrett", or "u64_montmul"
    barrett_v1_bound: int = 0


def build_kernel_sig(
    contract: LeanClContract,
    *,
    ret_type: str,
    post_epilogue: tuple[str, ...] = (),
    pre_prologue: tuple[str, ...] = (),
    abi_arg_vars: tuple[tuple[str, str], ...] | None = None,
    lift_mode: str = "u64",
    barrett_v1_bound: int = 0,
    bridge_post_ebexp: str | None = None,
    post_var_renames: dict[str, str] | None = None,
) -> KernelSig:
    """Bind a Lean-exported .cl contract to minimal ABI and SMT-to-Singular bridge metadata."""
    if contract.pre_ebexp != "true":
        raise ValueError(f"{contract.proc_name}: unexpected non-true pre_ebexp {contract.pre_ebexp!r}")
    post_eb = _alpha_rename_cl_expr(contract.post_ebexp, post_var_renames)
    post_rb = _alpha_rename_cl_expr(contract.post_rbexp, post_var_renames)
    if bridge_post_ebexp is not None:
        if post_eb != "true":
            raise ValueError(
                f"{contract.proc_name}: bridge_post_ebexp may only strengthen bitwise procs with Lean ebexp=true"
            )
        post_eb = bridge_post_ebexp
    return KernelSig(
        proc_name=contract.proc_name,
        params=contract.params,
        ret_type=ret_type,
        pre_rbexp=contract.pre_rbexp,
        post_ebexp=post_eb,
        post_rbexp=post_rb,
        post_epilogue=post_epilogue,
        pre_prologue=pre_prologue,
        abi_arg_vars=abi_arg_vars,
        lift_mode=lift_mode,
        barrett_v1_bound=barrett_v1_bound,
    )


def _compress_bridge(contracts: dict[str, LeanClContract], proc: str, d: int, ret_ty: str) -> KernelSig:
    two_d = 1 << d
    two_d1 = 1 << (d + 1)
    wrap_lo = 6658 * two_d
    return build_kernel_sig(
        contracts[proc],
        ret_type=ret_ty,
        post_epilogue=(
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


def _decompress_bridge(contracts: dict[str, LeanClContract], proc: str, d: int) -> KernelSig:
    two_d = 1 << d
    half = 1 << (d - 1)
    return build_kernel_sig(
        contracts[proc],
        ret_type="uint16",
        post_epilogue=(
            "vpc y32@uint32 y;",
            "vpc post_r@uint32 r;",
            "mul post_p@uint32 y32 3329@uint32;",
            f"add post_num@uint32 post_p {half}@uint32;",
            f"mul post_lo@uint32 post_r {two_d}@uint32;",
            "assert true && post_lo <=u post_num;",
            "sub post_rem@uint32 post_num post_lo;",
        ),
    )


def _usehint_bridge(contracts: dict[str, LeanClContract], proc: str, gamma2: int) -> KernelSig:
    two_g2 = 2 * gamma2
    return build_kernel_sig(
        contracts[proc],
        ret_type="uint32",
        post_epilogue=(
            "vpc post_r64@sint64 r;",
            "vpc r64@sint64 a;",
            f"mul post_prod@sint64 post_r64 {two_g2}@sint64;",
            "sub post_raw@sint64 r64 post_prod;",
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


ROOT = Path(__file__).resolve().parents[2]
SCALAR_MVP_CL_PATH = ROOT / "spec" / "generated" / "scalar_mvp.cl"
PHASE2_SCALAR_CL_PATH = ROOT / "spec" / "generated" / "phase2_scalar.cl"


def _load_all_kernel_specs() -> dict[str, KernelSig]:
    mvp_contracts = parse_lean_cl_contracts(SCALAR_MVP_CL_PATH)
    phase2_contracts = parse_lean_cl_contracts(PHASE2_SCALAR_CL_PATH)

    specs: dict[str, KernelSig] = {
        "MontgomeryReduce": build_kernel_sig(
            mvp_contracts["montgomery_reduce"],
            ret_type="sint16",
            post_epilogue=(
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
        "BarrettReduce": build_kernel_sig(
            mvp_contracts["barrett_reduce"],
            ret_type="sint16",
            post_epilogue=(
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
        "MLKEMCanonicalize": build_kernel_sig(
            mvp_contracts["mlkem_canonicalize"],
            ret_type="uint16",
            post_epilogue=(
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
        "MLKEMPack12Pair": build_kernel_sig(
            mvp_contracts["mlkem_pack12_pair"],
            ret_type="uint32",
            post_epilogue=(
                "vpc a0@uint32 t0;",
                "vpc a1@uint32 t1;",
                "mul post_hi@uint32 a1 4096@uint32;",
                "add post_sum@uint32 a0 post_hi;",
                "assert true && r = post_sum;",
                "assume (r = a0 + a1 * 4096) && true;",
                "spl post_r_hi@uint20 post_r_lo@uint12 r 12;",
                "vpc r_lo32@uint32 post_r_lo;",
                "vpc r_hi32@uint32 post_r_hi;",
            ),
        ),
        "Compress1": _compress_bridge(mvp_contracts, "compress1", 1, "uint8"),
        "Decompress1": build_kernel_sig(
            mvp_contracts["decompress1"],
            ret_type="uint16",
            post_epilogue=(
                "vpc post_y16@uint16 y;",
                "mul post_exp@uint16 post_y16 1665@uint16;",
                "assert true && r = post_exp;",
                "assume (r = y * 1665) && true;",
            ),
        ),
        "Compress4": _compress_bridge(mvp_contracts, "compress4", 4, "uint8"),
        "Decompress4": _decompress_bridge(mvp_contracts, "decompress4", 4),
        "Compress5": _compress_bridge(mvp_contracts, "compress5", 5, "uint8"),
        "Decompress5": _decompress_bridge(mvp_contracts, "decompress5", 5),
        "Compress10": _compress_bridge(mvp_contracts, "compress10", 10, "uint16"),
        "Decompress10": _decompress_bridge(mvp_contracts, "decompress10", 10),
        "Compress11": _compress_bridge(mvp_contracts, "compress11", 11, "uint16"),
        "Decompress11": _decompress_bridge(mvp_contracts, "decompress11", 11),
        "MLDSAMontgomeryReduce": build_kernel_sig(
            mvp_contracts["mldsa_montgomery_reduce"],
            ret_type="sint32",
            post_epilogue=(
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
        "MLDSAReduce32": build_kernel_sig(
            mvp_contracts["mldsa_reduce32"],
            ret_type="sint32",
            post_epilogue=(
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
        "MLDSAFreeze": build_kernel_sig(
            mvp_contracts["mldsa_freeze"],
            ret_type="uint32",
            post_epilogue=(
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
        "MLDSAPower2RoundPacked": build_kernel_sig(
            mvp_contracts["mldsa_power2round_packed"],
            ret_type="uint64",
            post_epilogue=(
                "spl post_a1@uint32 post_a0_u@uint32 r 32;",
                "cast post_a0@sint32 post_a0_u;",
                "vpc br_a64@sint64 a;",
                "vpc post_a1_64@sint64 post_a1;",
                "vpc post_a0_64@sint64 post_a0;",
                "mul br_hi@sint64 post_a1_64 8192@sint64;",
                "add br_rec@sint64 br_hi post_a0_64;",
                "assert true && br_rec = br_a64;",
                "assume (post_a1_64 * 8192 + post_a0_64 = a) && true;",
            ),
        ),
        "MLDSADecompose95232Packed": build_kernel_sig(
            mvp_contracts["mldsa_decompose95232_packed"],
            ret_type="uint64",
            post_epilogue=(
                "spl post_r1@uint32 post_r0_u@uint32 r 32;",
                "cast post_r0@sint32 post_r0_u;",
                "vpc br_a64@sint64 a;",
                "vpc post_r1_64@sint64 post_r1;",
                "vpc post_r0_64@sint64 post_r0;",
                "mul br_hi@sint64 post_r1_64 190464@sint64;",
                "add br_rec@sint64 br_hi post_r0_64;",
                "sub br_diff@sint64 br_rec br_a64;",
                "assert true && or [br_diff = 0@sint64, br_diff = 8380417@sint64, br_diff = (-8380417)@sint64];",
                "assume eqmod (post_r1_64 * 190464 + post_r0_64) (a) (8380417) && true;",
            ),
        ),
        "MLDSADecompose261888Packed": build_kernel_sig(
            mvp_contracts["mldsa_decompose261888_packed"],
            ret_type="uint64",
            post_epilogue=(
                "spl post_r1@uint32 post_r0_u@uint32 r 32;",
                "cast post_r0@sint32 post_r0_u;",
                "vpc br_a64@sint64 a;",
                "vpc post_r1_64@sint64 post_r1;",
                "vpc post_r0_64@sint64 post_r0;",
                "mul br_hi@sint64 post_r1_64 523776@sint64;",
                "add br_rec@sint64 br_hi post_r0_64;",
                "sub br_diff@sint64 br_rec br_a64;",
                "assert true && or [br_diff = 0@sint64, br_diff = 8380417@sint64, br_diff = (-8380417)@sint64];",
                "assume eqmod (post_r1_64 * 523776 + post_r0_64) (a) (8380417) && true;",
            ),
        ),
        "MLDSAUseHint95232": _usehint_bridge(mvp_contracts, "mldsa_usehint95232", 95232),
        "MLDSAUseHint261888": _usehint_bridge(mvp_contracts, "mldsa_usehint261888", 261888),
    }

    phase2_specs = phase2_scalar_specs.build_phase2_specs(build_kernel_sig, phase2_contracts)
    specs.update(phase2_specs)

    all_lean_procs = set(mvp_contracts) | set(phase2_contracts)
    mapped_procs = [s.proc_name for s in specs.values()]
    if len(mapped_procs) != len(set(mapped_procs)):
        raise ValueError("duplicate Lean proc_name mapping in KERNEL_SPECS")
    if set(mapped_procs) != all_lean_procs:
        missing = sorted(all_lean_procs - set(mapped_procs))
        extra = sorted(set(mapped_procs) - all_lean_procs)
        raise ValueError(f"1:1 Lean .cl contract mismatch: missing={missing}, extra={extra}")
    return specs


KERNEL_SPECS: dict[str, KernelSig] = _load_all_kernel_specs()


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


def _s64(v: int) -> str:
    sv = v & 0xFFFFFFFFFFFFFFFF
    if sv >= (1 << 63):
        sv -= 1 << 64
    return f"({sv})@sint64" if sv < 0 else f"{sv}@sint64"


def _parse_movk_operand(tok: str, symbol: str) -> tuple[int, int]:
    cleaned = tok.replace(" ", "")
    m = re.match(r"^\$\(((?:0x[0-9a-fA-F]+|\d+))<<((?:0x[0-9a-fA-F]+|\d+))\)$", cleaned)
    if m:
        imm, shift = int(m.group(1), 0), int(m.group(2), 0)
    else:
        if "<<" in cleaned:
            raise ValueError(f"malformed MOVK shifted operand {tok!r} in {symbol}")
        imm, shift = _parse_int(tok), 0
    if shift not in (0, 16, 32, 48) or not (0 <= imm <= 0xFFFF):
        raise ValueError(f"out-of-range MOVK operand imm={imm:#x} shift={shift} ({tok!r}) in {symbol}")
    return imm, shift


NTT_P = phase2_scalar_specs.NTT_P


class _Lifter:
    def __init__(
        self,
        arch: str,
        symbol: str,
        declared: set[str],
        lift_mode: str = "u64",
        barrett_v1_bound: int = 0,
    ) -> None:
        self.arch = arch
        self.symbol = symbol
        self.lift_mode = lift_mode
        self.barrett_v1_bound = barrett_v1_bound
        self.tmp_id = 0
        self.declared: set[str] = set(declared)
        self.stmts: list[str] = []
        self.const_u64: dict[str, int] = {}
        self.const_raw_var: dict[str, str] = {}
        self.reg_ver: dict[str, int] = {}
        self.mull_cache: dict[tuple[tuple[str, int], tuple[str, int]], tuple[str, str]] = {}
        self.barrett_sars_seen = 0
        self.barrett_rcut_emitted = False
        self.mull_count = 0
        self.mm_hi1: str | None = None
        self.mm_lo1: str | None = None
        self.mm_hi_regs: set[str] = set()
        self.mm_lo_regs: set[str] = set()
        self.mm_rcut1_emitted = False
        self.mm_rcut2_emitted = False
        self.mm_br: str | None = None
        self.mm_cy: str | None = None

    def fresh(self, prefix: str = "t") -> str:
        self.tmp_id += 1
        return f"{prefix}_{self.tmp_id}"

    def decl(self, name: str, ty: str = "uint64") -> str:
        self.declared.add(name)
        return f"{name}@{ty}"

    def emit(self, stmt: str) -> None:
        self.stmts.append(f"  {stmt}")

    def _on_write_reg(
        self,
        dst: str,
        const_val: int | None = None,
        copy_from: str | None = None,
    ) -> None:
        self.reg_ver[dst] = self.reg_ver.get(dst, 0) + 1
        if copy_from is not None:
            if copy_from != dst:
                if copy_from in self.const_u64:
                    self.const_u64[dst] = self.const_u64[copy_from]
                else:
                    self.const_u64.pop(dst, None)
                if copy_from in self.const_raw_var:
                    self.const_raw_var[dst] = self.const_raw_var[copy_from]
                else:
                    self.const_raw_var.pop(dst, None)
                if copy_from in self.mm_hi_regs:
                    self.mm_hi_regs.add(dst)
                else:
                    self.mm_hi_regs.discard(dst)
                if copy_from in self.mm_lo_regs:
                    self.mm_lo_regs.add(dst)
                else:
                    self.mm_lo_regs.discard(dst)
            return
        if const_val is not None:
            self.const_u64[dst] = const_val & 0xFFFFFFFFFFFFFFFF
        else:
            self.const_u64.pop(dst, None)
            self.const_raw_var.pop(dst, None)
        self.mm_hi_regs.discard(dst)
        self.mm_lo_regs.discard(dst)

    def _maybe_emit_montmul_rcut1(self) -> None:
        if (
            self.lift_mode == "u64_montmul"
            and not self.mm_rcut1_emitted
            and self.mm_hi_regs
            and self.mm_lo_regs
        ):
            hi_reg = sorted(self.mm_hi_regs)[0]
            lo_reg = sorted(self.mm_lo_regs)[0]
            self.emit(f"rcut {hi_reg} <u {NTT_P}@uint64;")
            self.mull_cache.clear()
            self.emit(f"mov {self.decl('mm_lo', 'uint64')} {lo_reg};")
            self.mm_rcut1_emitted = True

    def _on_mull(
        self,
        hi: str,
        lo: str,
        lo_reg: str | None = None,
        hi_reg: str | None = None,
    ) -> None:
        self.mull_count += 1
        if self.lift_mode != "u64_montmul":
            return
        if self.mull_count == 1:
            self.mm_hi1 = hi
            self.mm_lo1 = lo
            if lo_reg is not None:
                self.mm_lo_regs.add(lo_reg)
            if hi_reg is not None:
                self.mm_hi_regs.add(hi_reg)
            self._maybe_emit_montmul_rcut1()
        elif self.mull_count == 3:
            if not self.mm_rcut1_emitted:
                raise ValueError(f"montmul rcut #1 missing before 3rd mull in {self.symbol}")
            self.emit(f"assert true && {lo} = mm_lo;")
            self.emit(f"assume {lo} = mm_lo && true;")
            preds: list[str] = []
            for r in sorted(self.mm_hi_regs):
                preds.append(f"{r} <u {NTT_P}@uint64")
            if hi_reg is not None and hi_reg not in self.mm_hi_regs:
                preds.append(f"{hi_reg} <u {NTT_P}@uint64")
            elif hi_reg is None:
                preds.append(f"{hi} <u {NTT_P}@uint64")
            for r, val in sorted(self.const_u64.items()):
                if val == NTT_P:
                    preds.append(f"{r} = {NTT_P}@uint64")
            self.emit(f"rcut and [{', '.join(preds)}];")
            self.mull_cache.clear()
            self.mm_rcut2_emitted = True

    def emit_wrap_arith(self, kind: str, dst: str, lhs: str, rhs: str, bits: int) -> None:
        """Emit carry/high-half wrapping add/sub/mul so cv never fails overflow safety."""
        ty = f"uint{bits}"
        res = self.fresh("w")
        if kind == "add":
            cf = self.fresh("cf")
            self.emit(f"adds {self.decl(cf, 'bit')} {self.decl(res, ty)} {lhs} {rhs};")
            if (
                bits == 64
                and self.lift_mode == "u64_montmul"
                and self.mm_rcut2_emitted
                and self.mm_br is not None
                and self.mm_cy is None
            ):
                self.mm_cy = cf
                self.emit(f"assert true && {self.mm_br} = {cf};")
                self.emit(f"assume {self.mm_br} = {cf} && true;")
        elif kind == "sub":
            bf = self.fresh("bf")
            self.emit(f"subb {self.decl(bf, 'bit')} {self.decl(res, ty)} {lhs} {rhs};")
            if (
                bits == 64
                and self.lift_mode == "u64_montmul"
                and self.mm_rcut2_emitted
                and self.mm_br is None
            ):
                self.mm_br = bf
        elif kind == "mul":
            hi = self.fresh("mh")
            self.emit(f"mull {self.decl(hi, ty)} {self.decl(res, ty)} {lhs} {rhs};")
            if bits == 64:
                self._on_mull(hi, res, lo_reg=dst if dst != res else None, hi_reg=None)
        else:
            raise ValueError(f"unsupported wrapping arithmetic op {kind}")
        if dst == res:
            return
        self.emit(f"mov {self.decl(dst, ty)} {res};")

    def emit_wrap_shl(self, dst: str, val: str, cnt: int, bits: int) -> None:
        """Emit overflow-safe wrapping left shift (val << cnt) mod 2^bits."""
        ty = f"uint{bits}"
        if cnt < 0 or cnt >= bits:
            raise ValueError(f"out-of-range shift count {cnt} for {bits}-bit shift in {self.symbol}")
        if cnt == 0:
            if dst != val:
                self.emit(f"mov {self.decl(dst, ty)} {val};")
            return
        keep = bits - cnt
        hi, lo, lo_w, res = self.fresh("slhi"), self.fresh("sllo"), self.fresh("slw"), self.fresh("sl")
        self.emit(f"spl {self.decl(hi, f'uint{cnt}')} {self.decl(lo, f'uint{keep}')} {val} {keep};")
        self.emit(f"vpc {self.decl(lo_w, ty)} {lo};")
        self.emit(f"shl {self.decl(res, ty)} {lo_w} {cnt};")
        if dst != res:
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

    def _s64_val(self, reg: str) -> str:
        if reg == "0@uint64":
            return "0@sint64"
        if reg in self.const_u64:
            return _s64(self.const_u64[reg])
        return reg

    def _emit_barrett_rcut(self, v1_reg: str) -> None:
        b = self.barrett_v1_bound
        preds = [f"(-{b})@sint64 <=s {v1_reg}", f"{v1_reg} <=s {b}@sint64"]
        for r, val in sorted(self.const_u64.items()):
            preds.append(f"{r} = {_s64(val)}")
        self.emit(f"rcut and [{', '.join(preds)}];")
        self.mull_cache.clear()
        self.barrett_rcut_emitted = True

    def _lift_amd64_s64(self, insn: Insn) -> None:
        """Non-overflowing signed 64-bit mode for 2-step Barrett reduction kernels (polka-friendly)."""
        op, ops = insn.op, insn.ops
        parts = [p.strip() for p in ops.split(",")] if ops else []
        if op == "MOVQ":
            dst = self._amd64_reg(parts[1])
            if parts[0].startswith("$"):
                iv = _parse_int(parts[0])
                self.emit(f"mov {self.decl(dst, 'sint64')} {_s64(iv)};")
                self._on_write_reg(dst, const_val=iv)
            else:
                src = self._amd64_reg(parts[0])
                self.emit(f"mov {self.decl(dst, 'sint64')} {self._s64_val(src)};")
                self._on_write_reg(dst, copy_from=src)
            return
        if op == "IMULQ":
            if len(parts) == 3:
                lhs = self._s64_val(self._amd64_reg(parts[1]))
                rhs = _s64(_parse_int(parts[0]))
                dst = self._amd64_reg(parts[2])
            elif len(parts) == 2:
                lhs = self._s64_val(self._amd64_reg(parts[1]))
                rhs = _s64(_parse_int(parts[0])) if parts[0].startswith("$") else self._s64_val(self._amd64_reg(parts[0]))
                dst = self._amd64_reg(parts[1])
            else:
                raise ValueError(f"unsupported s64 IMULQ arity: {ops} in {self.symbol}")
            self.emit(f"mul {self.decl(dst, 'sint64')} {lhs} {rhs};")
            self._on_write_reg(dst)
            return
        if op == "ADDQ":
            src = _s64(_parse_int(parts[0])) if parts[0].startswith("$") else self._s64_val(self._amd64_reg(parts[0]))
            dst = self._amd64_reg(parts[1])
            self.emit(f"add {self.decl(dst, 'sint64')} {self._s64_val(dst)} {src};")
            self._on_write_reg(dst)
            return
        if op == "SUBQ":
            src = _s64(_parse_int(parts[0])) if parts[0].startswith("$") else self._s64_val(self._amd64_reg(parts[0]))
            dst = self._amd64_reg(parts[1])
            self.emit(f"sub {self.decl(dst, 'sint64')} {self._s64_val(dst)} {src};")
            self._on_write_reg(dst)
            if self.barrett_sars_seen == 1 and not self.barrett_rcut_emitted:
                self._emit_barrett_rcut(dst)
            return
        if op == "SARQ":
            cnt = _parse_int(parts[0])
            dst = self._amd64_reg(parts[1])
            if cnt <= 0 or cnt >= 64:
                raise ValueError(f"unsupported s64 SARQ shift {cnt} in {self.symbol}")
            disc = self.fresh("disc")
            self.emit(f"sars {self.decl(dst, 'sint64')} {self.decl(disc, f'uint{cnt}')} {dst} {cnt};")
            self._on_write_reg(dst)
            self.barrett_sars_seen += 1
            return
        raise ValueError(f"unsupported s64 amd64 instruction {op} {ops} in {self.symbol}")

    def lift_amd64(self, insn: Insn) -> None:
        op = insn.op
        ops = insn.ops
        if op == "?":
            raise ValueError(f"unrecognized amd64 instruction '?' in {self.symbol}")
        if "morestack" in ops.lower():
            raise ValueError(f"forbidden runtime.morestack in {self.symbol}")
        if op in FORBIDDEN_OPS:
            raise ValueError(f"forbidden instruction {op} {ops} in {self.symbol}")
        if op in ("RET", "NOP"):
            return
        if self.lift_mode == "s64_barrett":
            self._lift_amd64_s64(insn)
            return

        parts = [p.strip() for p in ops.split(",")] if ops else []

        if op in ("MOVQ", "MOVL"):
            dst = self._amd64_reg(parts[1])
            if op == "MOVQ":
                if parts[0].startswith("$"):
                    iv = _parse_int(parts[0]) & 0xFFFFFFFFFFFFFFFF
                    self.emit(f"mov {self.decl(dst, 'uint64')} {iv}@uint64;")
                    self._on_write_reg(dst, const_val=iv)
                else:
                    src = self._amd64_reg(parts[0])
                    self.emit(f"mov {self.decl(dst, 'uint64')} {src};")
                    self._on_write_reg(dst, copy_from=src)
            else:
                v = self._amd64_val32(parts[0])
                self._amd64_store32(dst, v)
                cval = (_parse_int(parts[0]) & 0xFFFFFFFF) if parts[0].startswith("$") else None
                self._on_write_reg(dst, const_val=cval)
            return

        if op == "MOVSX":
            src = self._amd64_reg(parts[0])
            dst = self._amd64_reg(parts[1])
            has_66, has_rex_w, opcode = decode_amd64_prefixes(insn.hex_bytes)
            if opcode[:2] == b"\x0f\xbe":
                width = 8
            elif opcode[:2] == b"\x0f\xbf":
                width = 16
            else:
                raise ValueError(f"unexpected MOVSX opcode {insn.hex_bytes!r} in {self.symbol}")
            hi, lo, s = self.fresh(), self.fresh(), self.fresh()
            self.emit(f"spl {self.decl(hi, f'uint{64 - width}')} {self.decl(lo, f'uint{width}')} {src} {width};")
            self.emit(f"cast {self.decl(s, f'sint{width}')} {lo};")
            if has_rex_w:
                sext = self.fresh()
                self.emit(f"vpc {self.decl(sext, 'sint64')} {s};")
                self.emit(f"cast {self.decl(dst, 'uint64')} {sext};")
            elif has_66:
                raise ValueError(f"unsupported 16-bit destination MOVSX {insn.hex_bytes!r} in {self.symbol}")
            else:
                sext32, u32 = self.fresh(), self.fresh()
                self.emit(f"vpc {self.decl(sext32, 'sint32')} {s};")
                self.emit(f"cast {self.decl(u32, 'uint32')} {sext32};")
                self._amd64_store32(dst, u32)
            self._on_write_reg(dst)
            return

        if op == "MOVSXD":
            src = self._amd64_reg(parts[0])
            dst = self._amd64_reg(parts[1])
            hi, lo, s, sext = self.fresh(), self.fresh(), self.fresh(), self.fresh()
            self.emit(f"spl {self.decl(hi, 'uint32')} {self.decl(lo, 'uint32')} {src} 32;")
            self.emit(f"cast {self.decl(s, 'sint32')} {lo};")
            self.emit(f"vpc {self.decl(sext, 'sint64')} {s};")
            self.emit(f"cast {self.decl(dst, 'uint64')} {sext};")
            self._on_write_reg(dst)
            return

        if op == "MOVZX":
            src = self._amd64_reg(parts[0])
            dst = self._amd64_reg(parts[1])
            has_66, has_rex_w, opcode = decode_amd64_prefixes(insn.hex_bytes)
            if has_66 and not has_rex_w:
                raise ValueError(f"unsupported 16-bit destination MOVZX {insn.hex_bytes!r} in {self.symbol}")
            if opcode[:2] == b"\x0f\xb6":
                width = 8
            elif opcode[:2] == b"\x0f\xb7":
                width = 16
            else:
                raise ValueError(f"unexpected MOVZX opcode {insn.hex_bytes!r} in {self.symbol}")
            hi, lo = self.fresh(), self.fresh()
            self.emit(f"spl {self.decl(hi, f'uint{64 - width}')} {self.decl(lo, f'uint{width}')} {src} {width};")
            self.emit(f"vpc {self.decl(dst, 'uint64')} {lo};")
            self._on_write_reg(dst)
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
            self._on_write_reg(dst)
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
            self._on_write_reg(dst)
            return

        if op == "MULQ":
            if len(parts) != 1:
                raise ValueError(f"unsupported MULQ arity: {ops} in {self.symbol}")
            src = self._amd64_val64(parts[0])
            hi, lo = self.fresh("mh"), self.fresh("ml")
            self.emit(f"mull {self.decl(hi, 'uint64')} {self.decl(lo, 'uint64')} rax {src};")
            self.emit(f"mov {self.decl('rax', 'uint64')} {lo};")
            self.emit(f"mov {self.decl('rdx', 'uint64')} {hi};")
            self._on_write_reg("rax")
            self._on_write_reg("rdx")
            self._on_mull(hi, lo, lo_reg="rax", hi_reg="rdx")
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
            if bits == 32:
                res = self.fresh()
                self.emit_wrap_arith("mul", res, lhs, rhs, 32)
                self._amd64_store32(dst, res)
                self._on_write_reg(dst)
            else:
                hi, lo = self.fresh("mh"), self.fresh("ml")
                self.emit(f"mull {self.decl(hi, 'uint64')} {self.decl(lo, 'uint64')} {lhs} {rhs};")
                self.emit(f"mov {self.decl(dst, 'uint64')} {lo};")
                self._on_write_reg(dst)
                self._on_mull(hi, lo, lo_reg=dst, hi_reg=None)
            return

        if op in ("SHLW", "SHRW", "SARW"):
            cnt = _parse_int(parts[0])
            dst = self._amd64_reg(parts[1])
            if cnt < 0 or cnt >= 16:
                raise ValueError(f"unsupported 16-bit shift count {cnt} in {op} {ops} ({self.symbol})")
            dhi, dlo = self.fresh("hi"), self.fresh("lo")
            self.emit(f"spl {self.decl(dhi, 'uint48')} {self.decl(dlo, 'uint16')} {dst} 16;")
            res = self.fresh()
            if cnt == 0:
                self.emit(f"mov {self.decl(res, 'uint16')} {dlo};")
            elif op == "SHLW":
                self.emit_wrap_shl(res, dlo, cnt, 16)
            elif op == "SHRW":
                srlo = self.fresh("srlo")
                self.emit(f"shrs {self.decl(res, 'uint16')} {self.decl(srlo, f'uint{cnt}')} {dlo} {cnt};")
            else:
                sv, out_s, disc = self.fresh(), self.fresh(), self.fresh()
                self.emit(f"cast {self.decl(sv, 'sint16')} {dlo};")
                self.emit(f"sars {self.decl(out_s, 'sint16')} {self.decl(disc, f'uint{cnt}')} {sv} {cnt};")
                self.emit(f"cast {self.decl(res, 'uint16')} {out_s};")
            self.emit(f"join {self.decl(dst, 'uint64')} {dhi} {res};")
            self._on_write_reg(dst)
            return

        if op in ("SHLL", "SHRL", "SARL", "SHLQ", "SHRQ", "SARQ"):
            cnt = _parse_int(parts[0])
            dst = self._amd64_reg(parts[1])
            bits = 32 if op.endswith("L") else 64
            if cnt < 0 or cnt >= bits:
                raise ValueError(f"out-of-range {bits}-bit shift count {cnt} in {op} {ops} ({self.symbol})")
            val = self._amd64_val32(parts[1]) if bits == 32 else dst
            res = self.fresh()
            if cnt == 0:
                self.emit(f"mov {self.decl(res, f'uint{bits}')} {val};")
            elif op.startswith("SHL"):
                self.emit_wrap_shl(res, val, cnt, bits)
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
            self._on_write_reg(dst)
            return

        if op in ("NEGL", "NOTL", "DECL", "INCL"):
            dst = self._amd64_reg(parts[0])
            d = self._amd64_val32(parts[0])
            res = self.fresh()
            if op == "NEGL":
                self.emit_wrap_arith("sub", res, "0@uint32", d, 32)
            elif op == "NOTL":
                self.emit(f"not {self.decl(res, 'uint32')} {d};")
            elif op == "DECL":
                self.emit_wrap_arith("sub", res, d, "1@uint32", 32)
            else:
                self.emit_wrap_arith("add", res, d, "1@uint32", 32)
            self._amd64_store32(dst, res)
            self._on_write_reg(dst)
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
            self._on_write_reg(dst)
            return

        if op in ("LEAL", "LEAQ"):
            dst = self._amd64_reg(parts[1])
            expr = self._lift_lea_expr(parts[0], 32 if op == "LEAL" else 64)
            if op == "LEAL":
                self._amd64_store32(dst, expr)
            else:
                self.emit(f"mov {self.decl(dst, 'uint64')} {expr};")
            self._on_write_reg(dst)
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
            self._on_write_reg(dst)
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
                if cnt < 0 or cnt >= bits:
                    raise ValueError(f"out-of-range arm64 shifted-operand count {cnt} for {bits}-bit op in {self.symbol}")
                if bits == 32:
                    hi, lo = self.fresh(), self.fresh()
                    self.emit(f"spl {self.decl(hi, 'uint32')} {self.decl(lo, 'uint32')} {reg} 32;")
                    reg = lo
                out = self.fresh()
                if cnt == 0:
                    self.emit(f"mov {self.decl(out, f'uint{bits}')} {reg};")
                elif kind == "shl":
                    self.emit_wrap_shl(out, reg, cnt, bits)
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

    def _emit_arm64_mul64(self, rm_tok: str, rn_tok: str, dst_tok: str, want_hi: bool) -> None:
        rm = self._arm64_val(rm_tok, 64)
        rn = self._arm64_val(rn_tok, 64)
        dst = self._arm64_reg(dst_tok)
        a_key = (rm, self.reg_ver.get(rm, 0))
        b_key = (rn, self.reg_ver.get(rn, 0))
        cache_key = (a_key, b_key) if a_key <= b_key else (b_key, a_key)
        cached = self.mull_cache.get(cache_key)
        if cached is not None:
            hi, lo = cached
            chosen = hi if want_hi else lo
            self.emit(f"mov {self.decl(dst, 'uint64')} {chosen};")
            self._on_write_reg(dst)
            if self.lift_mode == "u64_montmul":
                if want_hi and hi == self.mm_hi1:
                    self.mm_hi_regs.add(dst)
                    self._maybe_emit_montmul_rcut1()
                elif not want_hi and lo == self.mm_lo1:
                    self.mm_lo_regs.add(dst)
                    self._maybe_emit_montmul_rcut1()
            return
        hi, lo = self.fresh("mh"), self.fresh("ml")
        self.emit(f"mull {self.decl(hi, 'uint64')} {self.decl(lo, 'uint64')} {rn} {rm};")
        self.mull_cache[cache_key] = (hi, lo)
        chosen = hi if want_hi else lo
        self.emit(f"mov {self.decl(dst, 'uint64')} {chosen};")
        self._on_write_reg(dst)
        self._on_mull(hi, lo, lo_reg=None if want_hi else dst, hi_reg=dst if want_hi else None)

    def _lift_arm64_s64(self, insn: Insn) -> None:
        """Non-overflowing signed 64-bit mode for 2-step Barrett reduction kernels (polka-friendly)."""
        op, ops = insn.op, insn.ops
        parts = [p.strip() for p in ops.split(",")] if ops else []
        if op == "MOVD":
            dst = self._arm64_reg(parts[1])
            if parts[0].startswith("$"):
                iv = _parse_int(parts[0])
                uval = iv & 0xFFFFFFFFFFFFFFFF
                kraw = self.fresh("kraw")
                self.emit(f"mov {self.decl(kraw, 'uint64')} {uval}@uint64;")
                self.emit(f"mov {self.decl(dst, 'sint64')} {_s64(iv)};")
                self._on_write_reg(dst, const_val=uval)
                self.const_raw_var[dst] = kraw
            elif parts[0].strip().upper() == "ZR":
                kraw = self.fresh("kraw")
                self.emit(f"mov {self.decl(kraw, 'uint64')} 0@uint64;")
                self.emit(f"mov {self.decl(dst, 'sint64')} 0@sint64;")
                self._on_write_reg(dst, const_val=0)
                self.const_raw_var[dst] = kraw
            else:
                src = self._arm64_reg(parts[0])
                self.emit(f"mov {self.decl(dst, 'sint64')} {src};")
                self._on_write_reg(dst, copy_from=src)
            return
        if op == "MOVK":
            imm, shift = _parse_movk_operand(parts[0], self.symbol)
            dst = self._arm64_reg(parts[1])
            if dst not in self.const_u64 or dst not in self.const_raw_var:
                raise ValueError(f"MOVK on non-constant register {dst} in s64 mode ({self.symbol})")
            clear_mask = ~(0xFFFF << shift) & 0xFFFFFFFFFFFFFFFF
            ins_val = (imm & 0xFFFF) << shift
            new_val = (self.const_u64[dst] & clear_mask) | ins_val
            k1, k2 = self.fresh("kraw"), self.fresh("kraw")
            self.emit(f"and {self.decl(k1, 'uint64')} {self.const_raw_var[dst]} {clear_mask}@uint64;")
            self.emit(f"or {self.decl(k2, 'uint64')} {k1} {ins_val}@uint64;")
            self.emit(f"assert true && {k2} = {new_val}@uint64;")
            self.emit(f"mov {self.decl(dst, 'sint64')} {_s64(new_val)};")
            self._on_write_reg(dst, const_val=new_val)
            self.const_raw_var[dst] = k2
            return
        if op in ("MUL", "ADD", "SUB"):
            cl_op = {"MUL": "mul", "ADD": "add", "SUB": "sub"}[op]
            rhs_tok = parts[0]
            lhs_tok = parts[1]
            dst = self._arm64_reg(parts[2] if len(parts) == 3 else parts[1])
            rhs = _s64(_parse_int(rhs_tok)) if rhs_tok.startswith("$") else self._s64_val(self._arm64_reg(rhs_tok))
            lhs = _s64(_parse_int(lhs_tok)) if lhs_tok.startswith("$") else self._s64_val(self._arm64_reg(lhs_tok))
            if cl_op == "mul" and "@" in lhs and "@" not in rhs:
                lhs, rhs = rhs, lhs
            self.emit(f"{cl_op} {self.decl(dst, 'sint64')} {lhs} {rhs};")
            self._on_write_reg(dst)
            if op == "SUB" and self.barrett_sars_seen == 1 and not self.barrett_rcut_emitted:
                self._emit_barrett_rcut(dst)
            return
        if op == "ASR":
            cnt = _parse_int(parts[0])
            rn = self._arm64_reg(parts[1])
            dst = self._arm64_reg(parts[2])
            if cnt <= 0 or cnt >= 64:
                raise ValueError(f"unsupported s64 ASR shift {cnt} in {self.symbol}")
            disc = self.fresh("disc")
            self.emit(f"sars {self.decl(dst, 'sint64')} {self.decl(disc, f'uint{cnt}')} {rn} {cnt};")
            self._on_write_reg(dst)
            self.barrett_sars_seen += 1
            return
        if op in ("MSUB", "MADD"):
            rm = self._s64_val(self._arm64_reg(parts[0]))
            ra = self._s64_val(self._arm64_reg(parts[1]))
            rn = self._s64_val(self._arm64_reg(parts[2]))
            dst = self._arm64_reg(parts[3])
            prod = self.fresh("p")
            ml, mr = (rm, rn) if ("@" in rn and "@" not in rm) else (rn, rm)
            self.emit(f"mul {self.decl(prod, 'sint64')} {ml} {mr};")
            comb = "sub" if op == "MSUB" else "add"
            self.emit(f"{comb} {self.decl(dst, 'sint64')} {ra} {prod};")
            self._on_write_reg(dst)
            if op == "MSUB" and self.barrett_sars_seen == 1 and not self.barrett_rcut_emitted:
                self._emit_barrett_rcut(dst)
            return
        raise ValueError(f"unsupported s64 arm64 instruction {op} {ops} in {self.symbol}")

    def lift_arm64(self, insn: Insn) -> None:
        op = insn.op
        ops = insn.ops
        if op == "?":
            raise ValueError(f"unrecognized arm64 instruction '?' in {self.symbol}")
        if "morestack" in ops.lower():
            raise ValueError(f"forbidden runtime.morestack in {self.symbol}")
        if op in FORBIDDEN_OPS:
            raise ValueError(f"forbidden instruction {op} {ops} in {self.symbol}")
        if op in ("RET", "NOP"):
            return
        if self.lift_mode == "s64_barrett":
            self._lift_arm64_s64(insn)
            return

        parts = [p.strip() for p in ops.split(",")] if ops else []

        if op == "MOVD":
            dst = self._arm64_reg(parts[1])
            t0 = parts[0].strip()
            if t0.startswith("$"):
                uval = _parse_int(t0) & 0xFFFFFFFFFFFFFFFF
                self.emit(f"mov {self.decl(dst, 'uint64')} {uval}@uint64;")
                self._on_write_reg(dst, const_val=uval)
            elif t0.upper() == "ZR":
                self.emit(f"mov {self.decl(dst, 'uint64')} 0@uint64;")
                self._on_write_reg(dst, const_val=0)
            elif any(sym in t0 for sym in ("<<", ">>", "->")):
                src = self._arm64_val(t0, 64)
                self.emit(f"mov {self.decl(dst, 'uint64')} {src};")
                self._on_write_reg(dst)
            else:
                src = self._arm64_reg(t0)
                self.emit(f"mov {self.decl(dst, 'uint64')} {src};")
                self._on_write_reg(dst, copy_from=src)
            return

        if op == "MOVW":
            src = self._arm64_val(parts[0], 32)
            dst = self._arm64_reg(parts[1])
            self.emit(f"vpc {self.decl(dst, 'uint64')} {src};")
            cval = (_parse_int(parts[0]) & 0xFFFFFFFF) if parts[0].strip().startswith("$") else None
            self._on_write_reg(dst, const_val=cval)
            return

        if op == "MOVK":
            imm, shift = _parse_movk_operand(parts[0], self.symbol)
            dst = self._arm64_reg(parts[1])
            clear_mask = ~(0xFFFF << shift) & 0xFFFFFFFFFFFFFFFF
            ins_val = (imm & 0xFFFF) << shift
            self.emit(f"and {self.decl(dst, 'uint64')} {dst} {clear_mask}@uint64;")
            self.emit(f"or {self.decl(dst, 'uint64')} {dst} {ins_val}@uint64;")
            if dst in self.const_u64:
                new_val = (self.const_u64[dst] & clear_mask) | ins_val
                self.emit(f"assert true && {dst} = {new_val}@uint64;")
                self.emit(f"mov {self.decl(dst, 'uint64')} {new_val}@uint64;")
                self._on_write_reg(dst, const_val=new_val)
            else:
                self._on_write_reg(dst)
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
            self._on_write_reg(dst)
            return

        if op == "UMULH":
            if len(parts) != 3:
                raise ValueError(f"unsupported UMULH arity: {ops} in {self.symbol}")
            self._emit_arm64_mul64(parts[0], parts[1], parts[2], want_hi=True)
            return

        if op == "MUL":
            if len(parts) == 3:
                self._emit_arm64_mul64(parts[0], parts[1], parts[2], want_hi=False)
            elif len(parts) == 2:
                self._emit_arm64_mul64(parts[0], parts[1], parts[1], want_hi=False)
            else:
                raise ValueError(f"unsupported MUL arity: {ops} in {self.symbol}")
            return

        if op in ("ADD", "SUB", "AND", "ORR", "EOR", "ADDW", "SUBW", "ANDW", "ORRW", "EORW", "MULW"):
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
            self._on_write_reg(dst)
            return

        if op in ("BIC", "BICW", "EON", "EONW"):
            bits = 32 if op.endswith("W") else 64
            cl_op = "and" if op.startswith("BIC") else "xor"
            rhs = self._arm64_val(parts[0], bits)
            lhs = self._arm64_val(parts[1], bits)
            dst = self._arm64_reg(parts[2])
            inv = self.fresh()
            self.emit(f"not {self.decl(inv, f'uint{bits}')} {rhs};")
            if bits == 32:
                res = self.fresh()
                self.emit(f"{cl_op} {self.decl(res, 'uint32')} {lhs} {inv};")
                self.emit(f"vpc {self.decl(dst, 'uint64')} {res};")
            else:
                self.emit(f"{cl_op} {self.decl(dst, 'uint64')} {lhs} {inv};")
            self._on_write_reg(dst)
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
            self._on_write_reg(dst)
            return

        if op in ("EXTR", "EXTRW"):
            bits = 32 if op == "EXTRW" else 64
            lsb = _parse_int(parts[0])
            rm = self._arm64_val(parts[1], bits)
            rn = self._arm64_val(parts[2], bits)
            dst = self._arm64_reg(parts[3])
            if lsb < 0 or lsb >= bits:
                raise ValueError(f"invalid {op} shift {lsb} in {self.symbol}")
            res = self.fresh("ext")
            if lsb == 0:
                self.emit(f"mov {self.decl(res, f'uint{bits}')} {rm};")
            else:
                hi_rm, lo_rm = self.fresh("ehm"), self.fresh("elm")
                hi_rn, lo_rn = self.fresh("ehn"), self.fresh("eln")
                self.emit(f"spl {self.decl(hi_rm, f'uint{bits - lsb}')} {self.decl(lo_rm, f'uint{lsb}')} {rm} {lsb};")
                self.emit(f"spl {self.decl(hi_rn, f'uint{bits - lsb}')} {self.decl(lo_rn, f'uint{lsb}')} {rn} {lsb};")
                self.emit(f"join {self.decl(res, f'uint{bits}')} {lo_rn} {hi_rm};")
            if bits == 32:
                self.emit(f"vpc {self.decl(dst, 'uint64')} {res};")
            else:
                self.emit(f"mov {self.decl(dst, 'uint64')} {res};")
            self._on_write_reg(dst)
            return

        if op in ("LSL", "LSR", "ASR", "LSLW", "LSRW", "ASRW"):
            bits = 32 if op.endswith("W") else 64
            cnt = _parse_int(parts[0])
            if cnt < 0 or cnt >= bits:
                raise ValueError(f"out-of-range {bits}-bit shift count {cnt} in {op} {ops} ({self.symbol})")
            src = self._arm64_val(parts[1], bits)
            dst = self._arm64_reg(parts[2])
            res = self.fresh()
            if cnt == 0:
                self.emit(f"mov {self.decl(res, f'uint{bits}')} {src};")
            elif op.startswith("LSL"):
                self.emit_wrap_shl(res, src, cnt, bits)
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
            self._on_write_reg(dst)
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
            self._on_write_reg(dst)
            return

        if op == "SBFX":
            lsb = _parse_int(parts[0])
            rn = self._arm64_val(parts[1], 64)
            width = _parse_int(parts[2])
            dst = self._arm64_reg(parts[3])
            if lsb < 0 or width <= 0 or width >= 64 or lsb + width > 64:
                raise ValueError(f"out-of-range SBFX lsb={lsb} width={width} in {self.symbol}")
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
            self._on_write_reg(dst)
            return

        if op == "UBFX":
            lsb = _parse_int(parts[0])
            rn = self._arm64_val(parts[1], 64)
            width = _parse_int(parts[2])
            dst = self._arm64_reg(parts[3])
            if lsb < 0 or width <= 0 or width >= 64 or lsb + width > 64:
                raise ValueError(f"out-of-range UBFX lsb={lsb} width={width} in {self.symbol}")
            sh = self.fresh()
            if lsb > 0:
                lo = self.fresh("srlo")
                self.emit(f"shrs {self.decl(sh, 'uint64')} {self.decl(lo, f'uint{lsb}')} {rn} {lsb};")
            else:
                self.emit(f"mov {self.decl(sh, 'uint64')} {rn};")
            mask = (1 << width) - 1
            self.emit(f"and {self.decl(dst, 'uint64')} {sh} {mask}@uint64;")
            self._on_write_reg(dst)
            return

        if op == "UBFIZ":
            lsb = _parse_int(parts[0])
            rn = self._arm64_val(parts[1], 64)
            width = _parse_int(parts[2])
            dst = self._arm64_reg(parts[3])
            if lsb < 0 or width <= 0 or width >= 64 or lsb + width > 64:
                raise ValueError(f"out-of-range UBFIZ lsb={lsb} width={width} in {self.symbol}")
            mask = (1 << width) - 1
            masked = self.fresh()
            self.emit(f"and {self.decl(masked, 'uint64')} {rn} {mask}@uint64;")
            self.emit_wrap_shl(dst, masked, lsb, 64)
            self._on_write_reg(dst)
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
            self._on_write_reg(dst)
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
            self._on_write_reg(dst)
            return

        raise ValueError(f"unsupported arm64 instruction {op} {ops} in {self.symbol}")


def _short_name(symbol: str) -> str:
    s = symbol.rsplit(".", 1)[-1]
    if s == "abi0":
        s = symbol.rsplit(".", 2)[-2]
    return s


def emit_zdsl(
    symbol: str,
    arch: str,
    insns: list[Insn],
    elf_path: str | Path | None = None,
    spec_name: str | None = None,
) -> str:
    if arch not in ("amd64", "arm64"):
        raise ValueError(f"unsupported arch {arch!r}")
    if not insns:
        raise ValueError(f"empty instruction list for {symbol}")
    short = spec_name if spec_name is not None else _short_name(symbol)
    if short in simd_lifter.TIER_C_SIMD_SYMS:
        if elf_path is None:
            raise ValueError(f"Tier C SIMD kernel {symbol} requires --elf <path> for RODATA extraction")
        elf = simd_lifter.Elf64Image(elf_path)
        if arch == "amd64":
            return simd_lifter.lift_simd_amd64(elf, symbol, insns)
        return simd_lifter.lift_simd_arm64(elf, symbol, insns)

    if elf_path is not None:
        elf = simd_lifter.Elf64Image(elf_path)
        raw_tuples = [(ins.pc, ins.raw_hex, ins.op, ins.ops) for ins in insns]
        elf_abi_check.verify_raw_elf_bytes(elf.read_vaddr, raw_tuples, arch, symbol)

    spec = KERNEL_SPECS.get(short)
    if spec is None:
        raise ValueError(f"no CryptoLine specification registered for kernel {symbol!r} (spec {short!r})")

    lifter = _Lifter(
        arch,
        symbol,
        {name for _, name in spec.params},
        lift_mode=spec.lift_mode,
        barrett_v1_bound=spec.barrett_v1_bound,
    )
    abi_regs = AMD64_ABI_REGS if arch == "amd64" else ARM64_ABI_REGS
    abi_args = spec.abi_arg_vars if spec.abi_arg_vars is not None else spec.params
    if len(abi_args) > len(abi_regs):
        raise ValueError(f"kernel {symbol} has {len(abi_args)} args, exceeding {arch} ABIInternal register capacity ({len(abi_regs)})")

    for pre_stmt in spec.pre_prologue:
        lifter.emit(pre_stmt)

    for idx, (ty, pname) in enumerate(abi_args):
        reg = abi_regs[idx]
        if spec.lift_mode == "s64_barrett":
            if ty == "sint64":
                lifter.emit(f"mov {lifter.decl(reg, 'sint64')} {pname};")
            elif ty.startswith("sint"):
                lifter.emit(f"vpc {lifter.decl(reg, 'sint64')} {pname};")
            else:
                raise ValueError(f"s64_barrett mode requires signed input, got {ty} {pname}")
        elif ty.startswith("sint"):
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

    if insns[-1].op != "RET":
        raise ValueError(f"kernel {symbol} ({arch}) does not end with RET (got {insns[-1].op})")

    if spec.lift_mode == "s64_barrett" and not lifter.barrett_rcut_emitted:
        raise ValueError(f"s64_barrett kernel {symbol} ({arch}) missing 1st-step Barrett rcut")
    if spec.lift_mode == "u64_montmul" and not (
        lifter.mull_count == 3
        and lifter.mm_rcut1_emitted
        and lifter.mm_rcut2_emitted
        and lifter.mm_br is not None
        and lifter.mm_cy is not None
    ):
        raise ValueError(
            f"u64_montmul kernel {symbol} ({arch}) incomplete Montgomery lift "
            f"(mulls={lifter.mull_count}, rcut1={lifter.mm_rcut1_emitted}, rcut2={lifter.mm_rcut2_emitted}, "
            f"br={lifter.mm_br}, cy={lifter.mm_cy})"
        )

    ret_reg = abi_regs[0]
    ret_bits = int(spec.ret_type[4:])
    if spec.lift_mode == "s64_barrett":
        lifter.emit(f"vpc {lifter.decl('r', spec.ret_type)} {ret_reg};")
    elif ret_bits == 64:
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
    spec_name: str | None = None
    pos: list[str] = []
    i = 1
    while i < len(argv):
        if argv[i] == "--elf" and i + 1 < len(argv):
            elf_path = argv[i + 1]
            i += 2
        elif argv[i] == "--spec" and i + 1 < len(argv):
            spec_name = argv[i + 1]
            i += 2
        else:
            pos.append(argv[i])
            i += 1
    if len(pos) != 3:
        print("usage: go_to_zdsl.py [--elf <elf_path>] [--spec <spec_name>] <objdump.txt> <symbol> <arch>", file=sys.stderr)
        return 2
    dump_path, symbol, arch = pos
    text = Path(dump_path).read_text(encoding="utf-8")
    insns = parse_objdump_func(text, symbol)
    sys.stdout.write(emit_zdsl(symbol, arch, insns, elf_path=elf_path, spec_name=spec_name))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
