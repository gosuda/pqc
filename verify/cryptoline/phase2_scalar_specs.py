#!/usr/bin/env python3
"""Layer 3 CryptoLine ABI/bridge metadata for Phase 2 and Phase 3 SNTRUP scalar kernels.

Every mathematical contract (params, pre_rbexp, post_ebexp, post_rbexp) is loaded
directly from Lean-exported spec/generated/phase2_scalar.cl via go_to_zdsl.parse_lean_cl_contracts.
This module retains ONLY the minimal SMT-to-Singular bridge epilogues and ABI lift-mode
metadata required to discharge linked Linux/{amd64,arm64} ELF instructions in CryptoLine."""

from __future__ import annotations

import re
from typing import Any

NTT_P = 0x3FFFFFEE00000001
NTT_TWO_P = 0x7FFFFFDC00000002
NTT_FOUR_P = 0xFFFFFFB800000004
NTT_HALF_P = 0x1FFFFFF700000001


def _fq_freeze_bridge(build_sig: Any, contracts: dict[str, Any], proc: str, q: int, mult: int) -> Any:
    return build_sig(
        contracts[proc],
        ret_type="sint16",
        post_epilogue=(
            "vpc br_a64@sint64 a;",
            f"mul br_prod@sint64 br_a64 {mult}@sint64;",
            "add br_sum@sint64 br_prod 549755813888@sint64;",
            "sars br_qh@sint64 br_lo@uint40 br_sum 40;",
            f"mul br_tq@sint64 br_qh {q}@sint64;",
            "vpc br_r64@sint64 r;",
            "add br_chk@sint64 br_r64 br_tq;",
            "assert true && br_chk = br_a64;",
            f"assume (r + br_qh * {q} = a) && true;",
        ),
    )


def _hqc_barrett_bridge(build_sig: Any, contracts: dict[str, Any], proc: str, n: int, mult: int) -> Any:
    return build_sig(
        contracts[proc],
        ret_type="uint16",
        post_epilogue=(
            "vpc br_x64@uint64 x;",
            f"mul br_prod@uint64 br_x64 {mult}@uint64;",
            "spl br_qh@uint24 br_disc@uint40 br_prod 40;",
            "vpc br_qh64@uint64 br_qh;",
            f"mul br_qn@uint64 br_qh64 {n}@uint64;",
            "sub br_r64@uint64 br_x64 br_qn;",
            "vpc br_r32@uint32 br_r64;",
            f"subb br_b@bit br_diff@uint32 br_r32 {n}@uint32;",
            "cmov br_red@uint32 br_b br_r32 br_diff;",
            "vpc br_ru32@uint32 r;",
            f"assert true && and [br_ru32 = br_red, or [and [br_b = 0@bit, {n}@uint32 <=u br_r32, br_red = br_r32 - {n}@uint32], and [br_b = 1@bit, br_r32 <u {n}@uint32, br_red = br_r32]]];",
            f"assume eqmod (r) (br_r32) ({n}) && true;",
        ),
    )


def _hqc_gf_mul_epilogue() -> tuple[str, ...]:
    """Textbook GF(2)[x] / (x^8 + x^4 + x^3 + x + 1) oracle via cmov (matching Lean 4 hqcGFMulRef)."""
    stmts: list[str] = [
        "vpc ref_a@uint16 a;",
        "vpc ref_b@uint16 b;",
        "and ref_bt0@uint16 ref_b 1@uint16;",
        "seteq ref_c0@bit ref_bt0 1@uint16;",
        "cmov ref_p1@uint16 ref_c0 ref_a 0@uint16;",
    ]
    for i in range(1, 8):
        stmts.extend([
            f"shrs ref_bs{i}@uint16 ref_bd{i}@uint{i} ref_b {i};",
            f"and ref_bt{i}@uint16 ref_bs{i} 1@uint16;",
            f"seteq ref_c{i}@bit ref_bt{i} 1@uint16;",
            f"shl ref_as{i}@uint16 ref_a {i};",
            f"xor ref_px{i}@uint16 ref_p{i} ref_as{i};",
            f"cmov ref_p{i + 1}@uint16 ref_c{i} ref_px{i} ref_p{i};",
        ])
    cur = "ref_p8"
    for deg in range(14, 7, -1):
        poly_shifted = 0x011B << (deg - 8)
        nxt = "post_r8" if deg == 8 else f"ref_r{deg}"
        stmts.extend([
            f"shrs ref_hb{deg}@uint16 ref_hd{deg}@uint{deg} {cur} {deg};",
            f"seteq ref_rc{deg}@bit ref_hb{deg} 1@uint16;",
            f"xor ref_rx{deg}@uint16 {cur} {poly_shifted}@uint16;",
            f"cmov {nxt}@uint16 ref_rc{deg} ref_rx{deg} {cur};",
        ])
        cur = nxt
    stmts.extend([
        "spl rHi@uint8 ref_r@uint8 post_r8 8;",
        "assert true && and [rHi = 0@uint8, r = ref_r];",
        "assume r = ref_r && true;",
    ])
    return tuple(stmts)


def _sntrup_fq_reduce64_bridge(
    build_sig: Any, contracts: dict[str, Any], proc: str, v1_bound: int
) -> Any:
    return build_sig(
        contracts[proc],
        ret_type="sint16",
        lift_mode="s64_barrett",
        barrett_v1_bound=v1_bound,
    )


def _sntrup_ntt_mont_mul_bridge(build_sig: Any, contracts: dict[str, Any], proc: str) -> Any:
    return build_sig(
        contracts[proc],
        ret_type="uint64",
        post_epilogue=("mov res@uint64 r;",),
        lift_mode="u64_montmul",
    )


def _sntrup_r3_lincomb_bridge(
    build_sig: Any, contracts: dict[str, Any], proc: str, is_pos: bool
) -> Any:
    pre_prologue = (
        "not pre_ngp@uint64 gp;",
        "and pre_gm@uint64 gmRaw pre_ngp;",
        "not pre_nfp@uint64 fp;",
        "and pre_fm@uint64 fmRaw pre_nfp;",
        "not pre_nfp0@uint64 fp0;",
        "and pre_fm0@uint64 fm0Raw pre_nfp0;",
        "not pre_ngp0@uint64 gp0;",
        "and pre_gm0@uint64 gm0Raw pre_ngp0;",
    )
    abi_args = (
        ("uint64", "gp"),
        ("uint64", "pre_gm"),
        ("uint64", "fp"),
        ("uint64", "pre_fm"),
        ("uint64", "fp0"),
        ("uint64", "pre_fm0"),
        ("uint64", "gp0"),
        ("uint64", "pre_gm0"),
    )
    if is_pos:
        ref_cmp = "post_ref_pos"
        disj_stmt = "and disj@uint64 r post_ref_neg;"
        pos_spl = "spl post_pos_hi@uint63 post_pos_b@uint1 r 1;"
        neg_spl = "spl post_neg_hi@uint63 post_neg_b@uint1 post_ref_neg 1;"
    else:
        ref_cmp = "post_ref_neg"
        disj_stmt = "and disj@uint64 post_ref_pos r;"
        pos_spl = "spl post_pos_hi@uint63 post_pos_b@uint1 post_ref_pos 1;"
        neg_spl = "spl post_neg_hi@uint63 post_neg_b@uint1 r 1;"

    epilogue = (
        "and post_ap0@uint64 gp fp0;",
        "and post_ap1@uint64 pre_gm pre_fm0;",
        "or post_ap@uint64 post_ap0 post_ap1;",
        "and post_am0@uint64 pre_gm fp0;",
        "and post_am1@uint64 gp pre_fm0;",
        "or post_am@uint64 post_am0 post_am1;",
        "and post_bp0@uint64 fp pre_gm0;",
        "and post_bp1@uint64 pre_fm gp0;",
        "or post_bp@uint64 post_bp0 post_bp1;",
        "and post_bm0@uint64 pre_fm pre_gm0;",
        "and post_bm1@uint64 fp gp0;",
        "or post_bm@uint64 post_bm0 post_bm1;",
        "xor post_s0@uint64 post_ap post_bp;",
        "xor post_s1@uint64 post_am post_bm;",
        "not post_ns1@uint64 post_s1;",
        "and post_t0@uint64 post_s0 post_ns1;",
        "and post_t1@uint64 post_am post_bm;",
        "or post_ref_pos@uint64 post_t0 post_t1;",
        "not post_ns0@uint64 post_s0;",
        "and post_n0@uint64 post_s1 post_ns0;",
        "and post_n1@uint64 post_ap post_bp;",
        "or post_ref_neg@uint64 post_n0 post_n1;",
        "and aDisj@uint64 post_ap post_am;",
        "and bDisj@uint64 post_bp post_bm;",
        disj_stmt,
        pos_spl,
        neg_spl,
        "spl post_gp_hi@uint63 post_gp_b@uint1 gp 1;",
        "spl post_gm_hi@uint63 post_gm_b@uint1 pre_gm 1;",
        "spl post_fp_hi@uint63 post_fp_b@uint1 fp 1;",
        "spl post_fm_hi@uint63 post_fm_b@uint1 pre_fm 1;",
        "spl post_fp0_hi@uint63 post_fp0_b@uint1 fp0 1;",
        "spl post_fm0_hi@uint63 post_fm0_b@uint1 pre_fm0 1;",
        "spl post_gp0_hi@uint63 post_gp0_b@uint1 gp0 1;",
        "spl post_gm0_hi@uint63 post_gm0_b@uint1 pre_gm0 1;",
        "vpc post_gp_i@sint8 post_gp_b;",
        "vpc post_gm_i@sint8 post_gm_b;",
        "vpc post_fp_i@sint8 post_fp_b;",
        "vpc post_fm_i@sint8 post_fm_b;",
        "vpc post_fp0_i@sint8 post_fp0_b;",
        "vpc post_fm0_i@sint8 post_fm0_b;",
        "vpc post_gp0_i@sint8 post_gp0_b;",
        "vpc post_gm0_i@sint8 post_gm0_b;",
        "vpc post_pos_i@sint8 post_pos_b;",
        "vpc post_neg_i@sint8 post_neg_b;",
        "sub post_g_val@sint8 post_gp_i post_gm_i;",
        "sub post_f_val@sint8 post_fp_i post_fm_i;",
        "sub post_f0_val@sint8 post_fp0_i post_fm0_i;",
        "sub post_g0_val@sint8 post_gp0_i post_gm0_i;",
        "mul post_pgf0@sint8 post_g_val post_f0_val;",
        "mul post_pfg0@sint8 post_f_val post_g0_val;",
        "sub wantGF3@sint8 post_pgf0 post_pfg0;",
        "sub gotGF3@sint8 post_pos_i post_neg_i;",
        "add post_want_p3@sint8 wantGF3 3@sint8;",
        "sub post_want_m3@sint8 wantGF3 3@sint8;",
        f"assert true && and [r = {ref_cmp}, or [gotGF3 = wantGF3, gotGF3 = post_want_p3, gotGF3 = post_want_m3]];",
        "assume eqmod (gotGF3) (wantGF3) (3) && true;",
    )
    return build_sig(
        contracts[proc],
        ret_type="uint64",
        post_epilogue=epilogue,
        pre_prologue=pre_prologue,
        abi_arg_vars=abi_args,
    )


def _check_ntt_p_matches_lean(contracts: dict[str, Any]) -> None:
    canon = contracts["sntrup_ntt_canon"]
    m = re.search(r"eqmod\s*\([^)]+\)\s*\([^)]+\)\s*\((\d+)\)", canon.post_ebexp)
    if not m or int(m.group(1)) != NTT_P:
        raise ValueError(f"NTT_P mismatch against Lean phase2_scalar.cl sntrup_ntt_canon: {canon.post_ebexp!r}")


def build_phase2_specs(build_sig: Any, contracts: dict[str, Any]) -> dict[str, Any]:
    """Bind all 25 Lean-exported phase2_scalar.cl contracts to Go ABI and bridge metadata."""
    _check_ntt_p_matches_lean(contracts)
    return {
        "X448CarryStep": build_sig(
            contracts["x448_carry_step"],
            ret_type="uint64",
            post_epilogue=(
                "mov carryOut@uint64 r;",
                "adds post_cbit@bit post_sumlo@uint64 lo carryIn;",
                "vpc post_cbit64@uint64 post_cbit;",
                "add sumHi@uint64 hi post_cbit64;",
                "spl post_losh8@uint8 post_lo56@uint56 post_sumlo 56;",
                "vpc post_losh@uint64 post_losh8;",
                "vpc lo56_64@uint64 post_lo56;",
                "shl post_hish@uint64 sumHi 8;",
                "add post_exp@uint64 post_losh post_hish;",
                "assert true && carryOut = post_exp;",
                "assume carryOut = post_exp && true;",
            ),
        ),
        "F3Freeze": build_sig(
            contracts["f3_freeze"],
            ret_type="sint16",
            post_epilogue=(
                "vpc br_a32@sint32 a;",
                "mul br_prod@sint32 br_a32 43691@sint32;",
                "add br_sum@sint32 br_prod 65536@sint32;",
                "sars br_qh@sint32 br_lo@uint17 br_sum 17;",
                "mul br_q3@sint32 br_qh 3@sint32;",
                "vpc br_r32@sint32 r;",
                "add br_chk@sint32 br_r32 br_q3;",
                "assert true && br_chk = br_a32;",
                "assume (r + br_qh * 3 = a) && true;",
            ),
        ),
        "FqFreeze4591": _fq_freeze_bridge(build_sig, contracts, "fq_freeze_4591", 4591, 239492840),
        "FqFreeze7177": _fq_freeze_bridge(build_sig, contracts, "fq_freeze_7177", 7177, 153199335),
        "FqFreeze7879": _fq_freeze_bridge(build_sig, contracts, "fq_freeze_7879", 7879, 139549642),
        "DivStepInner": build_sig(
            contracts["divstep_inner"],
            ret_type="uint32",
            post_epilogue=(
                "spl post_swap1@uint1 post_lo31@uint31 r 31;",
                "spl post_mid@uint15 post_d16@uint16 post_lo31 16;",
                "vpc swap@uint32 post_swap1;",
                "vpc swapI@sint32 post_swap1;",
                "cast post_d16s@sint16 post_d16;",
                "vpc dNew@sint32 post_d16s;",
                "mul br_2s@sint32 2@sint32 swapI;",
                "sub br_sign@sint32 1@sint32 br_2s;",
                "mul br_ds@sint32 delta br_sign;",
                "add br_dexp@sint32 1@sint32 br_ds;",
                (
                    "assert true && and [dNew = br_dexp, post_mid = 0@uint15, "
                    "or [and [0@sint32 <s delta, or [g0 <s 0@sint16, 0@sint16 <s g0], swap = 1@uint32], "
                    "and [delta <=s 0@sint32, swap = 0@uint32], "
                    "and [g0 = 0@sint16, swap = 0@uint32]]];"
                ),
                "assume (dNew = 1 + delta * (1 - 2 * swapI)) && true;",
            ),
        ),
        "HQCGFMul": build_sig(
            contracts["hqc_gf_mul"],
            ret_type="uint8",
            post_epilogue=_hqc_gf_mul_epilogue(),
            bridge_post_ebexp="r = ref_r",
            post_var_renames={"r8": "post_r8"},
        ),
        "HQCBarrettReduce17669": _hqc_barrett_bridge(build_sig, contracts, "hqc_barrett_17669", 17669, 62228288),
        "HQCBarrettReduce35851": _hqc_barrett_bridge(build_sig, contracts, "hqc_barrett_35851", 35851, 30668924),
        "HQCBarrettReduce57637": _hqc_barrett_bridge(build_sig, contracts, "hqc_barrett_57637", 57637, 19076489),
        "HQCRMHadamardStep": build_sig(
            contracts["hqc_rm_hadamard_step"],
            ret_type="uint32",
            post_epilogue=(
                "spl post_su@uint16 post_du@uint16 r 16;",
                "cast s@sint16 post_su;",
                "cast d@sint16 post_du;",
                "add br_s@sint16 a b;",
                "sub br_d@sint16 a b;",
                "assert true && and [s = br_s, d = br_d];",
                "assume and [s = a + b, d = a - b] && true;",
            ),
        ),
        "HQCCTDupCheckStep": build_sig(
            contracts["hqc_ct_dup_check_step"],
            ret_type="uint32",
            post_epilogue=(
                "mov res@uint32 r;",
                "xor diff@uint32 cand existing;",
                "seteq br_eq@bit cand existing;",
                "cmov br_expected@uint32 br_eq 1@uint32 found;",
                "assert true && res = br_expected;",
                "assume res = br_expected && true;",
            ),
            bridge_post_ebexp="res = br_expected",
        ),
        "FrodoMAC4x8Lane": build_sig(
            contracts["frodo_mac_4x8_lane"],
            ret_type="uint16",
            post_epilogue=("mov s3@uint16 r;",),
        ),
        "SNTRUPFqReduce64_4591": _sntrup_fq_reduce64_bridge(
            build_sig, contracts, "sntrup_fq_reduce64_4591", 2319
        ),
        "SNTRUPFqReduce64_7177": _sntrup_fq_reduce64_bridge(
            build_sig, contracts, "sntrup_fq_reduce64_7177", 3613
        ),
        "SNTRUPFqReduce64_7879": _sntrup_fq_reduce64_bridge(
            build_sig, contracts, "sntrup_fq_reduce64_7879", 4024
        ),
        "SNTRUPNTTMontMul": _sntrup_ntt_mont_mul_bridge(
            build_sig, contracts, "sntrup_ntt_mont_mul"
        ),
        "SNTRUPNTTMontMul_4P_P": _sntrup_ntt_mont_mul_bridge(
            build_sig, contracts, "sntrup_ntt_mont_mul_4p_p"
        ),
        "SNTRUPNTTReduce2P": build_sig(
            contracts["sntrup_ntt_reduce2p"],
            ret_type="uint64",
            post_epilogue=(
                "mov res@uint64 r;",
                f"subb br_b@bit br_d@uint64 s {NTT_TWO_P}@uint64;",
                f"cmov br_adj@uint64 br_b {NTT_TWO_P}@uint64 0@uint64;",
                "adds br_cy@bit br_res@uint64 br_d br_adj;",
                f"assert true && and [res = br_res, br_b = br_cy, or [br_adj = 0@uint64, br_adj = {NTT_TWO_P}@uint64]];",
                "assume and [res = br_res, br_b = br_cy] && true;",
                f"assume eqmod (br_adj) (0) ({NTT_P}) && true;",
            ),
        ),
        "SNTRUPNTTSub2P": build_sig(
            contracts["sntrup_ntt_sub2p"],
            ret_type="uint64",
            post_epilogue=(
                "mov res@uint64 r;",
                "subb br_b@bit br_d@uint64 u v;",
                f"cmov br_adj@uint64 br_b {NTT_TWO_P}@uint64 0@uint64;",
                "adds br_cy@bit br_res@uint64 br_d br_adj;",
                f"assert true && and [res = br_res, br_b = br_cy, or [br_adj = 0@uint64, br_adj = {NTT_TWO_P}@uint64]];",
                "assume and [res = br_res, br_b = br_cy] && true;",
                f"assume eqmod (br_adj) (0) ({NTT_P}) && true;",
            ),
        ),
        "SNTRUPNTTCanon": build_sig(
            contracts["sntrup_ntt_canon"],
            ret_type="uint64",
            post_epilogue=(
                "mov res@uint64 r;",
                f"subb br_b@bit br_d@uint64 v {NTT_P}@uint64;",
                f"cmov br_adj@uint64 br_b {NTT_P}@uint64 0@uint64;",
                "adds br_cy@bit br_res@uint64 br_d br_adj;",
                f"assert true && and [res = br_res, br_b = br_cy, or [br_adj = 0@uint64, br_adj = {NTT_P}@uint64]];",
                "assume and [res = br_res, br_b = br_cy] && true;",
                f"assume eqmod (br_adj) (0) ({NTT_P}) && true;",
            ),
        ),
        "SNTRUPNTTFromI16": build_sig(
            contracts["sntrup_ntt_from_i16"],
            ret_type="uint64",
            post_epilogue=(
                "mov res@uint64 r;",
                "vpc br_v64@sint64 v;",
                f"add br_vplusp@sint64 br_v64 {NTT_P}@sint64;",
                "vpc br_rs@sint64 res;",
                "assert true && or [and [0@sint64 <=s br_v64, br_rs = br_v64], and [br_v64 <s 0@sint64, br_rs = br_vplusp]];",
                f"assume eqmod (br_rs) (br_v64) ({NTT_P}) && true;",
            ),
        ),
        "SNTRUPNTTToI64": build_sig(
            contracts["sntrup_ntt_to_i64"],
            ret_type="sint64",
            post_epilogue=(
                "mov res@sint64 r;",
                f"subb br_b0@bit br_d@uint64 x {NTT_P}@uint64;",
                f"cmov br_adj0@uint64 br_b0 {NTT_P}@uint64 0@uint64;",
                "adds br_cy0@bit br_xc@uint64 br_d br_adj0;",
                f"assert true && and [br_b0 = br_cy0, or [br_adj0 = 0@uint64, br_adj0 = {NTT_P}@uint64]];",
                "assume br_b0 = br_cy0 && true;",
                f"assume eqmod (br_adj0) (0) ({NTT_P}) && true;",
                f"subb br_b1@bit br_t@uint64 br_xc {NTT_HALF_P}@uint64;",
                f"cmov br_adj1@uint64 br_b1 0@uint64 {NTT_P}@uint64;",
                "vpc br_xcs@sint64 br_xc;",
                "vpc br_adj1s@sint64 br_adj1;",
                "sub br_exp@sint64 br_xcs br_adj1s;",
                f"assert true && and [res = br_exp, or [br_adj1s = 0@sint64, br_adj1s = {NTT_P}@sint64]];",
                "assume res = br_exp && true;",
                f"assume eqmod (br_adj1s) (0) ({NTT_P}) && true;",
            ),
        ),
        "SNTRUPR3LinCombPos": _sntrup_r3_lincomb_bridge(
            build_sig, contracts, "sntrup_r3_lincomb_pos", True
        ),
        "SNTRUPR3LinCombNeg": _sntrup_r3_lincomb_bridge(
            build_sig, contracts, "sntrup_r3_lincomb_neg", False
        ),
    }
