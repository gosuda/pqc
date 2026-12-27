#!/usr/bin/env python3
"""Layer 3 CryptoLine specifications for Phase 2 and Phase 3 SNTRUP scalar kernels
lifted directly from linked linux/{amd64,arm64} ELF binaries by go_to_zdsl.py.

Every precondition, algebraic postcondition (ebexp), and range postcondition (rbexp)
matches Layer 0 spec/generated/phase2_scalar.cl (and strengthens bitwise leaves with
bit-exact functional equivalence checks so no silent bit-lane mutation can pass)."""

from __future__ import annotations

from typing import Any

NTT_P = 0x3FFFFFEE00000001
NTT_TWO_P = 0x7FFFFFDC00000002
NTT_FOUR_P = 0xFFFFFFB800000004
NTT_HALF_P = 0x1FFFFFF700000001
NTT_HALF_P_MINUS_1 = NTT_HALF_P - 1


def _fq_freeze_spec(kernel_sig: Any, proc: str, q: int, mult: int, half: int) -> Any:
    return kernel_sig(
        proc,
        (("sint32", "a"),),
        "sint16",
        "and [(-33554432)@sint32 <=s a, a <=s 33554432@sint32]",
        f"eqmod (r) (a) ({q})",
        f"and [(-{half})@sint16 <=s r, r <=s {half}@sint16]",
        (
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


def _hqc_barrett_spec(kernel_sig: Any, proc: str, n: int, mult: int) -> Any:
    return kernel_sig(
        proc,
        (("uint32", "x"),),
        "uint16",
        "x <u 16777216@uint32",
        f"eqmod (r) (x) ({n})",
        f"r <u {n}@uint16",
        (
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
        nxt = f"ref_r{deg}"
        stmts.extend([
            f"shrs ref_hb{deg}@uint16 ref_hd{deg}@uint{deg} {cur} {deg};",
            f"seteq ref_rc{deg}@bit ref_hb{deg} 1@uint16;",
            f"xor ref_rx{deg}@uint16 {cur} {poly_shifted}@uint16;",
            f"cmov {nxt}@uint16 ref_rc{deg} ref_rx{deg} {cur};",
        ])
        cur = nxt
    stmts.extend([
        "spl ref_hi@uint8 ref_r@uint8 ref_r8 8;",
        "assert true && and [ref_hi = 0@uint8, r = ref_r];",
        "assume r = ref_r && true;",
    ])
    return tuple(stmts)


def _sntrup_fq_reduce64_spec(
    kernel_sig: Any, proc: str, q: int, half: int, bound: int, v1_bound: int
) -> Any:
    return kernel_sig(
        proc,
        (("sint64", "v"),),
        "sint16",
        f"and [(-{bound})@sint64 <=s v, v <=s {bound}@sint64]",
        f"eqmod (r) (v) ({q})",
        f"and [(-{half})@sint16 <=s r, r <=s {half}@sint16]",
        (),
        (),
        None,
        "s64_barrett",
        v1_bound,
    )


def _sntrup_ntt_mont_mul_spec(kernel_sig: Any, proc: str, a_bound: int, b_bound: int) -> Any:
    return kernel_sig(
        proc,
        (("uint64", "a"), ("uint64", "b")),
        "uint64",
        f"and [a <u {a_bound}@uint64, b <u {b_bound}@uint64]",
        f"eqmod (r * 18446744073709551616) (a * b) ({NTT_P})",
        f"and [1@uint64 <=u r, r <u {NTT_TWO_P}@uint64]",
        (),
        (),
        None,
        "u64_montmul",
    )


def _sntrup_r3_lincomb_spec(kernel_sig: Any, proc: str, is_pos: bool) -> Any:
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
        disj_stmt = "and post_disj@uint64 r post_ref_neg;"
        pos_spl = "spl post_pos_hi@uint63 post_pos_b@uint1 r 1;"
        neg_spl = "spl post_neg_hi@uint63 post_neg_b@uint1 post_ref_neg 1;"
    else:
        ref_cmp = "post_ref_neg"
        disj_stmt = "and post_disj@uint64 post_ref_pos r;"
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
        "and post_a_disj@uint64 post_ap post_am;",
        "and post_b_disj@uint64 post_bp post_bm;",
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
        "sub post_want_gf3@sint8 post_pgf0 post_pfg0;",
        "sub post_got_gf3@sint8 post_pos_i post_neg_i;",
        "add post_want_p3@sint8 post_want_gf3 3@sint8;",
        "sub post_want_m3@sint8 post_want_gf3 3@sint8;",
        f"assert true && and [r = {ref_cmp}, or [post_got_gf3 = post_want_gf3, post_got_gf3 = post_want_p3, post_got_gf3 = post_want_m3]];",
        "assume eqmod (post_got_gf3) (post_want_gf3) (3) && true;",
    )
    return kernel_sig(
        proc,
        (
            ("uint64", "gp"),
            ("uint64", "gmRaw"),
            ("uint64", "fp"),
            ("uint64", "fmRaw"),
            ("uint64", "fp0"),
            ("uint64", "fm0Raw"),
            ("uint64", "gp0"),
            ("uint64", "gm0Raw"),
        ),
        "uint64",
        "true",
        "eqmod (post_got_gf3) (post_want_gf3) (3)",
        (
            f"and [r = {ref_cmp}, post_a_disj = 0@uint64, post_b_disj = 0@uint64, "
            "post_disj = 0@uint64, (-1)@sint8 <=s post_got_gf3, post_got_gf3 <=s 1@sint8]"
        ),
        epilogue,
        pre_prologue,
        abi_args,
    )


def build_phase2_specs(kernel_sig: Any) -> dict[str, Any]:
    return {
        "X448CarryStep": kernel_sig(
            "x448_carry_step",
            (("uint64", "lo"), ("uint64", "hi"), ("uint64", "carryIn")),
            "uint64",
            "and [hi <u 36028797018963968@uint64, carryIn <u 4611686018427387904@uint64]",
            "post_lo56_64 + r * 72057594037927936 = lo + hi * 18446744073709551616 + carryIn",
            "and [post_lo56_64 <u 72057594037927936@uint64, post_sumhi <=u 36028797018963968@uint64]",
            (
                "adds post_cbit@bit post_sumlo@uint64 lo carryIn;",
                "vpc post_cbit64@uint64 post_cbit;",
                "add post_sumhi@uint64 hi post_cbit64;",
                "spl post_losh8@uint8 post_lo56@uint56 post_sumlo 56;",
                "vpc post_losh@uint64 post_losh8;",
                "vpc post_lo56_64@uint64 post_lo56;",
                "shl post_hish@uint64 post_sumhi 8;",
                "add post_exp@uint64 post_losh post_hish;",
                "assert true && r = post_exp;",
                "assume r = post_exp && true;",
            ),
        ),
        "F3Freeze": kernel_sig(
            "f3_freeze",
            (("sint16", "a"),),
            "sint16",
            "true",
            "eqmod (r) (a) (3)",
            "and [(-1)@sint16 <=s r, r <=s 1@sint16]",
            (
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
        "FqFreeze4591": _fq_freeze_spec(kernel_sig, "fq_freeze_4591", 4591, 239492840, 2295),
        "FqFreeze7177": _fq_freeze_spec(kernel_sig, "fq_freeze_7177", 7177, 153199335, 3588),
        "FqFreeze7879": _fq_freeze_spec(kernel_sig, "fq_freeze_7879", 7879, 139549642, 3939),
        "DivStepInner": kernel_sig(
            "divstep_inner",
            (("sint32", "delta"), ("sint16", "g0")),
            "uint32",
            "and [(-4096)@sint32 <=s delta, delta <=s 4096@sint32, (-4096)@sint16 <=s g0, g0 <=s 4096@sint16]",
            "post_dnew = 1 + delta * (1 - 2 * post_swapi)",
            (
                "and [post_swap <=u 1@uint32, post_mid = 0@uint15, "
                "(-4095)@sint32 <=s post_dnew, post_dnew <=s 4097@sint32, "
                "or [and [0@sint32 <s delta, or [g0 <s 0@sint16, 0@sint16 <s g0], post_swap = 1@uint32], "
                "and [delta <=s 0@sint32, post_swap = 0@uint32], "
                "and [g0 = 0@sint16, post_swap = 0@uint32]]]"
            ),
            (
                "spl post_swap1@uint1 post_lo31@uint31 r 31;",
                "spl post_mid@uint15 post_d16@uint16 post_lo31 16;",
                "vpc post_swap@uint32 post_swap1;",
                "vpc post_swapi@sint32 post_swap1;",
                "cast post_d16s@sint16 post_d16;",
                "vpc post_dnew@sint32 post_d16s;",
                "mul br_2s@sint32 2@sint32 post_swapi;",
                "sub br_sign@sint32 1@sint32 br_2s;",
                "mul br_ds@sint32 delta br_sign;",
                "add br_dexp@sint32 1@sint32 br_ds;",
                "assert true && post_dnew = br_dexp;",
                "assume (post_dnew = 1 + delta * (1 - 2 * post_swapi)) && true;",
            ),
        ),
        "HQCGFMul": kernel_sig(
            "hqc_gf_mul",
            (("uint8", "a"), ("uint8", "b")),
            "uint8",
            "true",
            "r = ref_r",
            "and [ref_hi = 0@uint8, r = ref_r]",
            _hqc_gf_mul_epilogue(),
        ),
        "HQCBarrettReduce17669": _hqc_barrett_spec(kernel_sig, "hqc_barrett_17669", 17669, 62228288),
        "HQCBarrettReduce35851": _hqc_barrett_spec(kernel_sig, "hqc_barrett_35851", 35851, 30668924),
        "HQCBarrettReduce57637": _hqc_barrett_spec(kernel_sig, "hqc_barrett_57637", 57637, 19076489),
        "HQCRMHadamardStep": kernel_sig(
            "hqc_rm_hadamard_step",
            (("sint16", "a"), ("sint16", "b")),
            "uint32",
            "and [(-16383)@sint16 <=s a, a <=s 16383@sint16, (-16383)@sint16 <=s b, b <=s 16383@sint16]",
            "and [post_s = a + b, post_d = a - b]",
            "and [(-32766)@sint16 <=s post_s, post_s <=s 32766@sint16, (-32766)@sint16 <=s post_d, post_d <=s 32766@sint16]",
            (
                "spl post_su@uint16 post_du@uint16 r 16;",
                "cast post_s@sint16 post_su;",
                "cast post_d@sint16 post_du;",
                "add br_s@sint16 a b;",
                "sub br_d@sint16 a b;",
                "assert true && and [post_s = br_s, post_d = br_d];",
                "assume and [post_s = a + b, post_d = a - b] && true;",
            ),
        ),
        "HQCCTDupCheckStep": kernel_sig(
            "hqc_ct_dup_check_step",
            (("uint32", "cand"), ("uint32", "existing"), ("uint32", "found")),
            "uint32",
            "and [cand <u 65536@uint32, existing <u 65536@uint32, found <=u 1@uint32]",
            "r = br_expected",
            (
                "and [r <=u 1@uint32, or ["
                "and [found = 1@uint32, r = 1@uint32], "
                "and [cand = existing, r = 1@uint32], "
                "and [found = 0@uint32, 1@uint32 <=u post_diff, r = 0@uint32]]]"
            ),
            (
                "xor post_diff@uint32 cand existing;",
                "seteq br_eq@bit cand existing;",
                "cmov br_expected@uint32 br_eq 1@uint32 found;",
                "assert true && r = br_expected;",
                "assume r = br_expected && true;",
            ),
        ),
        "FrodoMAC4x8Lane": kernel_sig(
            "frodo_mac_4x8_lane",
            (
                ("uint16", "acc"),
                ("uint16", "a0"),
                ("uint16", "b0"),
                ("uint16", "a1"),
                ("uint16", "b1"),
                ("uint16", "a2"),
                ("uint16", "b2"),
                ("uint16", "a3"),
                ("uint16", "b3"),
            ),
            "uint16",
            "true",
            "eqmod (r) (acc + a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) (65536)",
            "true",
        ),
        "SNTRUPFqReduce64_4591": _sntrup_fq_reduce64_spec(
            kernel_sig, "sntrup_fq_reduce64_4591", 4591, 2295, 38000000000, 2319
        ),
        "SNTRUPFqReduce64_7177": _sntrup_fq_reduce64_spec(
            kernel_sig, "sntrup_fq_reduce64_7177", 7177, 3588, 55000000000, 3613
        ),
        "SNTRUPFqReduce64_7879": _sntrup_fq_reduce64_spec(
            kernel_sig, "sntrup_fq_reduce64_7879", 7879, 3939, 60000000000, 4024
        ),
        "SNTRUPNTTMontMul": _sntrup_ntt_mont_mul_spec(
            kernel_sig, "sntrup_ntt_mont_mul", NTT_TWO_P, NTT_TWO_P
        ),
        "SNTRUPNTTMontMul_4P_P": _sntrup_ntt_mont_mul_spec(
            kernel_sig, "sntrup_ntt_mont_mul_4p_p", NTT_FOUR_P, NTT_P
        ),
        "SNTRUPNTTReduce2P": kernel_sig(
            "sntrup_ntt_reduce2p",
            (("uint64", "s"),),
            "uint64",
            f"s <u {NTT_FOUR_P}@uint64",
            f"eqmod (r) (s) ({NTT_P})",
            f"r <u {NTT_TWO_P}@uint64",
            (
                f"subb br_b@bit br_d@uint64 s {NTT_TWO_P}@uint64;",
                f"cmov br_adj@uint64 br_b {NTT_TWO_P}@uint64 0@uint64;",
                "adds br_cy@bit br_res@uint64 br_d br_adj;",
                f"assert true && and [r = br_res, br_b = br_cy, or [br_adj = 0@uint64, br_adj = {NTT_TWO_P}@uint64]];",
                "assume and [r = br_res, br_b = br_cy] && true;",
                f"assume eqmod (br_adj) (0) ({NTT_P}) && true;",
            ),
        ),
        "SNTRUPNTTSub2P": kernel_sig(
            "sntrup_ntt_sub2p",
            (("uint64", "u"), ("uint64", "v")),
            "uint64",
            f"and [u <u {NTT_TWO_P}@uint64, v <u {NTT_TWO_P}@uint64]",
            f"eqmod (r) (u - v) ({NTT_P})",
            f"r <u {NTT_TWO_P}@uint64",
            (
                "subb br_b@bit br_d@uint64 u v;",
                f"cmov br_adj@uint64 br_b {NTT_TWO_P}@uint64 0@uint64;",
                "adds br_cy@bit br_res@uint64 br_d br_adj;",
                f"assert true && and [r = br_res, br_b = br_cy, or [br_adj = 0@uint64, br_adj = {NTT_TWO_P}@uint64]];",
                "assume and [r = br_res, br_b = br_cy] && true;",
                f"assume eqmod (br_adj) (0) ({NTT_P}) && true;",
            ),
        ),
        "SNTRUPNTTCanon": kernel_sig(
            "sntrup_ntt_canon",
            (("uint64", "v"),),
            "uint64",
            f"v <u {NTT_TWO_P}@uint64",
            f"eqmod (r) (v) ({NTT_P})",
            f"r <u {NTT_P}@uint64",
            (
                f"subb br_b@bit br_d@uint64 v {NTT_P}@uint64;",
                f"cmov br_adj@uint64 br_b {NTT_P}@uint64 0@uint64;",
                "adds br_cy@bit br_res@uint64 br_d br_adj;",
                f"assert true && and [r = br_res, br_b = br_cy, or [br_adj = 0@uint64, br_adj = {NTT_P}@uint64]];",
                "assume and [r = br_res, br_b = br_cy] && true;",
                f"assume eqmod (br_adj) (0) ({NTT_P}) && true;",
            ),
        ),
        "SNTRUPNTTFromI16": kernel_sig(
            "sntrup_ntt_from_i16",
            (("sint16", "v"),),
            "uint64",
            "true",
            f"eqmod (r) (v) ({NTT_P})",
            f"r <u {NTT_P}@uint64",
            (
                "vpc br_v64@sint64 v;",
                f"add br_vplusp@sint64 br_v64 {NTT_P}@sint64;",
                "vpc br_rs@sint64 r;",
                "assert true && or [and [0@sint64 <=s br_v64, br_rs = br_v64], and [br_v64 <s 0@sint64, br_rs = br_vplusp]];",
                f"assume eqmod (br_rs) (br_v64) ({NTT_P}) && true;",
            ),
        ),
        "SNTRUPNTTToI64": kernel_sig(
            "sntrup_ntt_to_i64",
            (("uint64", "x"),),
            "sint64",
            f"x <u {NTT_TWO_P}@uint64",
            f"eqmod (r) (x) ({NTT_P})",
            f"and [(-{NTT_HALF_P_MINUS_1})@sint64 <=s r, r <=s {NTT_HALF_P_MINUS_1}@sint64]",
            (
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
                f"assert true && and [r = br_exp, or [br_adj1s = 0@sint64, br_adj1s = {NTT_P}@sint64]];",
                "assume r = br_exp && true;",
                f"assume eqmod (br_adj1s) (0) ({NTT_P}) && true;",
            ),
        ),
        "SNTRUPR3LinCombPos": _sntrup_r3_lincomb_spec(kernel_sig, "sntrup_r3_lincomb_pos", True),
        "SNTRUPR3LinCombNeg": _sntrup_r3_lincomb_spec(kernel_sig, "sntrup_r3_lincomb_neg", False),
    }
