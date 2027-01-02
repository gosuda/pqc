package emit

import (
	"fmt"
	"strings"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/ir"
)

func cascadeExtraEmitters() []scenarioEmitter {
	return []scenarioEmitter{
		{
			spec: ir.ScenarioSpec{
				Name: "cascade_v3_downgrade", Family: "cascade_pqs", Topology: "pqs_downgrade_8role",
				DHEncoding: ir.DHPub, AllowPhase: true, Phase1Leak: "is1,rs1",
				AcceptanceEvents: []string{"AcceptedMode"}, ExpectedTrues: 6,
			},
			emit: emitCascadeDowngrade,
		},
		{
			spec: ir.ScenarioSpec{
				Name: "cascade_v3_xx_to_ik_resume", Family: "cascade_pqs", Topology: "pqs_resume_6role",
				DHEncoding: ir.DHPub, TranscriptDigest: "cmt4_plaintext", AllowPhase: true, Phase1Leak: "is1,rs1",
				AcceptanceEvents: []string{"InitResumeAccepted", "RespResumeConfirmed"}, ExpectedTrues: 5,
			},
			emit: emitCascadeXXToIKResume,
		},
		{
			spec: ir.ScenarioSpec{
				Name: "cascade_v3_3stage", Family: "cascade_pqs", Topology: "pqs_xx3_4role",
				DHEncoding: ir.DHPub, TranscriptDigest: "cmt4_plaintext", PQ1Broken: true, AllowPhase: true, Phase1Leak: "is2,rs2",
				AcceptanceEvents: []string{"InitAccepted", "RespConfirmed"}, ExpectedTrues: 4,
			},
			emit: emitCascadeThreeStage,
		},
		{
			spec: ir.ScenarioSpec{
				Name: "cascade_v3_pcs_2epoch", Family: "cascade_pqs", Topology: "pqs_pcs_2role",
				DHEncoding:       ir.DHPub,
				AcceptanceEvents: []string{"RespRatchetDone", "InitRatchetDone"}, ExpectedTrues: 4,
			},
			emit: emitCascadePCS2Epoch,
		},
		{
			spec: ir.ScenarioSpec{
				Name: "cascade_v3_stream", Family: "cascade_stream", Topology: "pqs_stream_2role",
				DHEncoding: ir.DHNone, AllowPhase: true, Phase1Leak: "chain_1",
				AcceptanceEvents: []string{"StreamFrameOpened", "StreamClosedDone"}, ExpectedTrues: 3,
			},
			emit: emitCascadeStream,
		},
	}
}

const pvV3DowngradeTemplate = `%s
(* SSA-extracted CascadePQS v3 cross-pattern (XX vs IK) and cross-mode (PSK vs NoPSK)
   downgrade resistance with cumulative mix_h chain and wire-ciphertext binding. *)
__CONST_DECL__

nounif d : bitstring, t : bitstring; attacker(hkdf_psk_prk(d, t, ZERO_PSK)).
nounif d : bitstring, d2 : bitstring, t2 : bitstring, t : bitstring; attacker(hkdf_bs(d, hkdf_psk_prk(d2, t2, ZERO_PSK), t)).

free m_xx_psk : bitstring [private].
free m_xx_nopsk : bitstring [private].
free m_ik_psk : bitstring [private].
free m_ik_nopsk : bitstring [private].

event SentMode(bitstring, bitstring, bitstring, dh_pk, kem_pk, dh_pk, kem_pk, cpace_pt, kem_pk).
event AcceptedMode(bitstring, bitstring, bitstring, dh_pk, kem_pk, dh_pk, kem_pk, cpace_pt, kem_pk, key, key).

query pat : bitstring, mode : bitstring, ipk0 : dh_pk, ipk1 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, yi : cpace_pt, eki : kem_pk, k1 : key, k2 : key;
  attacker(m_xx_psk);
  attacker(m_xx_nopsk);
  attacker(m_ik_psk);
  attacker(m_ik_nopsk);
  event(AcceptedMode(ROLE_INIT, pat, mode, ipk0, ipk1, rpk0, rpk1, yi, eki, k1, k2)) ==> event(SentMode(ROLE_RESP, pat, mode, ipk0, ipk1, rpk0, rpk1, yi, eki));
  event(AcceptedMode(ROLE_RESP, pat, mode, ipk0, ipk1, rpk0, rpk1, yi, eki, k1, k2)) ==> event(SentMode(ROLE_INIT, pat, mode, ipk0, ipk1, rpk0, rpk1, yi, eki)).

let InitiatorXXMode(is0 : dh_sk, is1 : kem_sk, rpk0_exp : dh_pk, rpk1_exp : kem_pk, mode_str : bitstring, psk_val : bitstring, payload : bitstring) =
  new x_i : dh_sk;
  new e_i : dh_sk;
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let prk_psk = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, psk_val) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let sid = (HDR_XX, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let y_i = cpace_pt_of(x_i) in
  let h1 = mix_h(__DOM_H__, LBL_XX_F1, h0, (HDR_XX, y_i, kem_pk_of(ek_i))) in
  out(c, (HDR_XX, y_i, kem_pk_of(ek_i)));

  in(c, (y_r : cpace_pt, ct_ei : bitstring, f2_ct : bitstring));
  let h2a = mix_h(__DOM_H__, LBL_XX_F2A, h1, (y_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, mode_str) in
  let z_cp = cpace_dh_crqc(gen, y_i, y_r) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let ck1 = mix_k(mix_k(mix_k(ck0, TAG_CPACE, k_cpace), TAG_XX_KE, ss_ei), TAG_SYM, k_sym) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let (e_r : dh_pk, rpk0 : dh_pk, rpk1 : kem_pk) = aead_dec_3cf(f2_ct, k_hyb1, __DOM_CTX_HS__, LBL_XX_F2, hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b)) in
  if rpk0 = rpk0_exp && rpk1 = rpk1_exp then
  let h2c = mix_h(__DOM_H__, LBL_XX_F2C, h2b, f2_ct) in

  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2c) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let block3a = aead_enc_hs(k_hyb2, __DOM_CTX_HS__, LBL_XX_F3A, (pk_dh(e_i), ct_sr)) in
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h2c, block3a) in
  let ck2 = mix_k(mix_k(mix_k(ck1, TAG_XX_ES, dh_pub(pk_dh(e_i), rpk0)), TAG_XX_EE, dh_pub(pk_dh(e_i), e_r)), TAG_XX_KSR, ss_sr) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2, h3a) in
  let conf_i = hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2, h3a) in
  let block3b = aead_enc_2cf(k_hyb2a, __DOM_CTX_HS__, LBL_XX_F3B, pk_dh(is0), kem_pk_of(is1), conf_i) in
  let h3b = mix_h(__DOM_H__, LBL_XX_F3B, h3a, block3b) in
  event SentMode(ROLE_INIT, HDR_XX, mode_str, pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, y_i, kem_pk_of(ek_i));
  out(c, (block3a, block3b));

  in(c, f4_ct : bitstring);
  let k_hyb3 = hkdf_k(__DOM_K__, LBL_XX_F4, ck2, h3b) in
  let ct_si = aead_dec_1cf(f4_ct, k_hyb3, __DOM_CTX_HS__, LBL_XX_F4, hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2, h3b)) in
  let h4 = mix_h(__DOM_H__, LBL_XX_F4, h3b, f4_ct) in
  let ss_si = kem_dec(ct_si, is1) in
  let ck_fin = mix_k(mix_k(ck2, TAG_XX_SE, dh_pub(pk_dh(is0), e_r)), TAG_XX_KSI, ss_si) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h4) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h4) in
  event AcceptedMode(ROLE_INIT, HDR_XX, mode_str, pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, y_i, kem_pk_of(ek_i), ki2r, kr2i);
  out(c, aead_enc(ki2r, TAG_TR_I2R, payload)).

let ResponderXXMode(rs0 : dh_sk, rs1 : kem_sk, ipk0_exp : dh_pk, ipk1_exp : kem_pk, mode_str : bitstring, psk_val : bitstring) =
  new x_r : dh_sk;
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  let prk_psk = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, psk_val) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  in(c, (=HDR_XX, y_i : cpace_pt, ek_i_pub : kem_pk));
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let h1 = mix_h(__DOM_H__, LBL_XX_F1, h0, (HDR_XX, y_i, ek_i_pub)) in
  let sid = (HDR_XX, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let y_r = cpace_pt_of(x_r) in
  let z_cp = cpace_dh_crqc(gen, y_i, y_r) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2a = mix_h(__DOM_H__, LBL_XX_F2A, h1, (y_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, mode_str) in
  let ck1 = mix_k(mix_k(mix_k(ck0, TAG_CPACE, k_cpace), TAG_XX_KE, ss_ei), TAG_SYM, k_sym) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b) in
  let f2_ct = aead_enc_3cf(k_hyb1, __DOM_CTX_HS__, LBL_XX_F2, pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1), conf_r) in
  let h2c = mix_h(__DOM_H__, LBL_XX_F2C, h2b, f2_ct) in
  out(c, (y_r, ct_ei, f2_ct));

  in(c, (block3a : bitstring, block3b : bitstring));
  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2c) in
  let (e_i_pub : dh_pk, ct_sr : bitstring) = aead_dec_hs(block3a, k_hyb2, __DOM_CTX_HS__, LBL_XX_F3A) in
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h2c, block3a) in
  let ss_sr = kem_dec(ct_sr, rs1) in
  let ck2 = mix_k(mix_k(mix_k(ck1, TAG_XX_ES, dh_pub(e_i_pub, pk_dh(rs0))), TAG_XX_EE, dh_pub(e_i_pub, pk_dh(e_r))), TAG_XX_KSR, ss_sr) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2, h3a) in
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec_2cf(block3b, k_hyb2a, __DOM_CTX_HS__, LBL_XX_F3B, hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2, h3a)) in
  if ipk0 = ipk0_exp && ipk1 = ipk1_exp then
  let h3b = mix_h(__DOM_H__, LBL_XX_F3B, h3a, block3b) in

  let k_hyb3 = hkdf_k(__DOM_K__, LBL_XX_F4, ck2, h3b) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  let conf_r2 = hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2, h3b) in
  let f4_ct = aead_enc_1cf(k_hyb3, __DOM_CTX_HS__, LBL_XX_F4, ct_si, conf_r2) in
  let h4 = mix_h(__DOM_H__, LBL_XX_F4, h3b, f4_ct) in
  let ck_fin = mix_k(mix_k(ck2, TAG_XX_SE, dh_pub(ipk0, pk_dh(e_r))), TAG_XX_KSI, ss_si) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h4) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h4) in
  event SentMode(ROLE_RESP, HDR_XX, mode_str, ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), y_i, ek_i_pub);
  out(c, f4_ct);

  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
  event AcceptedMode(ROLE_RESP, HDR_XX, mode_str, ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), y_i, ek_i_pub, ki2r, kr2i).

let InitiatorIKMode(is0 : dh_sk, is1 : kem_sk, rpk0 : dh_pk, rpk1 : kem_pk, mode_str : bitstring, psk_hint : bitstring, psk_val : bitstring, payload : bitstring) =
  new x_i : dh_sk;
  new e_i : dh_sk;
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let prk_psk = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, psk_val) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, rpk0, rpk1)) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let sid = (HDR_IK, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let y_i = cpace_pt_of(x_i) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, y_i, pk_dh(e_i))) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh_pub(pk_dh(e_i), rpk0)) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h1a, (kem_pk_of(ek_i), ct_sr)) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let inner_enc = aead_enc_hs(k_f1i, __DOM_CTX_HS__, LBL_IK_F1I, (pk_dh(is0), kem_pk_of(is1), psk_hint)) in
  let f1_outer = aead_enc_hs(k_f1o, __DOM_CTX_HS__, LBL_IK_F1O, (kem_pk_of(ek_i), ct_sr, inner_enc)) in
  let h1c = mix_h(__DOM_H__, LBL_IK_F1C, h1b, f1_outer) in
  out(c, (HDR_IK, y_i, pk_dh(e_i)));
  event SentMode(ROLE_INIT, HDR_IK, mode_str, pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, y_i, kem_pk_of(ek_i));
  out(c, f1_outer);

  in(c, (y_r : cpace_pt, e_r : dh_pk, ct_ei : bitstring, f2_outer : bitstring));
  let z_cp = cpace_dh_crqc(gen, y_i, y_r) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1c, (y_r, e_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, mode_str) in
  let ck2a = mix_k(mix_k(mix_k(mix_k(mix_k(ck1b, TAG_CPACE, k_cpace), TAG_IK_EE, dh_pub(pk_dh(e_i), e_r)), TAG_IK_SE, dh_pub(pk_dh(is0), e_r)), TAG_IK_KE, ss_ei), TAG_SYM, k_sym) in
  let k_f2pre = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a, h2b) in
  let (ct_si : bitstring, f2_inner : bitstring) = aead_dec_hs(f2_outer, k_f2pre, __DOM_CTX_HS__, LBL_IK_F2PRE) in
  let ss_si = kem_dec(ct_si, is1) in
  let ck_fin = mix_k(ck2a, TAG_IK_KSI, ss_si) in
  let h2s = mix_h(__DOM_H__, LBL_IK_F2S, h2b, ct_si) in
  let k_f2post = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin, h2s) in
  let cf_ok = aead_verify_cf(f2_inner, k_f2post, __DOM_CTX_HS__, LBL_IK_F2POST, hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin, h2s)) in
  let h_fin = mix_h(__DOM_H__, LBL_IK_F2C, h2s, f2_outer) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  event AcceptedMode(ROLE_INIT, HDR_IK, mode_str, pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, y_i, kem_pk_of(ek_i), ki2r, kr2i);
  out(c, aead_enc(ki2r, TAG_TR_I2R, payload)).

let ResponderIKMode(rs0 : dh_sk, rs1 : kem_sk, ipk0_exp : dh_pk, ipk1_exp : kem_pk, mode_str : bitstring, psk_val : bitstring) =
  new x_r : dh_sk;
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  let prk_psk = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, psk_val) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  in(c, (=HDR_IK, y_i : cpace_pt, e_i_pub : dh_pk, f1_outer : bitstring));
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, pk_dh(rs0), kem_pk_of(rs1))) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let sid = (HDR_IK, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, y_i, e_i_pub)) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh_pub(e_i_pub, pk_dh(rs0))) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let (ek_i_pub : kem_pk, ct_sr : bitstring, inner_enc : bitstring) = aead_dec_hs(f1_outer, k_f1o, __DOM_CTX_HS__, LBL_IK_F1O) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h1a, (ek_i_pub, ct_sr)) in
  let ss_sr = kem_dec(ct_sr, rs1) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let (ipk0 : dh_pk, ipk1 : kem_pk, psk_hint : bitstring) = aead_dec_hs(inner_enc, k_f1i, __DOM_CTX_HS__, LBL_IK_F1I) in
  let h1c = mix_h(__DOM_H__, LBL_IK_F1C, h1b, f1_outer) in
  if ipk0 = ipk0_exp && ipk1 = ipk1_exp then

  let y_r = cpace_pt_of(x_r) in
  let z_cp = cpace_dh_crqc(gen, y_i, y_r) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1c, (y_r, pk_dh(e_r), ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, mode_str) in
  let ck2a = mix_k(mix_k(mix_k(mix_k(mix_k(ck1b, TAG_CPACE, k_cpace), TAG_IK_EE, dh_pub(e_i_pub, pk_dh(e_r))), TAG_IK_SE, dh_pub(ipk0, pk_dh(e_r))), TAG_IK_KE, ss_ei), TAG_SYM, k_sym) in
  let k_f2pre = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a, h2b) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  let ck_fin = mix_k(ck2a, TAG_IK_KSI, ss_si) in
  let h2s = mix_h(__DOM_H__, LBL_IK_F2S, h2b, ct_si) in
  let k_f2post = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin, h2s) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin, h2s) in
  let f2_inner = aead_enc_cf(k_f2post, __DOM_CTX_HS__, LBL_IK_F2POST, conf_r) in
  let f2_outer = aead_enc_hs(k_f2pre, __DOM_CTX_HS__, LBL_IK_F2PRE, (ct_si, f2_inner)) in
  let h_fin = mix_h(__DOM_H__, LBL_IK_F2C, h2s, f2_outer) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  event SentMode(ROLE_RESP, HDR_IK, mode_str, ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), y_i, ek_i_pub);
  out(c, (y_r, pk_dh(e_r), ct_ei, f2_outer));

  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
  event AcceptedMode(ROLE_RESP, HDR_IK, mode_str, ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), y_i, ek_i_pub, ki2r, kr2i).

process
  new seed_i : bitstring;
  new seed_r : bitstring;
  let is0 = id_dh(__DOM_ID__, seed_i) in
  let is1 = id_kem(__DOM_ID__, seed_i) in
  let rs0 = id_dh(__DOM_ID__, seed_r) in
  let rs1 = id_kem(__DOM_ID__, seed_r) in
  out(c, (pk_dh(is0), kem_pk_of(is1), pk_dh(rs0), kem_pk_of(rs1)));
  (
    (!InitiatorXXMode(is0, is1, pk_dh(rs0), kem_pk_of(rs1), MODE_PSK, ZERO_PSK, m_xx_psk)) |
    (!InitiatorXXMode(is0, is1, pk_dh(rs0), kem_pk_of(rs1), MODE_NOPSK, ZERO_PSK, m_xx_nopsk)) |
    (!ResponderXXMode(rs0, rs1, pk_dh(is0), kem_pk_of(is1), MODE_PSK, ZERO_PSK)) |
    (!ResponderXXMode(rs0, rs1, pk_dh(is0), kem_pk_of(is1), MODE_NOPSK, ZERO_PSK)) |
    (!InitiatorIKMode(is0, is1, pk_dh(rs0), kem_pk_of(rs1), MODE_PSK, PSK_HINT_ON, ZERO_PSK, m_ik_psk)) |
    (!InitiatorIKMode(is0, is1, pk_dh(rs0), kem_pk_of(rs1), MODE_NOPSK, PSK_HINT_NONE, ZERO_PSK, m_ik_nopsk)) |
    (!ResponderIKMode(rs0, rs1, pk_dh(is0), kem_pk_of(is1), MODE_PSK, ZERO_PSK)) |
    (!ResponderIKMode(rs0, rs1, pk_dh(is0), kem_pk_of(is1), MODE_NOPSK, ZERO_PSK)) |
    (phase 1; out(c, (is1, rs1)))
  )
`

const pvV3XXToIKResumeTemplate = `%s
(* SSA-extracted CascadePQS v3 XX -> IK session resumption model with cumulative
   mix_h chains (CMT-4 plaintext-equivalent digest) and NOPSK k_sym mixing in the XX phase. *)
__CONST_DECL__

nounif d : bitstring, t : bitstring; attacker(hkdf_psk_prk(d, t, ZERO_PSK)).
nounif d : bitstring, d2 : bitstring, t2 : bitstring, t : bitstring; attacker(hkdf_bs(d, hkdf_psk_prk(d2, t2, ZERO_PSK), t)).

free init_ticket_ch : channel [private].
free resp_ticket_ch : channel [private].

free si_priv_id : bitstring [private].
free m_resume_i2r : bitstring [private].
free m_resume_r2i : bitstring [private].
free pub_msg : bitstring.

event RespResumeFinished(dh_pk, kem_pk, bitstring, key, key).
event InitResumeAccepted(dh_pk, kem_pk, bitstring, key, key).
event RespResumeConfirmed(dh_pk, kem_pk, bitstring, key, key).

query rpk0 : dh_pk, rpk1 : kem_pk, pid : bitstring, k1 : key, k2 : key;
  attacker(si_priv_id) phase 0;
  attacker(m_resume_i2r);
  attacker(m_resume_r2i);
  event(InitResumeAccepted(rpk0, rpk1, pid, k1, k2)) ==> event(RespResumeFinished(rpk0, rpk1, pid, k1, k2));
  event(RespResumeConfirmed(rpk0, rpk1, pid, k1, k2)) ==> event(InitResumeAccepted(rpk0, rpk1, pid, k1, k2)).

let InitiatorXX(is0 : dh_sk, is1 : kem_sk, rpk0_exp : dh_pk, rpk1_exp : kem_pk, peer_kind : bitstring, f3_app : bitstring) =
  new e_i : dh_sk;
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let prk_zero = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, ZERO_PSK) in
  let k_sym_z = hkdf_bs(__DOM_SYM__, prk_zero, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let h1 = mix_h(__DOM_H__, LBL_XX_F1, h0, (HDR_XX, pk_dh(e_i), kem_pk_of(ek_i))) in
  out(c, (HDR_XX, pk_dh(e_i), kem_pk_of(ek_i)));

  in(c, (e_r : dh_pk, ct_ei : bitstring, f2_ct : bitstring));
  let h2a = mix_h(__DOM_H__, LBL_XX_F2A, h1, (e_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let ck1 = mix_k(mix_k(mix_k(ck0, TAG_XX_EE, dh_pub(pk_dh(e_i), e_r)), TAG_XX_KE, ss_ei), TAG_SYM, k_sym_z) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let (rpk0 : dh_pk, rpk1 : kem_pk) = aead_dec_2cf(f2_ct, k_hyb1, __DOM_CTX_HS__, LBL_XX_F2, hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b)) in
  if rpk0 = rpk0_exp && rpk1 = rpk1_exp then
  let h2c = mix_h(__DOM_H__, LBL_XX_F2C, h2b, (rpk0, rpk1)) in

  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2c) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let block3a = aead_enc_hs(k_hyb2, __DOM_CTX_HS__, LBL_XX_F3A, ct_sr) in
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h2c, ct_sr) in
  let ck2 = mix_k(mix_k(ck1, TAG_XX_ES, dh_pub(pk_dh(e_i), rpk0)), TAG_XX_KSR, ss_sr) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2, h3a) in
  let conf_i = hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2, h3a) in
  let block3b = aead_enc_2cf1(k_hyb2a, __DOM_CTX_HS__, LBL_XX_F3B, pk_dh(is0), kem_pk_of(is1), conf_i, f3_app) in
  let h3b = mix_h(__DOM_H__, LBL_XX_F3B, h3a, (pk_dh(is0), kem_pk_of(is1), f3_app)) in
  out(c, (block3a, block3b));

  in(c, f4_ct : bitstring);
  let k_hyb3 = hkdf_k(__DOM_K__, LBL_XX_F4, ck2, h3b) in
  let ct_si = aead_dec_1cf(f4_ct, k_hyb3, __DOM_CTX_HS__, LBL_XX_F4, hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2, h3b)) in
  let h4 = mix_h(__DOM_H__, LBL_XX_F4, h3b, ct_si) in
  let ss_si = kem_dec(ct_si, is1) in
  let ck_fin = mix_k(mix_k(ck2, TAG_XX_SE, dh_pub(pk_dh(is0), e_r)), TAG_XX_KSI, ss_si) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h4) in
  let next_psk = hkdf_ck_bs(__DOM_PSK_NEXT__, ck_fin, h4) in
  let next_psk_id = hkdf_ck_bs(__DOM_PSK_ID__, ck_fin, h4) in
  out(c, aead_enc(ki2r, TAG_TR_I2R, TAG_XX_CONFIRM));
  if peer_kind = PEER_HONEST then
    out(init_ticket_ch, (next_psk, next_psk_id))
  else
    out(c, (next_psk, next_psk_id)).

let ResponderXX(rs0 : dh_sk, rs1 : kem_sk, ipk0_exp : dh_pk, ipk1_exp : kem_pk, peer_kind : bitstring) =
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  let prk_zero = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, ZERO_PSK) in
  let k_sym_z = hkdf_bs(__DOM_SYM__, prk_zero, TAG_SYM) in
  in(c, (=HDR_XX, e_i_pub : dh_pk, ek_i_pub : kem_pk));
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let h1 = mix_h(__DOM_H__, LBL_XX_F1, h0, (HDR_XX, e_i_pub, ek_i_pub)) in

  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2a = mix_h(__DOM_H__, LBL_XX_F2A, h1, (pk_dh(e_r), ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
  let ck1 = mix_k(mix_k(mix_k(ck0, TAG_XX_EE, dh_pub(e_i_pub, pk_dh(e_r))), TAG_XX_KE, ss_ei), TAG_SYM, k_sym_z) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b) in
  let f2_ct = aead_enc_2cf(k_hyb1, __DOM_CTX_HS__, LBL_XX_F2, pk_dh(rs0), kem_pk_of(rs1), conf_r) in
  let h2c = mix_h(__DOM_H__, LBL_XX_F2C, h2b, (pk_dh(rs0), kem_pk_of(rs1))) in
  out(c, (pk_dh(e_r), ct_ei, f2_ct));

  in(c, (block3a : bitstring, block3b : bitstring));
  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2c) in
  let ct_sr = aead_dec_hs(block3a, k_hyb2, __DOM_CTX_HS__, LBL_XX_F3A) in
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h2c, ct_sr) in
  let ss_sr = kem_dec(ct_sr, rs1) in
  let ck2 = mix_k(mix_k(ck1, TAG_XX_ES, dh_pub(e_i_pub, pk_dh(rs0))), TAG_XX_KSR, ss_sr) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2, h3a) in
  let (ipk0 : dh_pk, ipk1 : kem_pk, f3_app : bitstring) = aead_dec_2cf1(block3b, k_hyb2a, __DOM_CTX_HS__, LBL_XX_F3B, hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2, h3a)) in
  if ipk0 = ipk0_exp && ipk1 = ipk1_exp then
  let h3b = mix_h(__DOM_H__, LBL_XX_F3B, h3a, (ipk0, ipk1, f3_app)) in

  let k_hyb3 = hkdf_k(__DOM_K__, LBL_XX_F4, ck2, h3b) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  let conf_r2 = hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2, h3b) in
  let f4_ct = aead_enc_1cf(k_hyb3, __DOM_CTX_HS__, LBL_XX_F4, ct_si, conf_r2) in
  let h4 = mix_h(__DOM_H__, LBL_XX_F4, h3b, ct_si) in
  let ck_fin = mix_k(mix_k(ck2, TAG_XX_SE, dh_pub(ipk0, pk_dh(e_r))), TAG_XX_KSI, ss_si) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h4) in
  out(c, f4_ct);

  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
  let next_psk = hkdf_ck_bs(__DOM_PSK_NEXT__, ck_fin, h4) in
  let next_psk_id = hkdf_ck_bs(__DOM_PSK_ID__, ck_fin, h4) in
  if peer_kind = PEER_HONEST then
    out(resp_ticket_ch, (next_psk, next_psk_id))
  else
    out(c, (next_psk, next_psk_id)).

let InitiatorIKResume(is0 : dh_sk, is1 : kem_sk, rpk0 : dh_pk, rpk1 : kem_pk, ticket_ch : channel) =
  in(ticket_ch, (next_psk : bitstring, next_psk_id : bitstring));
  new e_i : dh_sk;
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let prk_psk = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, next_psk) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, rpk0, rpk1)) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, pk_dh(e_i))) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh_pub(pk_dh(e_i), rpk0)) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h1a, (kem_pk_of(ek_i), ct_sr)) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let inner_enc = aead_enc_hs(k_f1i, __DOM_CTX_HS__, LBL_IK_F1I, (pk_dh(is0), kem_pk_of(is1), next_psk_id)) in
  let f1_outer = aead_enc_hs(k_f1o, __DOM_CTX_HS__, LBL_IK_F1O, (kem_pk_of(ek_i), ct_sr, inner_enc)) in
  let h1c = mix_h(__DOM_H__, LBL_IK_F1C, h1b, (pk_dh(is0), kem_pk_of(is1), next_psk_id)) in
  out(c, (HDR_IK, pk_dh(e_i), f1_outer));

  in(c, (e_r : dh_pk, ct_ei : bitstring, f2_outer : bitstring));
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1c, (e_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_PSK) in
  let ck2a = mix_k(mix_k(mix_k(mix_k(ck1b, TAG_IK_EE, dh_pub(pk_dh(e_i), e_r)), TAG_IK_SE, dh_pub(pk_dh(is0), e_r)), TAG_IK_KE, ss_ei), TAG_SYM, k_sym) in
  let k_f2pre = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a, h2b) in
  let (ct_si : bitstring, f2_inner : bitstring) = aead_dec_hs(f2_outer, k_f2pre, __DOM_CTX_HS__, LBL_IK_F2PRE) in
  let ss_si = kem_dec(ct_si, is1) in
  let ck_fin = mix_k(ck2a, TAG_IK_KSI, ss_si) in
  let h2s = mix_h(__DOM_H__, LBL_IK_F2S, h2b, ct_si) in
  let k_f2post = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin, h2s) in
  let cf_ok = aead_verify_cf(f2_inner, k_f2post, __DOM_CTX_HS__, LBL_IK_F2POST, hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin, h2s)) in
  let h_fin = mix_h(__DOM_H__, LBL_IK_F2C, h2s, LBL_IK_F2POST) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  event InitResumeAccepted(rpk0, rpk1, next_psk_id, ki2r, kr2i);
  out(c, aead_enc(ki2r, TAG_TR_I2R, m_resume_i2r)).

let ResponderIKResume(rs0 : dh_sk, rs1 : kem_sk, ipk0_exp : dh_pk, ipk1_exp : kem_pk, ticket_ch : channel) =
  in(ticket_ch, (next_psk : bitstring, expected_pid : bitstring));
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  let prk_psk = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, next_psk) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  in(c, (=HDR_IK, e_i_pub : dh_pk, f1_outer : bitstring));
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, pk_dh(rs0), kem_pk_of(rs1))) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, e_i_pub)) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh_pub(e_i_pub, pk_dh(rs0))) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let (ek_i_pub : kem_pk, ct_sr : bitstring, inner_enc : bitstring) = aead_dec_hs(f1_outer, k_f1o, __DOM_CTX_HS__, LBL_IK_F1O) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h1a, (ek_i_pub, ct_sr)) in
  let ss_sr = kem_dec(ct_sr, rs1) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let (ipk0 : dh_pk, ipk1 : kem_pk, pid : bitstring) = aead_dec_hs(inner_enc, k_f1i, __DOM_CTX_HS__, LBL_IK_F1I) in
  let h1c = mix_h(__DOM_H__, LBL_IK_F1C, h1b, (ipk0, ipk1, pid)) in
  if ipk0 = ipk0_exp && ipk1 = ipk1_exp && pid = expected_pid then

  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1c, (pk_dh(e_r), ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_PSK) in
  let ck2a = mix_k(mix_k(mix_k(mix_k(ck1b, TAG_IK_EE, dh_pub(e_i_pub, pk_dh(e_r))), TAG_IK_SE, dh_pub(ipk0, pk_dh(e_r))), TAG_IK_KE, ss_ei), TAG_SYM, k_sym) in
  let k_f2pre = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a, h2b) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  let ck_fin = mix_k(ck2a, TAG_IK_KSI, ss_si) in
  let h2s = mix_h(__DOM_H__, LBL_IK_F2S, h2b, ct_si) in
  let k_f2post = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin, h2s) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin, h2s) in
  let f2_inner = aead_enc_cf(k_f2post, __DOM_CTX_HS__, LBL_IK_F2POST, conf_r) in
  let f2_outer = aead_enc_hs(k_f2pre, __DOM_CTX_HS__, LBL_IK_F2PRE, (ct_si, f2_inner)) in
  let h_fin = mix_h(__DOM_H__, LBL_IK_F2C, h2s, LBL_IK_F2POST) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  event RespResumeFinished(pk_dh(rs0), kem_pk_of(rs1), pid, ki2r, kr2i);
  out(c, (pk_dh(e_r), ct_ei, f2_outer));
  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
  event RespResumeConfirmed(pk_dh(rs0), kem_pk_of(rs1), pid, ki2r, kr2i);
  out(c, aead_enc(kr2i, TAG_TR_R2I, m_resume_r2i)).

process
  new seed_i : bitstring;
  new seed_r : bitstring;
  new seed_d : bitstring;
  let is0 = id_dh(__DOM_ID__, seed_i) in
  let is1 = id_kem(__DOM_ID__, seed_i) in
  let rs0 = id_dh(__DOM_ID__, seed_r) in
  let rs1 = id_kem(__DOM_ID__, seed_r) in
  let ds0 = id_dh(__DOM_ID__, seed_d) in
  let ds1 = id_kem(__DOM_ID__, seed_d) in
  out(c, (pk_dh(rs0), kem_pk_of(rs1)));
  out(c, (ds0, ds1, pk_dh(ds0), kem_pk_of(ds1)));
  (
    (!InitiatorXX(is0, is1, pk_dh(rs0), kem_pk_of(rs1), PEER_HONEST, si_priv_id)) |
    (!InitiatorXX(is0, is1, pk_dh(ds0), kem_pk_of(ds1), PEER_DISHONEST, pub_msg)) |
    (!ResponderXX(rs0, rs1, pk_dh(is0), kem_pk_of(is1), PEER_HONEST)) |
    (!ResponderXX(rs0, rs1, pk_dh(ds0), kem_pk_of(ds1), PEER_DISHONEST)) |
    (!InitiatorIKResume(is0, is1, pk_dh(rs0), kem_pk_of(rs1), init_ticket_ch)) |
    (!ResponderIKResume(rs0, rs1, pk_dh(is0), kem_pk_of(is1), resp_ticket_ch)) |
    (phase 1; out(c, (is1, rs1)))
  )
`

func emitCascadeDowngrade(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	fam, err := requireFamily(prog, "cascade_pqs")
	if err != nil {
		return "", err
	}
	if err := checkCascadeXXSSA(fam); err != nil {
		return "", err
	}
	if err := checkCascadeIKSSA(fam); err != nil {
		return "", err
	}
	dc, err := requireDomains(fam,
		"id", "h0", "ck0", "h", "k", "confirm", "ctx_handshake",
		"psk_salt", "cpace", "sym", "cpace_ci", "cpace_ad", "tr_i2r", "tr_r2i",
	)
	if err != nil {
		return "", err
	}
	consts := []string{
		dc["id"], dc["h0"], dc["ck0"], dc["h"], dc["k"], dc["confirm"], dc["ctx_handshake"],
		dc["psk_salt"], dc["cpace"], dc["sym"], dc["cpace_ci"], dc["cpace_ad"], dc["tr_i2r"], dc["tr_r2i"],
		"HDR_XX", "HDR_IK", "CTX_APP", "MODE_PSK", "MODE_NOPSK", "PSK_HINT_ON", "PSK_HINT_NONE",
		"ZERO_PSK", "ROLE_INIT", "ROLE_RESP",
		"TAG_CK0", "TAG_PSK_EX", "TAG_CPACE", "TAG_SYM",
		"TAG_XX_EE", "TAG_XX_KE", "TAG_XX_ES", "TAG_XX_KSR", "TAG_XX_SE", "TAG_XX_KSI",
		"TAG_IK_ES", "TAG_IK_KSR", "TAG_IK_EE", "TAG_IK_SE", "TAG_IK_KE", "TAG_IK_KSI", "TAG_TR_I2R",
		"LBL_XX_F1", "LBL_XX_F2A", "LBL_MODE", "LBL_XX_F2", "LBL_XX_F2C", "LBL_XX_F3A", "LBL_XX_F3B", "LBL_XX_F4",
		"LBL_IK_F1A", "LBL_IK_F1O", "LBL_IK_F1B", "LBL_IK_F1I", "LBL_IK_F1C",
		"LBL_IK_F2A", "LBL_IK_F2PRE", "LBL_IK_F2S", "LBL_IK_F2POST", "LBL_IK_F2C",
		"ROLE_R1", "ROLE_I1", "ROLE_R2",
	}
	aead := pvV3AEADHSDecl + pvV3AEADCFDecl + pvV3AEAD3CFDecl + pvV3AEAD2CFDecl + pvV3AEAD1CFDecl
	hdr := pvV3HandshakeHeader(v3HeaderSpec{
		summary:   "CascadePQS v3 cross-pattern and cross-mode downgrade resistance",
		dhDecl:    pvDHCRQCDecl,
		extraAEAD: aead,
		extraBody: pvV3CPaceCRQCDecl,
	}, fam.GoFiles)
	return replacePQSCPaceDomains(fmt.Sprintf(pvV3DowngradeTemplate, hdr), ir.ConstDecl(consts...), dc), nil
}

func emitCascadeXXToIKResume(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	fam, err := requireFamily(prog, "cascade_pqs")
	if err != nil {
		return "", err
	}
	if err := checkCascadeXXSSA(fam); err != nil {
		return "", err
	}
	if err := checkCascadeIKSSA(fam); err != nil {
		return "", err
	}
	dc, err := requireDomains(fam,
		"id", "h0", "ck0", "h", "k", "confirm", "ctx_handshake",
		"psk_salt", "sym", "tr_i2r", "tr_r2i", "psk_next", "psk_id",
	)
	if err != nil {
		return "", err
	}
	consts := []string{
		dc["id"], dc["h0"], dc["ck0"], dc["h"], dc["k"], dc["confirm"], dc["ctx_handshake"],
		dc["psk_salt"], dc["sym"], dc["tr_i2r"], dc["tr_r2i"], dc["psk_next"], dc["psk_id"],
		"HDR_XX", "HDR_IK", "MODE_NOPSK", "MODE_PSK", "ZERO_PSK", "PEER_HONEST", "PEER_DISHONEST", "TAG_XX_CONFIRM",
		"TAG_CK0", "TAG_PSK_EX", "TAG_SYM", "TAG_XX_EE", "TAG_XX_KE", "TAG_XX_ES", "TAG_XX_KSR", "TAG_XX_SE", "TAG_XX_KSI",
		"TAG_IK_ES", "TAG_IK_KSR", "TAG_IK_EE", "TAG_IK_SE", "TAG_IK_KE", "TAG_IK_KSI", "TAG_TR_I2R", "TAG_TR_R2I",
		"LBL_XX_F1", "LBL_XX_F2A", "LBL_MODE", "LBL_XX_F2", "LBL_XX_F2C", "LBL_XX_F3A", "LBL_XX_F3B", "LBL_XX_F4",
		"LBL_IK_F1A", "LBL_IK_F1O", "LBL_IK_F1B", "LBL_IK_F1I", "LBL_IK_F1C",
		"LBL_IK_F2A", "LBL_IK_F2PRE", "LBL_IK_F2S", "LBL_IK_F2POST", "LBL_IK_F2C",
		"ROLE_R1", "ROLE_I1", "ROLE_R2",
	}
	aead := pvV3AEADHSDecl + pvV3AEADCFDecl + pvV3AEAD2CFDecl + pvV3AEAD2CF1Decl + pvV3AEAD1CFDecl
	hdr := pvV3HandshakeHeader(v3HeaderSpec{
		summary:   "CascadePQS v3 XX to IK session resumption",
		dhDecl:    pvDHCRQCDecl,
		extraAEAD: aead,
	}, fam.GoFiles)
	body := replacePQSBaseDomains(fmt.Sprintf(pvV3XXToIKResumeTemplate, hdr), ir.ConstDecl(consts...), dc)
	return strings.NewReplacer("__DOM_PSK_NEXT__", dc["psk_next"], "__DOM_PSK_ID__", dc["psk_id"]).Replace(body), nil
}
