package emit

import (
	"fmt"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/ir"
)

func cascadeIKEmitters() []scenarioEmitter {
	return []scenarioEmitter{
		{
			spec: ir.ScenarioSpec{
				Name: "cascade_v3_ik_normal_fs", Family: "cascade_pqs", Topology: "pqs_ik_2role",
				DHEncoding: ir.DHEquational, TranscriptDigest: "cmt4_plaintext", AllowPhase: true, Phase1Leak: "is0,is1,rs0,rs1",
				AcceptanceEvents: []string{"InitAccepted", "RespConfirmed"}, ExpectedTrues: 4,
			},
			emit: func(p *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) { return emitCascadeIK(p, false) },
		},
		{
			spec: ir.ScenarioSpec{
				Name: "cascade_v3_ik_crqc_stage0", Family: "cascade_pqs", Topology: "pqs_ik_6role",
				DHEncoding: ir.DHPub, TranscriptDigest: "cmt4_plaintext", AllowPhase: true, Phase1Leak: "is1,rs1",
				AcceptanceEvents: []string{"InitAccepted", "RespConfirmed", "RespKCIConfirmed", "InitKCIAccepted"},
				ExpectedTrues:    8,
			},
			emit: func(p *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) { return emitCascadeIK(p, true) },
		},
		{
			spec: ir.ScenarioSpec{
				Name: "cascade_v3_ik_weakpsk", Family: "cascade_pqs", Topology: "pqs_weakpsk_single",
				DHEncoding: ir.DHPub, AcceptanceEvents: []string{"RespConfirmed"}, ExpectedTrues: 1,
			},
			emit: emitCascadeIKWeakPSK,
		},
		{
			spec: ir.ScenarioSpec{
				Name: "cascade_v3_ik_3stage", Family: "cascade_pqs", Topology: "pqs_ik_3stage",
				DHEncoding: ir.DHPair, AcceptanceEvents: []string{"InitAccepted", "RespConfirmed"},
				ExpectedTrues: 4,
			},
			emit: emitCascadeIKThreeStage,
		},
		{
			spec: ir.ScenarioSpec{
				Name: "cascade_v3_ik_psk_resolver", Family: "cascade_pqs", Topology: "pqs_ik_resolver",
				DHEncoding:            ir.DHPair,
				AcceptanceEvents:      []string{"InitResolvedAccepted", "RespResolvedConfirmed"},
				FallbackWitnessEvents: []string{"RespFallbackEmittedDone"},
				NegativeEvents:        []string{"FallbackSessionHijack"},
				RequiredGuards:        []string{"ErrPSKNotFound"},
				ExpectedTrues:         4,
			},
			emit: emitCascadeIKPSKResolver,
		},
	}
}

const pvV3IKNormalFSTemplate = `%s
(* SSA-extracted CascadePQS v3 Pattern IK normal hybrid FS:
   cumulative mix_h chain (CMT-4 plaintext-equivalent digest at ik.f1c/ik.f2c),
   h1b inputs (ek_i, ct_sr), and NOPSK k_sym derived from ZERO_PSK. *)
__CONST_DECL__

nounif d : bitstring, t : bitstring; attacker(hkdf_psk_prk(d, t, ZERO_PSK)).
nounif d : bitstring, d2 : bitstring, t2 : bitstring, t : bitstring; attacker(hkdf_bs(d, hkdf_psk_prk(d2, t2, ZERO_PSK), t)).

free m_i2r : bitstring [private].
free m_r2i : bitstring [private].

event RespFinished(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event InitAccepted(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event RespConfirmed(dh_pk, kem_pk, dh_pk, kem_pk, key, key).

query ipk0 : dh_pk, ipk1 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, k1 : key, k2 : key;
  attacker(m_i2r);
  attacker(m_r2i);
  event(InitAccepted(ipk0, ipk1, rpk0, rpk1, k1, k2)) ==> event(RespFinished(ipk0, ipk1, rpk0, rpk1, k1, k2));
  event(RespConfirmed(ipk0, ipk1, rpk0, rpk1, k1, k2)) ==> event(InitAccepted(ipk0, ipk1, rpk0, rpk1, k1, k2)).

let Initiator(is0 : dh_sk, is1 : kem_sk, rpk0 : dh_pk, rpk1 : kem_pk) =
  new e_i : dh_sk;
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let prk_zero = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, ZERO_PSK) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_zero, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, rpk0, rpk1)) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, pk_dh(e_i))) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh(e_i, rpk0)) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h1a, (kem_pk_of(ek_i), ct_sr)) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let inner_enc = aead_enc_hs(k_f1i, __DOM_CTX_HS__, LBL_IK_F1I, (pk_dh(is0), kem_pk_of(is1))) in
  let f1_outer = aead_enc_hs(k_f1o, __DOM_CTX_HS__, LBL_IK_F1O, (kem_pk_of(ek_i), ct_sr, inner_enc)) in
  let h1c = mix_h(__DOM_H__, LBL_IK_F1C, h1b, (pk_dh(is0), kem_pk_of(is1))) in
  out(c, (HDR_IK, pk_dh(e_i), f1_outer));

  in(c, (e_r : dh_pk, ct_ei : bitstring, f2_outer : bitstring));
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1c, (e_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
  let ck2a = mix_k(mix_k(mix_k(mix_k(ck1b, TAG_IK_EE, dh(e_i, e_r)), TAG_IK_SE, dh(is0, e_r)), TAG_IK_KE, ss_ei), TAG_SYM, k_sym) in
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
  event InitAccepted(pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
  out(c, aead_enc(ki2r, TAG_TR_I2R, m_i2r)).

let Responder(rs0 : dh_sk, rs1 : kem_sk, exp_ipk0 : dh_pk, exp_ipk1 : kem_pk) =
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  let prk_zero = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, ZERO_PSK) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_zero, TAG_SYM) in
  in(c, (=HDR_IK, e_i_pub : dh_pk, f1_outer : bitstring));
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, pk_dh(rs0), kem_pk_of(rs1))) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, e_i_pub)) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh(rs0, e_i_pub)) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let (ek_i_pub : kem_pk, ct_sr : bitstring, inner_enc : bitstring) = aead_dec_hs(f1_outer, k_f1o, __DOM_CTX_HS__, LBL_IK_F1O) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h1a, (ek_i_pub, ct_sr)) in
  let ss_sr = kem_dec(ct_sr, rs1) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec_hs(inner_enc, k_f1i, __DOM_CTX_HS__, LBL_IK_F1I) in
  let h1c = mix_h(__DOM_H__, LBL_IK_F1C, h1b, (ipk0, ipk1)) in
  if ipk0 = exp_ipk0 && ipk1 = exp_ipk1 then

  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1c, (pk_dh(e_r), ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
  let ck2a = mix_k(mix_k(mix_k(mix_k(ck1b, TAG_IK_EE, dh(e_r, e_i_pub)), TAG_IK_SE, dh(e_r, ipk0)), TAG_IK_KE, ss_ei), TAG_SYM, k_sym) in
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
  event RespFinished(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, (pk_dh(e_r), ct_ei, f2_outer));
  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
  event RespConfirmed(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, aead_enc(kr2i, TAG_TR_R2I, m_r2i)).

process
  new seed_i : bitstring;
  new seed_r : bitstring;
  let is0 = id_dh(__DOM_ID__, seed_i) in
  let is1 = id_kem(__DOM_ID__, seed_i) in
  let rs0 = id_dh(__DOM_ID__, seed_r) in
  let rs1 = id_kem(__DOM_ID__, seed_r) in
  out(c, (pk_dh(is0), kem_pk_of(is1), pk_dh(rs0), kem_pk_of(rs1)));
  (
    (!Initiator(is0, is1, pk_dh(rs0), kem_pk_of(rs1))) |
    (!Responder(rs0, rs1, pk_dh(is0), kem_pk_of(is1))) |
    (phase 1; out(c, (is0, is1, rs0, rs1)))
  )
`

const pvV3IKCRQCTemplate = `%s
(* SSA-extracted CascadePQS v3 Pattern IK under CRQC with bidirectional PQ KCI,
   cumulative mix_h chain (CMT-4 plaintext-equivalent digest at ik.f1c/ik.f2c),
   and NOPSK k_sym mixing. *)
__CONST_DECL__

nounif d : bitstring, t : bitstring; attacker(hkdf_psk_prk(d, t, ZERO_PSK)).
nounif d : bitstring, d2 : bitstring, t2 : bitstring, t : bitstring; attacker(hkdf_bs(d, hkdf_psk_prk(d2, t2, ZERO_PSK), t)).

free m_i2r : bitstring [private].
free m_r2i : bitstring [private].
free m_kci_r2i : bitstring [private].
free m_kci_i2r : bitstring [private].
free pub_msg : bitstring.

event RespFinished(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event InitAccepted(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event RespConfirmed(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event InitKCISent(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event RespKCIConfirmed(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event RespKCIFinished(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event InitKCIAccepted(dh_pk, kem_pk, dh_pk, kem_pk, key, key).

query ipk0 : dh_pk, ipk1 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, k1 : key, k2 : key;
  attacker(m_i2r);
  attacker(m_r2i);
  attacker(m_kci_r2i);
  attacker(m_kci_i2r);
  event(InitAccepted(ipk0, ipk1, rpk0, rpk1, k1, k2)) ==> event(RespFinished(ipk0, ipk1, rpk0, rpk1, k1, k2));
  event(RespConfirmed(ipk0, ipk1, rpk0, rpk1, k1, k2)) ==> event(InitAccepted(ipk0, ipk1, rpk0, rpk1, k1, k2));
  event(RespKCIConfirmed(ipk0, ipk1, rpk0, rpk1, k1, k2)) ==> event(InitKCISent(ipk0, ipk1, rpk0, rpk1, k1, k2));
  event(InitKCIAccepted(ipk0, ipk1, rpk0, rpk1, k1, k2)) ==> event(RespKCIFinished(ipk0, ipk1, rpk0, rpk1, k1, k2)).

let Initiator(is0 : dh_sk, is1 : kem_sk, rpk0 : dh_pk, rpk1 : kem_pk, peer_kind : bitstring) =
  new e_i : dh_sk;
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let prk_zero = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, ZERO_PSK) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_zero, TAG_SYM) in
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
  let inner_enc = aead_enc_hs(k_f1i, __DOM_CTX_HS__, LBL_IK_F1I, (pk_dh(is0), kem_pk_of(is1))) in
  let f1_outer = aead_enc_hs(k_f1o, __DOM_CTX_HS__, LBL_IK_F1O, (kem_pk_of(ek_i), ct_sr, inner_enc)) in
  let h1c = mix_h(__DOM_H__, LBL_IK_F1C, h1b, (pk_dh(is0), kem_pk_of(is1))) in
  out(c, (HDR_IK, pk_dh(e_i), f1_outer));

  in(c, (e_r : dh_pk, ct_ei : bitstring, f2_outer : bitstring));
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1c, (e_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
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
  if peer_kind = PEER_HONEST then
    (event InitAccepted(pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
     out(c, aead_enc(ki2r, TAG_TR_I2R, m_i2r)))
  else
    out(c, aead_enc(ki2r, TAG_TR_I2R, pub_msg)).

let Responder(rs0 : dh_sk, rs1 : kem_sk, exp_ipk0 : dh_pk, exp_ipk1 : kem_pk, peer_kind : bitstring) =
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  let prk_zero = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, ZERO_PSK) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_zero, TAG_SYM) in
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
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec_hs(inner_enc, k_f1i, __DOM_CTX_HS__, LBL_IK_F1I) in
  let h1c = mix_h(__DOM_H__, LBL_IK_F1C, h1b, (ipk0, ipk1)) in
  if ipk0 = exp_ipk0 && ipk1 = exp_ipk1 then

  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1c, (pk_dh(e_r), ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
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
  if peer_kind = PEER_HONEST then
    (event RespFinished(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
     out(c, (pk_dh(e_r), ct_ei, f2_outer));
     in(c, ct_i2r : bitstring);
     let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
     event RespConfirmed(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
     out(c, aead_enc(kr2i, TAG_TR_R2I, m_r2i)))
  else
    (out(c, (pk_dh(e_r), ct_ei, f2_outer));
     in(c, ct_i2r : bitstring);
     let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
     out(c, aead_enc(kr2i, TAG_TR_R2I, pub_msg))).

let InitiatorKCI(is0 : dh_sk, is1 : kem_sk, rpk0 : dh_pk, rpk1 : kem_pk) =
  new e_i : dh_sk;
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let prk_zero = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, ZERO_PSK) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_zero, TAG_SYM) in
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
  let inner_enc = aead_enc_hs(k_f1i, __DOM_CTX_HS__, LBL_IK_F1I, (pk_dh(is0), kem_pk_of(is1))) in
  let f1_outer = aead_enc_hs(k_f1o, __DOM_CTX_HS__, LBL_IK_F1O, (kem_pk_of(ek_i), ct_sr, inner_enc)) in
  let h1c = mix_h(__DOM_H__, LBL_IK_F1C, h1b, (pk_dh(is0), kem_pk_of(is1))) in
  out(c, (HDR_IK, pk_dh(e_i), f1_outer));

  in(c, (e_r : dh_pk, ct_ei : bitstring, f2_outer : bitstring));
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1c, (e_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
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
  event InitKCISent(pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
  out(c, aead_enc(ki2r, TAG_TR_I2R, pub_msg)).

let ResponderKCI(rs0 : dh_sk, rs1 : kem_sk, exp_ipk0 : dh_pk, exp_ipk1 : kem_pk) =
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  let prk_zero = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, ZERO_PSK) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_zero, TAG_SYM) in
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
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec_hs(inner_enc, k_f1i, __DOM_CTX_HS__, LBL_IK_F1I) in
  let h1c = mix_h(__DOM_H__, LBL_IK_F1C, h1b, (ipk0, ipk1)) in
  if ipk0 = exp_ipk0 && ipk1 = exp_ipk1 then

  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1c, (pk_dh(e_r), ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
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
  out(c, (pk_dh(e_r), ct_ei, f2_outer));

  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
  event RespKCIConfirmed(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, aead_enc(kr2i, TAG_TR_R2I, m_kci_r2i)).

let InitiatorIKCI(is0 : dh_sk, is1 : kem_sk, rpk0 : dh_pk, rpk1 : kem_pk) =
  new e_i : dh_sk;
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let prk_zero = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, ZERO_PSK) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_zero, TAG_SYM) in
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
  let inner_enc = aead_enc_hs(k_f1i, __DOM_CTX_HS__, LBL_IK_F1I, (pk_dh(is0), kem_pk_of(is1))) in
  let f1_outer = aead_enc_hs(k_f1o, __DOM_CTX_HS__, LBL_IK_F1O, (kem_pk_of(ek_i), ct_sr, inner_enc)) in
  let h1c = mix_h(__DOM_H__, LBL_IK_F1C, h1b, (pk_dh(is0), kem_pk_of(is1))) in
  out(c, (HDR_IK, pk_dh(e_i), f1_outer));

  in(c, (e_r : dh_pk, ct_ei : bitstring, f2_outer : bitstring));
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1c, (e_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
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
  event InitKCIAccepted(pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
  out(c, aead_enc(ki2r, TAG_TR_I2R, m_kci_i2r)).

let ResponderIKCI(rs0 : dh_sk, rs1 : kem_sk, exp_ipk0 : dh_pk, exp_ipk1 : kem_pk) =
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  let prk_zero = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, ZERO_PSK) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_zero, TAG_SYM) in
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
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec_hs(inner_enc, k_f1i, __DOM_CTX_HS__, LBL_IK_F1I) in
  let h1c = mix_h(__DOM_H__, LBL_IK_F1C, h1b, (ipk0, ipk1)) in
  if ipk0 = exp_ipk0 && ipk1 = exp_ipk1 then

  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1c, (pk_dh(e_r), ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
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
  event RespKCIFinished(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, (pk_dh(e_r), ct_ei, f2_outer)).

process
  new seed_i : bitstring;
  new seed_r : bitstring;
  new seed_d : bitstring;
  new seed_ik : bitstring;
  new seed_rk : bitstring;
  new seed_i2 : bitstring;
  new seed_r2 : bitstring;
  let is0 = id_dh(__DOM_ID__, seed_i) in
  let is1 = id_kem(__DOM_ID__, seed_i) in
  let rs0 = id_dh(__DOM_ID__, seed_r) in
  let rs1 = id_kem(__DOM_ID__, seed_r) in
  let ds0 = id_dh(__DOM_ID__, seed_d) in
  let ds1 = id_kem(__DOM_ID__, seed_d) in
  let is0_k = id_dh(__DOM_ID__, seed_ik) in
  let is1_k = id_kem(__DOM_ID__, seed_ik) in
  let rs0_k = id_dh(__DOM_ID__, seed_rk) in
  let rs1_k = id_kem(__DOM_ID__, seed_rk) in
  let is0_ik = id_dh(__DOM_ID__, seed_i2) in
  let is1_ik = id_kem(__DOM_ID__, seed_i2) in
  let rs0_ik = id_dh(__DOM_ID__, seed_r2) in
  let rs1_ik = id_kem(__DOM_ID__, seed_r2) in
  out(c, (pk_dh(is0), kem_pk_of(is1), pk_dh(rs0), kem_pk_of(rs1)));
  out(c, (ds0, ds1, pk_dh(ds0), kem_pk_of(ds1)));
  out(c, (pk_dh(is0_k), kem_pk_of(is1_k), pk_dh(rs0_k), kem_pk_of(rs1_k), rs1_k));
  out(c, (is1_ik, pk_dh(is0_ik), kem_pk_of(is1_ik), pk_dh(rs0_ik), kem_pk_of(rs1_ik)));
  (
    (!Initiator(is0, is1, pk_dh(rs0), kem_pk_of(rs1), PEER_HONEST)) |
    (!Initiator(is0, is1, pk_dh(ds0), kem_pk_of(ds1), PEER_DISHONEST)) |
    (!Responder(rs0, rs1, pk_dh(is0), kem_pk_of(is1), PEER_HONEST)) |
    (!Responder(rs0, rs1, pk_dh(ds0), kem_pk_of(ds1), PEER_DISHONEST)) |
    (!InitiatorKCI(is0_k, is1_k, pk_dh(rs0_k), kem_pk_of(rs1_k))) |
    (!ResponderKCI(rs0_k, rs1_k, pk_dh(is0_k), kem_pk_of(is1_k))) |
    (!InitiatorIKCI(is0_ik, is1_ik, pk_dh(rs0_ik), kem_pk_of(rs1_ik))) |
    (!ResponderIKCI(rs0_ik, rs1_ik, pk_dh(is0_ik), kem_pk_of(is1_ik))) |
    (phase 1; out(c, (is1, rs1)))
  )
`

const pvV3IKWeakPSKTemplate = `%s
(* SSA-extracted CascadePQS v3 Pattern IK passive HNDL CRQC offline-dictionary resistance
   with cumulative mix_h chain (ik.f1c / ik.f2c) and h1b = (ek_i, ct_sr). *)
__CONST_DECL__

free psk : bitstring [private].
free m_i2r : bitstring [private].
free m_r2i : bitstring [private].

event RespConfirmed(dh_pk, kem_pk, dh_pk, kem_pk, key, key).

weaksecret psk.

process
  new is0 : dh_sk;
  new is1 : kem_sk;
  new rs0 : dh_sk;
  new rs1 : kem_sk;
  new x_i : dh_sk;
  new e_i : dh_sk;
  new x_r : dh_sk;
  new e_r : dh_sk;
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  out(c, (is0, rs0, x_i, e_i, x_r, e_r, pk_dh(is0), kem_pk_of(is1), pk_dh(rs0), kem_pk_of(rs1)));

  let prk_psk = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, psk) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, pk_dh(rs0), kem_pk_of(rs1))) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let sid = (HDR_IK, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let y_i = cpace_pt_of(x_i) in

  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, y_i, pk_dh(e_i))) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh_pub(pk_dh(e_i), pk_dh(rs0))) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let ct_sr = kem_ct(kem_pk_of(rs1), r_sr) in
  let ss_sr = kem_ss(kem_pk_of(rs1), r_sr) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h1a, (kem_pk_of(ek_i), ct_sr)) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let inner_enc = aead_enc_hs(k_f1i, __DOM_CTX_HS__, LBL_IK_F1I, (pk_dh(is0), kem_pk_of(is1))) in
  let f1_outer = aead_enc_hs(k_f1o, __DOM_CTX_HS__, LBL_IK_F1O, (kem_pk_of(ek_i), ct_sr, inner_enc)) in
  let h1c = mix_h(__DOM_H__, LBL_IK_F1C, h1b, f1_outer) in
  out(c, (HDR_IK, y_i, pk_dh(e_i), f1_outer));

  let (ek_i_pub : kem_pk, ct_sr_r : bitstring, inner_enc_r : bitstring) = aead_dec_hs(f1_outer, k_f1o, __DOM_CTX_HS__, LBL_IK_F1O) in
  let ss_sr_r = kem_dec(ct_sr_r, rs1) in
  let h1b_r = mix_h(__DOM_H__, LBL_IK_F1B, h1a, (ek_i_pub, ct_sr_r)) in
  let ck1b_r = mix_k(ck1a, TAG_IK_KSR, ss_sr_r) in
  let k_f1i_r = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b_r, h1b_r) in
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec_hs(inner_enc_r, k_f1i_r, __DOM_CTX_HS__, LBL_IK_F1I) in
  let h1c_r = mix_h(__DOM_H__, LBL_IK_F1C, h1b_r, f1_outer) in

  let y_r = cpace_pt_of(x_r) in
  let z_cp = cpace_dh_crqc(gen, y_i, y_r) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2a_r = mix_h(__DOM_H__, LBL_IK_F2A, h1c_r, (y_r, pk_dh(e_r), ct_ei)) in
  let h2b_r = mix_h(__DOM_H__, LBL_MODE, h2a_r, MODE_PSK) in
  let ck2a_r = mix_k(mix_k(mix_k(mix_k(mix_k(ck1b_r, TAG_CPACE, k_cpace), TAG_IK_EE, dh_pub(pk_dh(e_i), pk_dh(e_r))), TAG_IK_SE, dh_pub(ipk0, pk_dh(e_r))), TAG_IK_KE, ss_ei), TAG_SYM, k_sym) in
  let k_f2pre_r = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a_r, h2b_r) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  let ck_fin_r = mix_k(ck2a_r, TAG_IK_KSI, ss_si) in
  let h2s_r = mix_h(__DOM_H__, LBL_IK_F2S, h2b_r, ct_si) in
  let k_f2post_r = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin_r, h2s_r) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin_r, h2s_r) in
  let f2_inner = aead_enc_cf(k_f2post_r, __DOM_CTX_HS__, LBL_IK_F2POST, conf_r) in
  let f2_outer = aead_enc_hs(k_f2pre_r, __DOM_CTX_HS__, LBL_IK_F2PRE, (ct_si, f2_inner)) in
  let h_fin_r = mix_h(__DOM_H__, LBL_IK_F2C, h2s_r, f2_outer) in
  out(c, (y_r, pk_dh(e_r), ct_ei, f2_outer));

  let h2a_i = mix_h(__DOM_H__, LBL_IK_F2A, h1c, (y_r, pk_dh(e_r), ct_ei)) in
  let h2b_i = mix_h(__DOM_H__, LBL_MODE, h2a_i, MODE_PSK) in
  let ss_ei_i = kem_dec(ct_ei, ek_i) in
  let ck2a_i = mix_k(mix_k(mix_k(mix_k(mix_k(ck1b, TAG_CPACE, k_cpace), TAG_IK_EE, dh_pub(pk_dh(e_i), pk_dh(e_r))), TAG_IK_SE, dh_pub(pk_dh(is0), pk_dh(e_r))), TAG_IK_KE, ss_ei_i), TAG_SYM, k_sym) in
  let k_f2pre_i = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a_i, h2b_i) in
  let (ct_si_i : bitstring, f2_inner_i : bitstring) = aead_dec_hs(f2_outer, k_f2pre_i, __DOM_CTX_HS__, LBL_IK_F2PRE) in
  let ss_si_i = kem_dec(ct_si_i, is1) in
  let ck_fin_i = mix_k(ck2a_i, TAG_IK_KSI, ss_si_i) in
  let h2s_i = mix_h(__DOM_H__, LBL_IK_F2S, h2b_i, ct_si_i) in
  let k_f2post_i = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin_i, h2s_i) in
  let cf_ok = aead_verify_cf(f2_inner_i, k_f2post_i, __DOM_CTX_HS__, LBL_IK_F2POST, hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin_i, h2s_i)) in
  let h_fin_i = mix_h(__DOM_H__, LBL_IK_F2C, h2s_i, f2_outer) in
  let ki2r_i = hkdf_tr(__DOM_TR_I2R__, ck_fin_i, h_fin_i) in
  let ct_tr = aead_enc(ki2r_i, TAG_TR_I2R, m_i2r) in
  out(c, ct_tr);

  let ki2r_r = hkdf_tr(__DOM_TR_I2R__, ck_fin_r, h_fin_r) in
  let kr2i_r = hkdf_tr(__DOM_TR_R2I__, ck_fin_r, h_fin_r) in
  let pt_tr = aead_dec(ct_tr, ki2r_r, TAG_TR_I2R) in
  event RespConfirmed(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r_r, kr2i_r);
  out(c, aead_enc(kr2i_r, TAG_TR_R2I, m_r2i))
`

func checkCascadeIKSSA(fam *ir.FamilyIR) error {
	return verifyCascadeIKContract(fam, false)
}

func emitCascadeIK(prog *ir.ProgramIR, crqc bool) (string, error) {
	fam, err := requireFamily(prog, "cascade_pqs")
	if err != nil {
		return "", err
	}
	if err := checkCascadeIKSSA(fam); err != nil {
		return "", err
	}
	dc, err := requireDomains(fam,
		"id", "h0", "ck0", "h", "k", "confirm", "ctx_handshake", "psk_salt", "sym", "tr_i2r", "tr_r2i",
	)
	if err != nil {
		return "", err
	}
	consts := []string{
		dc["id"], dc["h0"], dc["ck0"], dc["h"], dc["k"], dc["confirm"], dc["ctx_handshake"],
		dc["psk_salt"], dc["sym"], dc["tr_i2r"], dc["tr_r2i"],
		"HDR_IK", "MODE_NOPSK", "ZERO_PSK",
		"TAG_CK0", "TAG_PSK_EX", "TAG_SYM", "TAG_IK_ES", "TAG_IK_KSR",
		"TAG_IK_EE", "TAG_IK_SE", "TAG_IK_KE", "TAG_IK_KSI", "TAG_TR_I2R", "TAG_TR_R2I",
		"LBL_IK_F1A", "LBL_IK_F1O", "LBL_IK_F1B", "LBL_IK_F1I", "LBL_IK_F1C",
		"LBL_IK_F2A", "LBL_MODE", "LBL_IK_F2PRE", "LBL_IK_F2S", "LBL_IK_F2POST", "LBL_IK_F2C", "ROLE_R1",
	}
	dhDecl := pvDHStandardDecl
	tmpl := pvV3IKNormalFSTemplate
	summary := "CascadePQS v3 Pattern IK normal hybrid forward secrecy"
	if crqc {
		consts = append(consts, "PEER_HONEST", "PEER_DISHONEST")
		dhDecl = pvDHCRQCDecl
		tmpl = pvV3IKCRQCTemplate
		summary = "CascadePQS v3 Pattern IK CRQC + bidirectional PQ KCI"
	}
	hdr := pvV3HandshakeHeader(v3HeaderSpec{
		summary:   summary,
		dhDecl:    dhDecl,
		extraAEAD: pvV3AEADHSDecl + pvV3AEADCFDecl,
	}, fam.GoFiles)
	return replacePQSBaseDomains(fmt.Sprintf(tmpl, hdr), ir.ConstDecl(consts...), dc), nil
}

func emitCascadeIKWeakPSK(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	fam, err := requireFamily(prog, "cascade_pqs")
	if err != nil {
		return "", err
	}
	if err := checkCascadeIKSSA(fam); err != nil {
		return "", err
	}
	dc, err := requireDomains(fam,
		"h0", "ck0", "h", "k", "confirm", "ctx_handshake",
		"psk_salt", "cpace", "sym", "cpace_ci", "cpace_ad", "tr_i2r", "tr_r2i",
	)
	if err != nil {
		return "", err
	}
	consts := []string{
		dc["h0"], dc["ck0"], dc["h"], dc["k"], dc["confirm"], dc["ctx_handshake"],
		dc["psk_salt"], dc["cpace"], dc["sym"], dc["cpace_ci"], dc["cpace_ad"], dc["tr_i2r"], dc["tr_r2i"],
		"HDR_IK", "CTX_APP", "MODE_PSK",
		"TAG_CK0", "TAG_PSK_EX", "TAG_CPACE", "TAG_SYM", "TAG_IK_ES", "TAG_IK_KSR",
		"TAG_IK_EE", "TAG_IK_SE", "TAG_IK_KE", "TAG_IK_KSI", "TAG_TR_I2R", "TAG_TR_R2I",
		"LBL_IK_F1A", "LBL_IK_F1O", "LBL_IK_F1B", "LBL_IK_F1I", "LBL_IK_F1C",
		"LBL_IK_F2A", "LBL_MODE", "LBL_IK_F2PRE", "LBL_IK_F2S", "LBL_IK_F2POST", "LBL_IK_F2C", "ROLE_R1",
	}
	hdr := pvV3HandshakeHeader(v3HeaderSpec{
		summary:   "CascadePQS v3 Pattern IK weak-PSK resistance",
		dhDecl:    pvDHCRQCDecl,
		extraAEAD: pvV3AEADHSDecl + pvV3AEADCFDecl,
		extraBody: pvV3CPaceCRQCDecl,
	}, fam.GoFiles)
	return replacePQSCPaceDomains(fmt.Sprintf(pvV3IKWeakPSKTemplate, hdr), ir.ConstDecl(consts...), dc), nil
}
