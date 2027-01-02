package emit

import (
	"fmt"
	"strings"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/ir"
)

func cascadeXXEmitters() []scenarioEmitter {
	return []scenarioEmitter{
		{
			spec: ir.ScenarioSpec{
				Name: "cascade_v3_xx_normal_fs", Family: "cascade_pqs", Topology: "pqs_xx_4role",
				DHEncoding: ir.DHEquational, TranscriptDigest: "cmt4_plaintext", AllowPhase: true, Phase1Leak: "is0,is1,rs0,rs1",
				AcceptanceEvents: []string{"InitAccepted", "RespConfirmed"}, ExpectedTrues: 4,
			},
			emit: func(p *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) { return emitCascadeXX(p, xxModeNormalFS) },
		},
		{
			spec: ir.ScenarioSpec{
				Name: "cascade_v3_xx_crqc_stage0", Family: "cascade_pqs", Topology: "pqs_xx_4role",
				DHEncoding: ir.DHPub, AllowPhase: true, Phase1Leak: "is1,rs1",
				AcceptanceEvents: []string{"InitAccepted", "RespConfirmed"}, ExpectedTrues: 4,
			},
			emit: func(p *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) { return emitCascadeXX(p, xxModeCRQC) },
		},
		{
			spec: ir.ScenarioSpec{
				Name: "cascade_v3_xx_pq1_broken", Family: "cascade_pqs", Topology: "pqs_xx_4role",
				DHEncoding: ir.DHEquational, PQ1Broken: true, AllowPhase: true, Phase1Leak: "is0,is1,rs0,rs1",
				AcceptanceEvents: []string{"InitAccepted", "RespConfirmed"}, ExpectedTrues: 4,
			},
			emit: func(p *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) { return emitCascadeXX(p, xxModePQ1Broken) },
		},
		{
			spec: ir.ScenarioSpec{
				Name: "cascade_v3_xx_weakpsk", Family: "cascade_pqs", Topology: "pqs_weakpsk_single",
				DHEncoding: ir.DHPub, AcceptanceEvents: []string{"RespConfirmed"}, ExpectedTrues: 1,
			},
			emit: emitCascadeXXWeakPSK,
		},
		{
			spec: ir.ScenarioSpec{
				Name: "cascade_v3_xx_weakpsk_active", Family: "cascade_pqs", Topology: "pqs_xx_2role",
				DHEncoding: ir.DHEquational, AcceptanceEvents: []string{"RespConfirmed"}, ExpectedTrues: 1,
			},
			emit: emitCascadeXXWeakPSKActive,
		},
		{
			spec: ir.ScenarioSpec{
				Name: "cascade_v3_xx_auth_before_decaps", Family: "cascade_pqs", Topology: "pqs_xx_2role",
				DHEncoding: ir.DHEquational, AllowPhase: true, Phase1Leak: "is0,is1,rs0,rs1",
				AcceptanceEvents: []string{"InitAccepted", "RespConfirmed"},
				RequiredGuards:   []string{"canDecapsXXStaticCore"},
				ExpectedTrues:    3,
			},
			emit: emitCascadeXXAuthBeforeDecaps,
		},
	}
}

type xxMode uint8

const (
	xxModeNormalFS xxMode = iota
	xxModeCRQC
	xxModePQ1Broken
)

const pvV3XXTemplate = `%s
(* SSA-extracted CascadePQS v3 Pattern XX: cumulative mix_h transcript chain
   (h0 -> xx.f1 -> xx.f2a -> mode -> xx.f2c -> xx.f3a -> xx.f3b -> xx.f4),
   __TRANSCRIPT_BINDING_DOC__, and NOPSK k_sym derived from ZERO_PSK. *)
__CONST_DECL__

nounif d : bitstring, t : bitstring; attacker(hkdf_psk_prk(d, t, ZERO_PSK)).
nounif d : bitstring, d2 : bitstring, t2 : bitstring, t : bitstring; attacker(hkdf_bs(d, hkdf_psk_prk(d2, t2, ZERO_PSK), t)).

free m_i2r : bitstring [private].
free m_r2i : bitstring [private].
free pub_msg : bitstring.

event RespFinished(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event InitAccepted(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event RespConfirmed(dh_pk, kem_pk, dh_pk, kem_pk, key, key).

query ipk0 : dh_pk, ipk1 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, k1 : key, k2 : key;
  attacker(m_i2r);
  attacker(m_r2i);
  event(InitAccepted(ipk0, ipk1, rpk0, rpk1, k1, k2)) ==> event(RespFinished(ipk0, ipk1, rpk0, rpk1, k1, k2));
  event(RespConfirmed(ipk0, ipk1, rpk0, rpk1, k1, k2)) ==> event(InitAccepted(ipk0, ipk1, rpk0, rpk1, k1, k2)).

let Initiator(is0 : dh_sk, is1 : kem_sk, exp_rpk0 : dh_pk, exp_rpk1 : kem_pk, peer_kind : bitstring) =
  new e_i : dh_sk;
  new ek_i : kem_sk;
%s  new r_sr : kem_rand;
%s  let prk_zero = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, ZERO_PSK) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_zero, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let h1 = mix_h(__DOM_H__, LBL_XX_F1, h0, (HDR_XX, pk_dh(e_i), kem_pk_of(ek_i))) in
  out(c, (HDR_XX, pk_dh(e_i), kem_pk_of(ek_i)));

  (* Flight 2 *)
  in(c, (e_r : dh_pk, ct_ei : bitstring, f2_ct : bitstring));
  let h2a = mix_h(__DOM_H__, LBL_XX_F2A, h1, (e_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
  let ss_ee = __INIT_EE__ in
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let ck1 = mix_k(mix_k(mix_k(ck0, TAG_XX_EE, ss_ee), TAG_XX_KE, ss_ei), TAG_SYM, k_sym) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let (rpk0 : dh_pk, rpk1 : kem_pk) = aead_dec_2cf(f2_ct, k_hyb1, __DOM_CTX_HS__, LBL_XX_F2, hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b)) in
  if rpk0 = exp_rpk0 && rpk1 = exp_rpk1 then
  let h2c = mix_h(__DOM_H__, LBL_XX_F2C, h2b, __INIT_H2C__) in

  (* Flight 3: Block 3A then Block 3B *)
  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2c) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let block3a = aead_enc_hs(k_hyb2, __DOM_CTX_HS__, LBL_XX_F3A, ct_sr) in
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h2c, __INIT_H3A__) in
  let ss_es = __INIT_ES__ in
  let ck2 = mix_k(mix_k(ck1, TAG_XX_ES, ss_es), TAG_XX_KSR, ss_sr) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2, h3a) in
  let conf_i = hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2, h3a) in
  let block3b = aead_enc_2cf(k_hyb2a, __DOM_CTX_HS__, LBL_XX_F3B, pk_dh(is0), kem_pk_of(is1), conf_i) in
  let h3b = mix_h(__DOM_H__, LBL_XX_F3B, h3a, __INIT_H3B__) in
  out(c, (block3a, block3b));

  (* Flight 4 *)
  in(c, f4_ct : bitstring);
  let k_hyb3 = hkdf_k(__DOM_K__, LBL_XX_F4, ck2, h3b) in
  let ct_si = aead_dec_1cf(f4_ct, k_hyb3, __DOM_CTX_HS__, LBL_XX_F4, hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2, h3b)) in
  let h4 = mix_h(__DOM_H__, LBL_XX_F4, h3b, __INIT_H4__) in
  let ss_se = __INIT_SE__ in
  let ss_si = kem_dec(ct_si, is1) in
  let ck_fin = mix_k(mix_k(ck2, TAG_XX_SE, ss_se), TAG_XX_KSI, ss_si) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h4) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h4) in
  if peer_kind = PEER_HONEST then
    (event InitAccepted(pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
     out(c, aead_enc(ki2r, TAG_TR_I2R, m_i2r)))
  else
    out(c, aead_enc(ki2r, TAG_TR_I2R, pub_msg)).

let Responder(rs0 : dh_sk, rs1 : kem_sk, exp_ipk0 : dh_pk, exp_ipk1 : kem_pk, peer_kind : bitstring) =
  new e_r : dh_sk;
  new r_ei : kem_rand;
%s  new r_si : kem_rand;
%s  let prk_zero = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, ZERO_PSK) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_zero, TAG_SYM) in
  in(c, (=HDR_XX, e_i_pub : dh_pk, ek_i_pub : kem_pk));
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let h1 = mix_h(__DOM_H__, LBL_XX_F1, h0, (HDR_XX, e_i_pub, ek_i_pub)) in

  (* Flight 2 *)
  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2a = mix_h(__DOM_H__, LBL_XX_F2A, h1, (pk_dh(e_r), ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
  let ss_ee = __RESP_EE__ in
  let ck1 = mix_k(mix_k(mix_k(ck0, TAG_XX_EE, ss_ee), TAG_XX_KE, ss_ei), TAG_SYM, k_sym) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b) in
  let f2_ct = aead_enc_2cf(k_hyb1, __DOM_CTX_HS__, LBL_XX_F2, pk_dh(rs0), kem_pk_of(rs1), conf_r) in
  let h2c = mix_h(__DOM_H__, LBL_XX_F2C, h2b, __RESP_H2C__) in
  out(c, (pk_dh(e_r), ct_ei, f2_ct));

  (* Flight 3 *)
  in(c, (block3a : bitstring, block3b : bitstring));
  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2c) in
  let ct_sr = aead_dec_hs(block3a, k_hyb2, __DOM_CTX_HS__, LBL_XX_F3A) in
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h2c, __RESP_H3A__) in
  let ss_es = __RESP_ES__ in
  let ss_sr = kem_dec(ct_sr, rs1) in
  let ck2 = mix_k(mix_k(ck1, TAG_XX_ES, ss_es), TAG_XX_KSR, ss_sr) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2, h3a) in
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec_2cf(block3b, k_hyb2a, __DOM_CTX_HS__, LBL_XX_F3B, hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2, h3a)) in
  if ipk0 = exp_ipk0 && ipk1 = exp_ipk1 then
  let h3b = mix_h(__DOM_H__, LBL_XX_F3B, h3a, __RESP_H3B__) in

  (* Flight 4 *)
  let k_hyb3 = hkdf_k(__DOM_K__, LBL_XX_F4, ck2, h3b) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  let conf_r2 = hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2, h3b) in
  let f4_ct = aead_enc_1cf(k_hyb3, __DOM_CTX_HS__, LBL_XX_F4, ct_si, conf_r2) in
  let h4 = mix_h(__DOM_H__, LBL_XX_F4, h3b, __RESP_H4__) in
  let ss_se = __RESP_SE__ in
  let ck_fin = mix_k(mix_k(ck2, TAG_XX_SE, ss_se), TAG_XX_KSI, ss_si) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h4) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h4) in
  if peer_kind = PEER_HONEST then
    (event RespFinished(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
     out(c, f4_ct);
     in(c, ct_i2r : bitstring);
     let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
     event RespConfirmed(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
     out(c, aead_enc(kr2i, TAG_TR_R2I, m_r2i)))
  else
    (out(c, f4_ct);
     in(c, ct_i2r : bitstring);
     let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
     out(c, aead_enc(kr2i, TAG_TR_R2I, pub_msg))).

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
  out(c, (pk_dh(is0), kem_pk_of(is1), pk_dh(rs0), kem_pk_of(rs1)));
  out(c, (ds0, ds1, pk_dh(ds0), kem_pk_of(ds1)));
%s  (
    (!Initiator(is0, is1, pk_dh(rs0), kem_pk_of(rs1), PEER_HONEST)) |
    (!Initiator(is0, is1, pk_dh(ds0), kem_pk_of(ds1), PEER_DISHONEST)) |
    (!Responder(rs0, rs1, pk_dh(is0), kem_pk_of(is1), PEER_HONEST)) |
    (!Responder(rs0, rs1, pk_dh(ds0), kem_pk_of(ds1), PEER_DISHONEST)) |
    (phase 1; out(c, %s))
  )
`

const pvV3XXAuthBeforeDecapsTemplate = `%s
(* SSA-extracted CascadePQS v3 Pattern XX auth-before-decaps (canDecapsXXStaticCore):
   cumulative mix_h chain with wire-ciphertext binding and CPace-decaf448 PSK. *)
__CONST_DECL__

free psk : bitstring [private].
free m_i2r : bitstring [private].

event InitBlock3ASent(cpace_pt, kem_pk, cpace_pt, bitstring, dh_pk, bitstring, dh_pk, kem_pk).
event RespStaticDecaps(cpace_pt, kem_pk, cpace_pt, bitstring, dh_pk, bitstring, dh_pk, kem_pk).
event InitAccepted(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event RespConfirmed(dh_pk, kem_pk, dh_pk, kem_pk, key, key).

query yi : cpace_pt, eki : kem_pk, yr : cpace_pt, ctei : bitstring, ei : dh_pk, ctsr : bitstring, ipk0 : dh_pk, ipk1 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, k1 : key, k2 : key;
  attacker(m_i2r);
  inj-event(RespStaticDecaps(yi, eki, yr, ctei, ei, ctsr, rpk0, rpk1)) ==> inj-event(InitBlock3ASent(yi, eki, yr, ctei, ei, ctsr, rpk0, rpk1));
  event(RespConfirmed(ipk0, ipk1, rpk0, rpk1, k1, k2)) ==> event(InitAccepted(ipk0, ipk1, rpk0, rpk1, k1, k2)).

let Initiator(is0 : dh_sk, is1 : kem_sk, rpk0_exp : dh_pk, rpk1_exp : kem_pk) =
  new x_i : dh_sk;
  new e_i : dh_sk;
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let prk_psk = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, psk) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let sid = (HDR_XX, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let y_i = cpace_pub(gen, x_i) in
  let h1 = mix_h(__DOM_H__, LBL_XX_F1, h0, (HDR_XX, y_i, kem_pk_of(ek_i))) in
  out(c, (HDR_XX, y_i, kem_pk_of(ek_i)));

  in(c, (y_r : cpace_pt, ct_ei : bitstring, f2_ct : bitstring));
  let h2a = mix_h(__DOM_H__, LBL_XX_F2A, h1, (y_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_PSK) in
  let z_cp = cpace_dh(x_i, y_r) in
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
  event InitBlock3ASent(y_i, kem_pk_of(ek_i), y_r, ct_ei, pk_dh(e_i), ct_sr, rpk0, rpk1);
  let block3a = aead_enc_hs(k_hyb2, __DOM_CTX_HS__, LBL_XX_F3A, (pk_dh(e_i), ct_sr)) in
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h2c, block3a) in
  let ck2 = mix_k(mix_k(mix_k(ck1, TAG_XX_ES, dh(e_i, rpk0)), TAG_XX_EE, dh(e_i, e_r)), TAG_XX_KSR, ss_sr) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2, h3a) in
  let conf_i = hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2, h3a) in
  let block3b = aead_enc_2cf(k_hyb2a, __DOM_CTX_HS__, LBL_XX_F3B, pk_dh(is0), kem_pk_of(is1), conf_i) in
  let h3b = mix_h(__DOM_H__, LBL_XX_F3B, h3a, block3b) in
  out(c, (block3a, block3b));

  in(c, f4_ct : bitstring);
  let k_hyb3 = hkdf_k(__DOM_K__, LBL_XX_F4, ck2, h3b) in
  let ct_si = aead_dec_1cf(f4_ct, k_hyb3, __DOM_CTX_HS__, LBL_XX_F4, hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2, h3b)) in
  let h4 = mix_h(__DOM_H__, LBL_XX_F4, h3b, f4_ct) in
  let ss_si = kem_dec(ct_si, is1) in
  let ck_fin = mix_k(mix_k(ck2, TAG_XX_SE, dh(is0, e_r)), TAG_XX_KSI, ss_si) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h4) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h4) in
  event InitAccepted(pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
  out(c, aead_enc(ki2r, TAG_TR_I2R, m_i2r)).

let Responder(rs0 : dh_sk, rs1 : kem_sk, ipk0_exp : dh_pk, ipk1_exp : kem_pk) =
  new x_r : dh_sk;
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  let prk_psk = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, psk) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  in(c, (=HDR_XX, y_i : cpace_pt, ek_i_pub : kem_pk));
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let h1 = mix_h(__DOM_H__, LBL_XX_F1, h0, (HDR_XX, y_i, ek_i_pub)) in
  let sid = (HDR_XX, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let y_r = cpace_pub(gen, x_r) in
  let z_cp = cpace_dh(x_r, y_i) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2a = mix_h(__DOM_H__, LBL_XX_F2A, h1, (y_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_PSK) in
  let ck1 = mix_k(mix_k(mix_k(ck0, TAG_CPACE, k_cpace), TAG_XX_KE, ss_ei), TAG_SYM, k_sym) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b) in
  let f2_ct = aead_enc_3cf(k_hyb1, __DOM_CTX_HS__, LBL_XX_F2, pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1), conf_r) in
  let h2c = mix_h(__DOM_H__, LBL_XX_F2C, h2b, f2_ct) in
  out(c, (y_r, ct_ei, f2_ct));

  in(c, (block3a : bitstring, block3b : bitstring));
  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2c) in
  (* Verify Block3A BEFORE calling static PQ Decaps(rs1, ct_sr) *)
  let (e_i_pub : dh_pk, ct_sr : bitstring) = aead_dec_hs(block3a, k_hyb2, __DOM_CTX_HS__, LBL_XX_F3A) in
  event RespStaticDecaps(y_i, ek_i_pub, y_r, ct_ei, e_i_pub, ct_sr, pk_dh(rs0), kem_pk_of(rs1));
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h2c, block3a) in
  let ss_sr = kem_dec(ct_sr, rs1) in
  let ck2 = mix_k(mix_k(mix_k(ck1, TAG_XX_ES, dh(rs0, e_i_pub)), TAG_XX_EE, dh(e_r, e_i_pub)), TAG_XX_KSR, ss_sr) in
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
  let ck_fin = mix_k(mix_k(ck2, TAG_XX_SE, dh(e_r, ipk0)), TAG_XX_KSI, ss_si) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h4) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h4) in
  out(c, f4_ct);

  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
  event RespConfirmed(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i).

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

const pvV3XXWeakPSKTemplate = `%s
(* SSA-extracted CascadePQS v3 Pattern XX passive HNDL CRQC offline-dictionary resistance
   with cumulative mix_h chain and wire-ciphertext binding. *)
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
  new r_ei : kem_rand;
  new r_sr : kem_rand;
  new r_si : kem_rand;
  out(c, (is0, rs0, x_i, e_i, x_r, e_r, pk_dh(is0), kem_pk_of(is1), pk_dh(rs0), kem_pk_of(rs1)));

  let prk_psk = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, psk) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let sid = (HDR_XX, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in

  let y_i = cpace_pt_of(x_i) in
  let h1 = mix_h(__DOM_H__, LBL_XX_F1, h0, (HDR_XX, y_i, kem_pk_of(ek_i))) in
  out(c, (HDR_XX, y_i, kem_pk_of(ek_i)));

  let y_r = cpace_pt_of(x_r) in
  let z_cp = cpace_dh_crqc(gen, y_i, y_r) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ct_ei = kem_ct(kem_pk_of(ek_i), r_ei) in
  let ss_ei = kem_ss(kem_pk_of(ek_i), r_ei) in
  let h2a = mix_h(__DOM_H__, LBL_XX_F2A, h1, (y_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_PSK) in
  let ck1 = mix_k(mix_k(mix_k(ck0, TAG_CPACE, k_cpace), TAG_XX_KE, ss_ei), TAG_SYM, k_sym) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b) in
  let f2_ct = aead_enc_3cf(k_hyb1, __DOM_CTX_HS__, LBL_XX_F2, pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1), conf_r) in
  let h2c = mix_h(__DOM_H__, LBL_XX_F2C, h2b, f2_ct) in
  out(c, (y_r, ct_ei, f2_ct));

  let ss_ei_i = kem_dec(ct_ei, ek_i) in
  let ck1_i = mix_k(mix_k(mix_k(ck0, TAG_CPACE, k_cpace), TAG_XX_KE, ss_ei_i), TAG_SYM, k_sym) in
  let k_hyb1_i = hkdf_k(__DOM_K__, LBL_XX_F2, ck1_i, h2b) in
  let (e_r_pub : dh_pk, rpk0 : dh_pk, rpk1 : kem_pk) = aead_dec_3cf(f2_ct, k_hyb1_i, __DOM_CTX_HS__, LBL_XX_F2, hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1_i, h2b)) in
  if rpk0 = pk_dh(rs0) && rpk1 = kem_pk_of(rs1) then
  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1_i, h2c) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let block3a = aead_enc_hs(k_hyb2, __DOM_CTX_HS__, LBL_XX_F3A, (pk_dh(e_i), ct_sr)) in
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h2c, block3a) in
  let ck2_i = mix_k(mix_k(mix_k(ck1_i, TAG_XX_ES, dh_pub(pk_dh(e_i), rpk0)), TAG_XX_EE, dh_pub(pk_dh(e_i), e_r_pub)), TAG_XX_KSR, ss_sr) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2_i, h3a) in
  let conf_i = hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2_i, h3a) in
  let block3b = aead_enc_2cf(k_hyb2a, __DOM_CTX_HS__, LBL_XX_F3B, pk_dh(is0), kem_pk_of(is1), conf_i) in
  let h3b = mix_h(__DOM_H__, LBL_XX_F3B, h3a, block3b) in
  out(c, (block3a, block3b));

  let k_hyb2_r = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2c) in
  let (e_i_pub : dh_pk, ct_sr_r : bitstring) = aead_dec_hs(block3a, k_hyb2_r, __DOM_CTX_HS__, LBL_XX_F3A) in
  let ss_sr_r = kem_dec(ct_sr_r, rs1) in
  let ck2_r = mix_k(mix_k(mix_k(ck1, TAG_XX_ES, dh_pub(e_i_pub, pk_dh(rs0))), TAG_XX_EE, dh_pub(e_i_pub, pk_dh(e_r))), TAG_XX_KSR, ss_sr_r) in
  let k_hyb2a_r = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2_r, h3a) in
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec_2cf(block3b, k_hyb2a_r, __DOM_CTX_HS__, LBL_XX_F3B, hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2_r, h3a)) in
  let k_hyb3_r = hkdf_k(__DOM_K__, LBL_XX_F4, ck2_r, h3b) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  let conf_r2 = hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2_r, h3b) in
  let f4_ct = aead_enc_1cf(k_hyb3_r, __DOM_CTX_HS__, LBL_XX_F4, ct_si, conf_r2) in
  let h4 = mix_h(__DOM_H__, LBL_XX_F4, h3b, f4_ct) in
  out(c, f4_ct);

  let k_hyb3_i = hkdf_k(__DOM_K__, LBL_XX_F4, ck2_i, h3b) in
  let ct_si_i = aead_dec_1cf(f4_ct, k_hyb3_i, __DOM_CTX_HS__, LBL_XX_F4, hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2_i, h3b)) in
  let ss_si_i = kem_dec(ct_si_i, is1) in
  let ck_fin_i = mix_k(mix_k(ck2_i, TAG_XX_SE, dh_pub(pk_dh(is0), e_r_pub)), TAG_XX_KSI, ss_si_i) in
  let ki2r_i = hkdf_tr(__DOM_TR_I2R__, ck_fin_i, h4) in
  let ct_tr = aead_enc(ki2r_i, TAG_TR_I2R, m_i2r) in
  out(c, ct_tr);

  let ck_fin_r = mix_k(mix_k(ck2_r, TAG_XX_SE, dh_pub(ipk0, pk_dh(e_r))), TAG_XX_KSI, ss_si) in
  let ki2r_r = hkdf_tr(__DOM_TR_I2R__, ck_fin_r, h4) in
  let kr2i_r = hkdf_tr(__DOM_TR_R2I__, ck_fin_r, h4) in
  let pt_tr = aead_dec(ct_tr, ki2r_r, TAG_TR_I2R) in
  event RespConfirmed(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r_r, kr2i_r);
  out(c, aead_enc(kr2i_r, TAG_TR_R2I, m_r2i))
`

const pvV3XXWeakPSKActiveTemplate = `%s
(* SSA-extracted CascadePQS v3 Pattern XX active classical-CPace offline-dictionary
   resistance with cumulative mix_h chain and wire-ciphertext binding. *)
__CONST_DECL__

free psk : bitstring [private].
free m_i2r : bitstring [private].
free m_r2i : bitstring [private].

event RespConfirmed(dh_pk, kem_pk, dh_pk, kem_pk, key, key).

weaksecret psk.

let Initiator(is0 : dh_sk, is1 : kem_sk, exp_rpk0 : dh_pk, exp_rpk1 : kem_pk) =
  new x_i : dh_sk;
  new e_i : dh_sk;
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let prk_psk = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, psk) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let sid = (HDR_XX, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let y_i = cpace_pub(gen, x_i) in
  let h1 = mix_h(__DOM_H__, LBL_XX_F1, h0, (HDR_XX, y_i, kem_pk_of(ek_i))) in
  out(c, (HDR_XX, y_i, kem_pk_of(ek_i)));

  in(c, (y_r : cpace_pt, ct_ei : bitstring, f2_ct : bitstring));
  let h2a = mix_h(__DOM_H__, LBL_XX_F2A, h1, (y_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_PSK) in
  let z_cp = cpace_dh(x_i, y_r) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let ck1 = mix_k(mix_k(mix_k(ck0, TAG_CPACE, k_cpace), TAG_XX_KE, ss_ei), TAG_SYM, k_sym) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let (e_r : dh_pk, rpk0 : dh_pk, rpk1 : kem_pk) = aead_dec_3cf(f2_ct, k_hyb1, __DOM_CTX_HS__, LBL_XX_F2, hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b)) in
  if rpk0 = exp_rpk0 && rpk1 = exp_rpk1 then
  let h2c = mix_h(__DOM_H__, LBL_XX_F2C, h2b, f2_ct) in
  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2c) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let block3a = aead_enc_hs(k_hyb2, __DOM_CTX_HS__, LBL_XX_F3A, (pk_dh(e_i), ct_sr)) in
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h2c, block3a) in
  let ck2 = mix_k(mix_k(mix_k(ck1, TAG_XX_ES, dh(e_i, rpk0)), TAG_XX_EE, dh(e_i, e_r)), TAG_XX_KSR, ss_sr) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2, h3a) in
  let conf_i = hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2, h3a) in
  let block3b = aead_enc_2cf(k_hyb2a, __DOM_CTX_HS__, LBL_XX_F3B, pk_dh(is0), kem_pk_of(is1), conf_i) in
  let h3b = mix_h(__DOM_H__, LBL_XX_F3B, h3a, block3b) in
  out(c, (block3a, block3b));

  in(c, f4_ct : bitstring);
  let k_hyb3 = hkdf_k(__DOM_K__, LBL_XX_F4, ck2, h3b) in
  let ct_si = aead_dec_1cf(f4_ct, k_hyb3, __DOM_CTX_HS__, LBL_XX_F4, hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2, h3b)) in
  let h4 = mix_h(__DOM_H__, LBL_XX_F4, h3b, f4_ct) in
  let ss_si = kem_dec(ct_si, is1) in
  let ck_fin = mix_k(mix_k(ck2, TAG_XX_SE, dh(is0, e_r)), TAG_XX_KSI, ss_si) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h4) in
  out(c, aead_enc(ki2r, TAG_TR_I2R, m_i2r)).

let Responder(rs0 : dh_sk, rs1 : kem_sk, exp_ipk0 : dh_pk, exp_ipk1 : kem_pk) =
  new x_r : dh_sk;
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  let prk_psk = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, psk) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  in(c, (=HDR_XX, y_i : cpace_pt, ek_i_pub : kem_pk));
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let h1 = mix_h(__DOM_H__, LBL_XX_F1, h0, (HDR_XX, y_i, ek_i_pub)) in
  let sid = (HDR_XX, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let y_r = cpace_pub(gen, x_r) in
  let z_cp = cpace_dh(x_r, y_i) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2a = mix_h(__DOM_H__, LBL_XX_F2A, h1, (y_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_PSK) in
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
  let ck2 = mix_k(mix_k(mix_k(ck1, TAG_XX_ES, dh(rs0, e_i_pub)), TAG_XX_EE, dh(e_r, e_i_pub)), TAG_XX_KSR, ss_sr) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2, h3a) in
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec_2cf(block3b, k_hyb2a, __DOM_CTX_HS__, LBL_XX_F3B, hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2, h3a)) in
  if ipk0 = exp_ipk0 && ipk1 = exp_ipk1 then
  let h3b = mix_h(__DOM_H__, LBL_XX_F3B, h3a, block3b) in
  let k_hyb3 = hkdf_k(__DOM_K__, LBL_XX_F4, ck2, h3b) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  let conf_r2 = hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2, h3b) in
  let f4_ct = aead_enc_1cf(k_hyb3, __DOM_CTX_HS__, LBL_XX_F4, ct_si, conf_r2) in
  let h4 = mix_h(__DOM_H__, LBL_XX_F4, h3b, f4_ct) in
  let ck_fin = mix_k(mix_k(ck2, TAG_XX_SE, dh(e_r, ipk0)), TAG_XX_KSI, ss_si) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h4) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h4) in
  out(c, f4_ct);

  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
  event RespConfirmed(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, aead_enc(kr2i, TAG_TR_R2I, m_r2i)).

process
  new is0 : dh_sk;
  new is1 : kem_sk;
  new rs0 : dh_sk;
  new rs1 : kem_sk;
  out(c, (pk_dh(is0), kem_pk_of(is1), pk_dh(rs0), kem_pk_of(rs1)));
  (Initiator(is0, is1, pk_dh(rs0), kem_pk_of(rs1)) | Responder(rs0, rs1, pk_dh(is0), kem_pk_of(is1)))
`

func checkCascadeXXSSA(fam *ir.FamilyIR) error {
	return verifyCascadeXXContract(fam)
}

func emitCascadeXX(prog *ir.ProgramIR, mode xxMode) (string, error) {
	fam, err := requireFamily(prog, "cascade_pqs")
	if err != nil {
		return "", err
	}
	if err := checkCascadeXXSSA(fam); err != nil {
		return "", err
	}
	dc, err := requireDomains(fam,
		"id", "h0", "ck0", "h", "k", "confirm", "ctx_handshake", "psk_salt", "sym", "tr_i2r", "tr_r2i",
	)
	if err != nil {
		return "", err
	}
	dhDecl, phase1Leak, leaks := xxModeConfig(mode)
	consts := []string{
		dc["id"], dc["h0"], dc["ck0"], dc["h"], dc["k"], dc["confirm"], dc["ctx_handshake"],
		dc["psk_salt"], dc["sym"], dc["tr_i2r"], dc["tr_r2i"],
		"HDR_XX", "MODE_NOPSK", "ZERO_PSK", "PEER_HONEST", "PEER_DISHONEST",
		"TAG_CK0", "TAG_PSK_EX", "TAG_SYM", "TAG_XX_EE", "TAG_XX_KE", "TAG_XX_ES",
		"TAG_XX_KSR", "TAG_XX_SE", "TAG_XX_KSI", "TAG_TR_I2R", "TAG_TR_R2I",
		"LBL_XX_F1", "LBL_XX_F2A", "LBL_MODE", "LBL_XX_F2", "LBL_XX_F2C", "LBL_XX_F3A", "LBL_XX_F3B", "LBL_XX_F4",
		"ROLE_R1", "ROLE_I1", "ROLE_R2",
	}
	hdr := pvV3HandshakeHeader(v3HeaderSpec{
		summary:   "CascadePQS v3 Pattern XX handshake",
		dhDecl:    dhDecl,
		extraAEAD: pvV3AEADHSDecl + pvV3AEAD2CFDecl + pvV3AEAD1CFDecl,
	}, fam.GoFiles)
	body := fmt.Sprintf(pvV3XXTemplate, hdr, leaks[0], leaks[1], leaks[2], leaks[3], leaks[4], phase1Leak)
	body = replaceXXDH(body, mode == xxModeCRQC)
	body = replaceXXTranscriptInputs(body, mode == xxModeNormalFS)
	return replacePQSBaseDomains(body, ir.ConstDecl(consts...), dc), nil
}

func xxModeConfig(mode xxMode) (dhDecl, phase1Leak string, leaks [5]string) {
	dhDecl = pvDHStandardDecl
	phase1Leak = "(is0, is1, rs0, rs1)"
	if mode == xxModeCRQC {
		dhDecl = pvDHCRQCDecl
		phase1Leak = "(is1, rs1)"
	}
	if mode == xxModePQ1Broken {
		leaks = [5]string{
			"  out(c, ek_i);\n", "  out(c, r_sr);\n",
			"  out(c, r_ei);\n", "  out(c, r_si);\n",
			"  out(c, (is1, rs1));\n",
		}
	}
	return dhDecl, phase1Leak, leaks
}

func replaceXXDH(body string, crqc bool) string {
	if crqc {
		return strings.NewReplacer(
			"__INIT_EE__", "dh_pub(pk_dh(e_i), e_r)",
			"__INIT_ES__", "dh_pub(pk_dh(e_i), rpk0)",
			"__INIT_SE__", "dh_pub(pk_dh(is0), e_r)",
			"__RESP_EE__", "dh_pub(e_i_pub, pk_dh(e_r))",
			"__RESP_ES__", "dh_pub(e_i_pub, pk_dh(rs0))",
			"__RESP_SE__", "dh_pub(ipk0, pk_dh(e_r))",
		).Replace(body)
	}
	return strings.NewReplacer(
		"__INIT_EE__", "dh(e_i, e_r)",
		"__INIT_ES__", "dh(e_i, rpk0)",
		"__INIT_SE__", "dh(is0, e_r)",
		"__RESP_EE__", "dh(e_r, e_i_pub)",
		"__RESP_ES__", "dh(rs0, e_i_pub)",
		"__RESP_SE__", "dh(e_r, ipk0)",
	).Replace(body)
}

func replaceXXTranscriptInputs(body string, cmt4PlaintextDigest bool) string {
	if cmt4PlaintextDigest {
		return strings.NewReplacer(
			"__TRANSCRIPT_BINDING_DOC__", "CMT-4 plaintext-equivalent transcript digest",
			"__INIT_H2C__", "(rpk0, rpk1)",
			"__INIT_H3A__", "ct_sr",
			"__INIT_H3B__", "(pk_dh(is0), kem_pk_of(is1))",
			"__INIT_H4__", "ct_si",
			"__RESP_H2C__", "(pk_dh(rs0), kem_pk_of(rs1))",
			"__RESP_H3A__", "ct_sr",
			"__RESP_H3B__", "(ipk0, ipk1)",
			"__RESP_H4__", "ct_si",
		).Replace(body)
	}
	return strings.NewReplacer(
		"__TRANSCRIPT_BINDING_DOC__", "wire-ciphertext binding",
		"__INIT_H2C__", "f2_ct",
		"__INIT_H3A__", "block3a",
		"__INIT_H3B__", "block3b",
		"__INIT_H4__", "f4_ct",
		"__RESP_H2C__", "f2_ct",
		"__RESP_H3A__", "block3a",
		"__RESP_H3B__", "block3b",
		"__RESP_H4__", "f4_ct",
	).Replace(body)
}

func emitCascadeXXAuthBeforeDecaps(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	fam, err := requireFamily(prog, "cascade_pqs")
	if err != nil {
		return "", err
	}
	if err := checkCascadeXXSSA(fam); err != nil {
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
		"HDR_XX", "CTX_APP", "MODE_PSK",
		"TAG_CK0", "TAG_PSK_EX", "TAG_CPACE", "TAG_SYM", "TAG_XX_KE", "TAG_XX_ES",
		"TAG_XX_EE", "TAG_XX_KSR", "TAG_XX_SE", "TAG_XX_KSI", "TAG_TR_I2R",
		"LBL_XX_F1", "LBL_XX_F2A", "LBL_MODE", "LBL_XX_F2", "LBL_XX_F2C", "LBL_XX_F3A", "LBL_XX_F3B", "LBL_XX_F4",
		"ROLE_R1", "ROLE_I1", "ROLE_R2",
	}
	aead := pvV3AEADHSDecl + pvV3AEAD3CFDecl + pvV3AEAD2CFDecl + pvV3AEAD1CFDecl
	hdr := pvV3HandshakeHeader(v3HeaderSpec{
		summary:   "CascadePQS v3 XX auth-before-decaps",
		dhDecl:    pvDHStandardDecl,
		extraAEAD: aead,
		extraBody: pvV3CPaceDecl,
	}, fam.GoFiles)
	return replacePQSCPaceDomains(fmt.Sprintf(pvV3XXAuthBeforeDecapsTemplate, hdr), ir.ConstDecl(consts...), dc), nil
}

func emitCascadeXXWeakPSK(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	return emitCascadeXXWeakPSKCommon(prog, pvDHCRQCDecl, pvV3CPaceCRQCDecl, pvV3XXWeakPSKTemplate)
}

func emitCascadeXXWeakPSKActive(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	return emitCascadeXXWeakPSKCommon(prog, pvDHStandardDecl, pvV3CPaceDecl, pvV3XXWeakPSKActiveTemplate)
}

func emitCascadeXXWeakPSKCommon(prog *ir.ProgramIR, dhDecl, cpaceDecl, tmpl string) (string, error) {
	fam, err := requireFamily(prog, "cascade_pqs")
	if err != nil {
		return "", err
	}
	if err := checkCascadeXXSSA(fam); err != nil {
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
		"HDR_XX", "CTX_APP", "MODE_PSK",
		"TAG_CK0", "TAG_PSK_EX", "TAG_CPACE", "TAG_SYM", "TAG_XX_KE", "TAG_XX_ES",
		"TAG_XX_EE", "TAG_XX_KSR", "TAG_XX_SE", "TAG_XX_KSI", "TAG_TR_I2R", "TAG_TR_R2I",
		"LBL_XX_F1", "LBL_XX_F2A", "LBL_MODE", "LBL_XX_F2", "LBL_XX_F2C", "LBL_XX_F3A", "LBL_XX_F3B", "LBL_XX_F4",
		"ROLE_R1", "ROLE_I1", "ROLE_R2",
	}
	aead := pvV3AEADHSDecl + pvV3AEAD3CFDecl + pvV3AEAD2CFDecl + pvV3AEAD1CFDecl
	hdr := pvV3HandshakeHeader(v3HeaderSpec{
		summary:   "CascadePQS v3 XX weak-PSK offline-dictionary resistance",
		dhDecl:    dhDecl,
		extraAEAD: aead,
		extraBody: cpaceDecl,
	}, fam.GoFiles)
	return replacePQSCPaceDomains(fmt.Sprintf(tmpl, hdr), ir.ConstDecl(consts...), dc), nil
}

func replacePQSBaseDomains(body, constDecl string, dc map[string]string) string {
	return strings.NewReplacer(
		"__CONST_DECL__", constDecl,
		"__DOM_ID__", dc["id"],
		"__DOM_H0__", dc["h0"],
		"__DOM_CK0__", dc["ck0"],
		"__DOM_H__", dc["h"],
		"__DOM_K__", dc["k"],
		"__DOM_CONFIRM__", dc["confirm"],
		"__DOM_CTX_HS__", dc["ctx_handshake"],
		"__DOM_PSK_SALT__", dc["psk_salt"],
		"__DOM_SYM__", dc["sym"],
		"__DOM_TR_I2R__", dc["tr_i2r"],
		"__DOM_TR_R2I__", dc["tr_r2i"],
	).Replace(body)
}

func replacePQSCPaceDomains(body, constDecl string, dc map[string]string) string {
	return strings.NewReplacer(
		"__DOM_CPACE__", dc["cpace"],
		"__DOM_CPACE_CI__", dc["cpace_ci"],
		"__DOM_CPACE_AD__", dc["cpace_ad"],
	).Replace(replacePQSBaseDomains(body, constDecl, dc))
}
