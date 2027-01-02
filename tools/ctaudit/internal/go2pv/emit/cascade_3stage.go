package emit

import (
	"fmt"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/ir"
)

const pvV3ThreeStageTemplate = `%s
(* SSA-extracted 3-stage XX (suites 0x24/0x25, isCPace() == true):
   CPace-decaf448 y_i/y_r (CRQC-broken), e_r encrypted in F2, e_i encrypted in Block 3A,
   dh_ee mixed in F3, cumulative mix_h chain (CMT-4 plaintext-equivalent digest),
   NOPSK k_sym, and Stage 1 PQ keys leaked. *)
__CONST_DECL__

nounif d : bitstring, t : bitstring; attacker(hkdf_psk_prk(d, t, ZERO_PSK)).
nounif d : bitstring, d2 : bitstring, t2 : bitstring, t : bitstring; attacker(hkdf_bs(d, hkdf_psk_prk(d2, t2, ZERO_PSK), t)).

free m_i2r : bitstring [private].
free m_r2i : bitstring [private].
free pub_msg : bitstring.

event RespFinished(dh_pk, kem_pk, kem_pk, dh_pk, kem_pk, kem_pk, key, key).
event InitAccepted(dh_pk, kem_pk, kem_pk, dh_pk, kem_pk, kem_pk, key, key).
event RespConfirmed(dh_pk, kem_pk, kem_pk, dh_pk, kem_pk, kem_pk, key, key).

query ipk0 : dh_pk, ipk1 : kem_pk, ipk2 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, rpk2 : kem_pk, k1 : key, k2 : key;
  attacker(m_i2r);
  attacker(m_r2i);
  event(InitAccepted(ipk0, ipk1, ipk2, rpk0, rpk1, rpk2, k1, k2)) ==> event(RespFinished(ipk0, ipk1, ipk2, rpk0, rpk1, rpk2, k1, k2));
  event(RespConfirmed(ipk0, ipk1, ipk2, rpk0, rpk1, rpk2, k1, k2)) ==> event(InitAccepted(ipk0, ipk1, ipk2, rpk0, rpk1, rpk2, k1, k2)).

let Initiator3(is0 : dh_sk, is1 : kem_sk, is2 : kem_sk, exp_rpk0 : dh_pk, exp_rpk1 : kem_pk, exp_rpk2 : kem_pk, peer_kind : bitstring) =
  new x_i : dh_sk;
  new e_i : dh_sk;
  new ek_i1 : kem_sk;
  out(c, ek_i1);
  new ek_i2 : kem_sk;
  new r_sr1 : kem_rand;
  out(c, r_sr1);
  new r_sr2 : kem_rand;
  let prk_zero = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, ZERO_PSK) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_zero, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_zero, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, HDR_XX3) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let sid = (HDR_XX3, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let y_i = cpace_pt_of(x_i) in
  let h1 = mix_h(__DOM_H__, LBL_XX_F1, h0, (HDR_XX3, y_i, kem_pk_of(ek_i1), kem_pk_of(ek_i2))) in
  out(c, (HDR_XX3, y_i, kem_pk_of(ek_i1), kem_pk_of(ek_i2)));

  in(c, (y_r : cpace_pt, ct_ei1 : bitstring, ct_ei2 : bitstring, f2_ct : bitstring));
  let h2a = mix_h(__DOM_H__, LBL_XX_F2A, h1, (y_r, ct_ei1, ct_ei2)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
  let z_cp = cpace_dh_crqc(gen, y_i, y_r) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ss_ei1 = kem_dec(ct_ei1, ek_i1) in
  let ss_ei2 = kem_dec(ct_ei2, ek_i2) in
  let ck1 = mix_k(mix_k(mix_k(mix_k(ck0, TAG_CPACE, k_cpace), TAG_XX_KE1, ss_ei1), TAG_XX_KE2, ss_ei2), TAG_SYM, k_sym) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let (e_r : dh_pk, rpk0 : dh_pk, rpk1 : kem_pk, rpk2 : kem_pk) = aead_dec_4kcf(f2_ct, k_hyb1, __DOM_CTX_HS__, LBL_XX_F2, hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b)) in
  if rpk0 = exp_rpk0 && rpk1 = exp_rpk1 && rpk2 = exp_rpk2 then
  let h2c = mix_h(__DOM_H__, LBL_XX_F2C, h2b, (e_r, rpk0, rpk1, rpk2)) in

  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2c) in
  let ct_sr1 = kem_ct(rpk1, r_sr1) in
  let ss_sr1 = kem_ss(rpk1, r_sr1) in
  let ct_sr2 = kem_ct(rpk2, r_sr2) in
  let ss_sr2 = kem_ss(rpk2, r_sr2) in
  let block3a = aead_enc_hs(k_hyb2, __DOM_CTX_HS__, LBL_XX_F3A, (pk_dh(e_i), ct_sr1, ct_sr2)) in
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h2c, (pk_dh(e_i), ct_sr1, ct_sr2)) in
  let ck2 = mix_k(mix_k(mix_k(mix_k(ck1, TAG_XX_ES, dh_pub(pk_dh(e_i), rpk0)), TAG_XX_EE, dh_pub(pk_dh(e_i), e_r)), TAG_XX_KSR1, ss_sr1), TAG_XX_KSR2, ss_sr2) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2, h3a) in
  let conf_i = hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2, h3a) in
  let block3b = aead_enc_3kcf(k_hyb2a, __DOM_CTX_HS__, LBL_XX_F3B, pk_dh(is0), kem_pk_of(is1), kem_pk_of(is2), conf_i) in
  let h3b = mix_h(__DOM_H__, LBL_XX_F3B, h3a, (pk_dh(is0), kem_pk_of(is1), kem_pk_of(is2))) in
  out(c, (block3a, block3b));

  in(c, f4_ct : bitstring);
  let k_hyb3 = hkdf_k(__DOM_K__, LBL_XX_F4, ck2, h3b) in
  let (ct_si1 : bitstring, ct_si2 : bitstring) = aead_dec_2bcf(f4_ct, k_hyb3, __DOM_CTX_HS__, LBL_XX_F4, hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2, h3b)) in
  let h4 = mix_h(__DOM_H__, LBL_XX_F4, h3b, (ct_si1, ct_si2)) in
  let ss_si1 = kem_dec(ct_si1, is1) in
  let ss_si2 = kem_dec(ct_si2, is2) in
  let ck_fin = mix_k(mix_k(mix_k(ck2, TAG_XX_SE, dh_pub(pk_dh(is0), e_r)), TAG_XX_KSI1, ss_si1), TAG_XX_KSI2, ss_si2) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h4) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h4) in
  if peer_kind = PEER_HONEST then
    (event InitAccepted(pk_dh(is0), kem_pk_of(is1), kem_pk_of(is2), rpk0, rpk1, rpk2, ki2r, kr2i);
     out(c, aead_enc(ki2r, TAG_TR_I2R, m_i2r)))
  else
    out(c, aead_enc(ki2r, TAG_TR_I2R, pub_msg)).

let Responder3(rs0 : dh_sk, rs1 : kem_sk, rs2 : kem_sk, exp_ipk0 : dh_pk, exp_ipk1 : kem_pk, exp_ipk2 : kem_pk, peer_kind : bitstring) =
  new x_r : dh_sk;
  new e_r : dh_sk;
  new r_ei1 : kem_rand;
  out(c, r_ei1);
  new r_ei2 : kem_rand;
  new r_si1 : kem_rand;
  out(c, r_si1);
  new r_si2 : kem_rand;
  let prk_zero = hkdf_psk_prk(__DOM_PSK_SALT__, TAG_PSK_EX, ZERO_PSK) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_zero, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_zero, TAG_SYM) in
  in(c, (=HDR_XX3, y_i : cpace_pt, ek_i1_pub : kem_pk, ek_i2_pub : kem_pk));
  let h0 = sha512_h0(__DOM_H0__, HDR_XX3) in
  let ck0 = init_ck(__DOM_CK0__, TAG_CK0, h0) in
  let h1 = mix_h(__DOM_H__, LBL_XX_F1, h0, (HDR_XX3, y_i, ek_i1_pub, ek_i2_pub)) in
  let sid = (HDR_XX3, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in

  let y_r = cpace_pt_of(x_r) in
  let z_cp = cpace_dh_crqc(gen, y_i, y_r) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ct_ei1 = kem_ct(ek_i1_pub, r_ei1) in
  let ss_ei1 = kem_ss(ek_i1_pub, r_ei1) in
  let ct_ei2 = kem_ct(ek_i2_pub, r_ei2) in
  let ss_ei2 = kem_ss(ek_i2_pub, r_ei2) in
  let h2a = mix_h(__DOM_H__, LBL_XX_F2A, h1, (y_r, ct_ei1, ct_ei2)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
  let ck1 = mix_k(mix_k(mix_k(mix_k(ck0, TAG_CPACE, k_cpace), TAG_XX_KE1, ss_ei1), TAG_XX_KE2, ss_ei2), TAG_SYM, k_sym) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b) in
  let f2_ct = aead_enc_4kcf(k_hyb1, __DOM_CTX_HS__, LBL_XX_F2, pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1), kem_pk_of(rs2), conf_r) in
  let h2c = mix_h(__DOM_H__, LBL_XX_F2C, h2b, (pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1), kem_pk_of(rs2))) in
  out(c, (y_r, ct_ei1, ct_ei2, f2_ct));

  in(c, (block3a : bitstring, block3b : bitstring));
  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2c) in
  let (e_i_pub : dh_pk, ct_sr1 : bitstring, ct_sr2 : bitstring) = aead_dec_hs(block3a, k_hyb2, __DOM_CTX_HS__, LBL_XX_F3A) in
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h2c, (e_i_pub, ct_sr1, ct_sr2)) in
  let ss_sr1 = kem_dec(ct_sr1, rs1) in
  let ss_sr2 = kem_dec(ct_sr2, rs2) in
  let ck2 = mix_k(mix_k(mix_k(mix_k(ck1, TAG_XX_ES, dh_pub(e_i_pub, pk_dh(rs0))), TAG_XX_EE, dh_pub(e_i_pub, pk_dh(e_r))), TAG_XX_KSR1, ss_sr1), TAG_XX_KSR2, ss_sr2) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2, h3a) in
  let (ipk0 : dh_pk, ipk1 : kem_pk, ipk2 : kem_pk) = aead_dec_3kcf(block3b, k_hyb2a, __DOM_CTX_HS__, LBL_XX_F3B, hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2, h3a)) in
  if ipk0 = exp_ipk0 && ipk1 = exp_ipk1 && ipk2 = exp_ipk2 then
  let h3b = mix_h(__DOM_H__, LBL_XX_F3B, h3a, (ipk0, ipk1, ipk2)) in

  let k_hyb3 = hkdf_k(__DOM_K__, LBL_XX_F4, ck2, h3b) in
  let ct_si1 = kem_ct(ipk1, r_si1) in
  let ss_si1 = kem_ss(ipk1, r_si1) in
  let ct_si2 = kem_ct(ipk2, r_si2) in
  let ss_si2 = kem_ss(ipk2, r_si2) in
  let conf_r2 = hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2, h3b) in
  let f4_ct = aead_enc_2bcf(k_hyb3, __DOM_CTX_HS__, LBL_XX_F4, ct_si1, ct_si2, conf_r2) in
  let h4 = mix_h(__DOM_H__, LBL_XX_F4, h3b, (ct_si1, ct_si2)) in
  let ck_fin = mix_k(mix_k(mix_k(ck2, TAG_XX_SE, dh_pub(ipk0, pk_dh(e_r))), TAG_XX_KSI1, ss_si1), TAG_XX_KSI2, ss_si2) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h4) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h4) in
  if peer_kind = PEER_HONEST then
    (event RespFinished(ipk0, ipk1, ipk2, pk_dh(rs0), kem_pk_of(rs1), kem_pk_of(rs2), ki2r, kr2i);
     out(c, f4_ct);
     in(c, ct_i2r : bitstring);
     let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
     event RespConfirmed(ipk0, ipk1, ipk2, pk_dh(rs0), kem_pk_of(rs1), kem_pk_of(rs2), ki2r, kr2i);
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
  new is2 : kem_sk;
  let rs0 = id_dh(__DOM_ID__, seed_r) in
  let rs1 = id_kem(__DOM_ID__, seed_r) in
  new rs2 : kem_sk;
  let ds0 = id_dh(__DOM_ID__, seed_d) in
  let ds1 = id_kem(__DOM_ID__, seed_d) in
  new ds2 : kem_sk;
  out(c, (pk_dh(is0), kem_pk_of(is1), kem_pk_of(is2), pk_dh(rs0), kem_pk_of(rs1), kem_pk_of(rs2)));
  out(c, (ds0, ds1, ds2, pk_dh(ds0), kem_pk_of(ds1), kem_pk_of(ds2)));
  (* Classical and Stage 1 PQ keys compromised; Stage 2 PQ honest until phase 1 *)
  out(c, (is1, rs1));
  (
    (!Initiator3(is0, is1, is2, pk_dh(rs0), kem_pk_of(rs1), kem_pk_of(rs2), PEER_HONEST)) |
    (!Initiator3(is0, is1, is2, pk_dh(ds0), kem_pk_of(ds1), kem_pk_of(ds2), PEER_DISHONEST)) |
    (!Responder3(rs0, rs1, rs2, pk_dh(is0), kem_pk_of(is1), kem_pk_of(is2), PEER_HONEST)) |
    (!Responder3(rs0, rs1, rs2, pk_dh(ds0), kem_pk_of(ds1), kem_pk_of(ds2), PEER_DISHONEST)) |
    (phase 1; out(c, (is2, rs2)))
  )
`

func emitCascadeThreeStage(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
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
		"HDR_XX3", "CTX_APP", "MODE_NOPSK", "ZERO_PSK", "PEER_HONEST", "PEER_DISHONEST",
		"TAG_CK0", "TAG_PSK_EX", "TAG_CPACE", "TAG_SYM",
		"TAG_XX_KE1", "TAG_XX_KE2", "TAG_XX_ES", "TAG_XX_EE", "TAG_XX_KSR1", "TAG_XX_KSR2",
		"TAG_XX_SE", "TAG_XX_KSI1", "TAG_XX_KSI2", "TAG_TR_I2R", "TAG_TR_R2I",
		"LBL_XX_F1", "LBL_XX_F2A", "LBL_MODE", "LBL_XX_F2", "LBL_XX_F2C", "LBL_XX_F3A", "LBL_XX_F3B", "LBL_XX_F4",
		"ROLE_R1", "ROLE_I1", "ROLE_R2",
	}
	aead := pvV3AEADHSDecl + pvV3AEAD4KCFDecl + pvV3AEAD3KCFDecl + pvV3AEAD2BCFDecl
	hdr := pvV3HandshakeHeader(v3HeaderSpec{
		summary:   "CascadePQS v3 3-stage XX with CPace isCPace()==true",
		dhDecl:    pvDHCRQCDecl,
		extraAEAD: aead,
		extraBody: pvV3CPaceCRQCDecl,
	}, fam.GoFiles)
	return replacePQSCPaceDomains(fmt.Sprintf(pvV3ThreeStageTemplate, hdr), ir.ConstDecl(consts...), dc), nil
}
