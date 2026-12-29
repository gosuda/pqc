package emit

import (
	"fmt"
	"strings"
)

const pvV2XXWeakPSKTemplate = `%s
(* Threat-model scope: Passive HNDL CRQC offline-dictionary resistance for Pattern XX.
   All classical static and ephemeral discrete logs (is0, rs0, x_i, e_i, x_r, e_r) are
   leaked and CPace is broken by the CRQC (cpace_dh_crqc). Under a CRQC without static
   authentication in Flight 1, an active MITM replacing ek_i cannot be prevented; passive
   HNDL offline dictionary attacks on a low-entropy psk ARE resisted because k_sym is
   deferred until after the ephemeral PQ KEM shared secret ss_ei is mixed into ck1.
   Active classical-CPace offline-dictionary resistance (where the active adversary can
   replace ek_i in Flight 1 while classical CPace holds) is proved separately in
   cascade_v2_xx_weakpsk_active.pv. *)
(* Domain constants encoded from spec/protocol/cascade_pqs.yml *)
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
  (* Passive HNDL CRQC adversary knows all classical static + ephemeral discrete logs *)
  out(c, (is0, rs0, x_i, e_i, x_r, e_r, pk_dh(is0), kem_pk_of(is1), pk_dh(rs0), kem_pk_of(rs1)));

  let prk_psk = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, psk) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let sid = (HDR_XX, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in

  (* Flight 1: NO k_sym or k_cpace mixed before PQ KEM *)
  let y_i = cpace_pt_of(x_i) in
  out(c, (HDR_XX, y_i, kem_pk_of(ek_i)));

  (* Flight 2: CRQC-broken CPace + honest PQ KEM + deferred k_sym *)
  let y_r = cpace_pt_of(x_r) in
  let z_cp = cpace_dh_crqc(gen, y_i, y_r) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ct_ei = kem_ct(kem_pk_of(ek_i), r_ei) in
  let ss_ei = kem_ss(kem_pk_of(ek_i), r_ei) in
  let h2b = mix_h(__DOM_H__, LBL_XX_F2, h0, (MODE_PSK, y_i, kem_pk_of(ek_i), y_r, ct_ei)) in
  let ck1 = mix_k(mix_k(mix_k(ck0, TAG_CPACE, k_cpace), TAG_XX_KE, ss_ei), TAG_SYM, k_sym) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b) in
  let f2_ct = aead_enc_3cf(k_hyb1, __DOM_CTX_HS__, LBL_XX_F2, pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1), conf_r) in
  out(c, (y_r, ct_ei, f2_ct));

  (* Flight 3: Initiator verifies Flight 2 and sends Block 3A + Block 3B *)
  let ss_ei_i = kem_dec(ct_ei, ek_i) in
  let ck1_i = mix_k(mix_k(mix_k(ck0, TAG_CPACE, k_cpace), TAG_XX_KE, ss_ei_i), TAG_SYM, k_sym) in
  let k_hyb1_i = hkdf_k(__DOM_K__, LBL_XX_F2, ck1_i, h2b) in
  let (e_r_pub : dh_pk, rpk0 : dh_pk, rpk1 : kem_pk) = aead_dec_3cf(f2_ct, k_hyb1_i, __DOM_CTX_HS__, LBL_XX_F2, hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1_i, h2b)) in
  if rpk0 = pk_dh(rs0) && rpk1 = kem_pk_of(rs1) then
  let h2_i = mix_h(__DOM_H__, LBL_XX_F2C, h0, (MODE_PSK, y_i, kem_pk_of(ek_i), y_r, ct_ei, e_r_pub, rpk0, rpk1)) in
  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1_i, h2_i) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let block3a = aead_enc_hs(k_hyb2, __DOM_CTX_HS__, LBL_XX_F3A, (pk_dh(e_i), ct_sr)) in
  let h3a_i = mix_h(__DOM_H__, LBL_XX_F3A, h0, (MODE_PSK, y_i, kem_pk_of(ek_i), y_r, ct_ei, e_r_pub, rpk0, rpk1, pk_dh(e_i), ct_sr)) in
  let ck2_i = mix_k(mix_k(mix_k(ck1_i, TAG_XX_ES, dh_pub(pk_dh(e_i), rpk0)), TAG_XX_EE, dh_pub(pk_dh(e_i), e_r_pub)), TAG_XX_KSR, ss_sr) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2_i, h3a_i) in
  let conf_i = hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2_i, h3a_i) in
  let block3b = aead_enc_2cf(k_hyb2a, __DOM_CTX_HS__, LBL_XX_F3B, pk_dh(is0), kem_pk_of(is1), conf_i) in
  out(c, (block3a, block3b));

  (* Flight 4: Responder verifies Flight 3 and sends Flight 4 *)
  let h2_r = mix_h(__DOM_H__, LBL_XX_F2C, h0, (MODE_PSK, y_i, kem_pk_of(ek_i), y_r, ct_ei, pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1))) in
  let k_hyb2_r = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2_r) in
  let (e_i_pub : dh_pk, ct_sr_r : bitstring) = aead_dec_hs(block3a, k_hyb2_r, __DOM_CTX_HS__, LBL_XX_F3A) in
  let h3a_r = mix_h(__DOM_H__, LBL_XX_F3A, h0, (MODE_PSK, y_i, kem_pk_of(ek_i), y_r, ct_ei, pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1), e_i_pub, ct_sr_r)) in
  let ss_sr_r = kem_dec(ct_sr_r, rs1) in
  let ck2_r = mix_k(mix_k(mix_k(ck1, TAG_XX_ES, dh_pub(e_i_pub, pk_dh(rs0))), TAG_XX_EE, dh_pub(e_i_pub, pk_dh(e_r))), TAG_XX_KSR, ss_sr_r) in
  let k_hyb2a_r = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2_r, h3a_r) in
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec_2cf(block3b, k_hyb2a_r, __DOM_CTX_HS__, LBL_XX_F3B, hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2_r, h3a_r)) in
  let h3_r = mix_h(__DOM_H__, LBL_XX_F3B, h0, (MODE_PSK, y_i, kem_pk_of(ek_i), y_r, ct_ei, pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1), e_i_pub, ct_sr_r, ipk0, ipk1)) in
  let k_hyb3_r = hkdf_k(__DOM_K__, LBL_XX_F4, ck2_r, h3_r) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  let conf_r2 = hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2_r, h3_r) in
  let f4_ct = aead_enc_1cf(k_hyb3_r, __DOM_CTX_HS__, LBL_XX_F4, ct_si, conf_r2) in
  out(c, f4_ct);

  (* Transport confirmation *)
  let h3_i = mix_h(__DOM_H__, LBL_XX_F3B, h0, (MODE_PSK, y_i, kem_pk_of(ek_i), y_r, ct_ei, e_r_pub, rpk0, rpk1, pk_dh(e_i), ct_sr, pk_dh(is0), kem_pk_of(is1))) in
  let k_hyb3_i = hkdf_k(__DOM_K__, LBL_XX_F4, ck2_i, h3_i) in
  let ct_si_i = aead_dec_1cf(f4_ct, k_hyb3_i, __DOM_CTX_HS__, LBL_XX_F4, hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2_i, h3_i)) in
  let h_fin_i = mix_h(__DOM_H__, LBL_XX_F4, h0, (MODE_PSK, y_i, kem_pk_of(ek_i), y_r, ct_ei, e_r_pub, rpk0, rpk1, pk_dh(e_i), ct_sr, pk_dh(is0), kem_pk_of(is1), ct_si_i)) in
  let ss_si_i = kem_dec(ct_si_i, is1) in
  let ck_fin_i = mix_k(mix_k(ck2_i, TAG_XX_SE, dh_pub(pk_dh(is0), e_r_pub)), TAG_XX_KSI, ss_si_i) in
  let ki2r_i = hkdf_tr(__DOM_TR_I2R__, ck_fin_i, h_fin_i) in
  let ct_tr = aead_enc(ki2r_i, TAG_TR_I2R, m_i2r) in
  out(c, ct_tr);

  let h_fin_r = mix_h(__DOM_H__, LBL_XX_F4, h0, (MODE_PSK, y_i, kem_pk_of(ek_i), y_r, ct_ei, pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1), e_i_pub, ct_sr_r, ipk0, ipk1, ct_si)) in
  let ck_fin_r = mix_k(mix_k(ck2_r, TAG_XX_SE, dh_pub(ipk0, pk_dh(e_r))), TAG_XX_KSI, ss_si) in
  let ki2r_r = hkdf_tr(__DOM_TR_I2R__, ck_fin_r, h_fin_r) in
  let kr2i_r = hkdf_tr(__DOM_TR_R2I__, ck_fin_r, h_fin_r) in
  let pt_tr = aead_dec(ct_tr, ki2r_r, TAG_TR_I2R) in
  event RespConfirmed(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r_r, kr2i_r);
  out(c, aead_enc(kr2i_r, TAG_TR_R2I, m_r2i))
`

const pvV2XXWeakPSKActiveTemplate = `%s
(* Threat-model scope: Active classical-CPace offline-dictionary resistance for Pattern XX.
   Initiator and Responder communicate over the public Dolev-Yao channel c so an active
   MITM adversary can intercept and replace Flight 1 (y_i, ek_i) with an attacker-chosen
   PQ KEM public key (learning ss_ei) as well as inject arbitrary Flight 2/3/4 messages.
   While classical CPace (cpace_gen + cpace_dh) holds, offline dictionary attacks against
   a low-entropy psk fail even when ek_i is actively replaced. *)
(* Domain constants encoded from spec/protocol/cascade_pqs.yml *)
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
  let prk_psk = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, psk) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let sid = (HDR_XX, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let y_i = cpace_pub(gen, x_i) in
  out(c, (HDR_XX, y_i, kem_pk_of(ek_i)));

  in(c, (y_r : cpace_pt, ct_ei : bitstring, f2_ct : bitstring));
  let z_cp = cpace_dh(x_i, y_r) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let h2b = mix_h(__DOM_H__, LBL_XX_F2, h0, (MODE_PSK, y_i, kem_pk_of(ek_i), y_r, ct_ei)) in
  let ck1 = mix_k(mix_k(mix_k(ck0, TAG_CPACE, k_cpace), TAG_XX_KE, ss_ei), TAG_SYM, k_sym) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let (e_r : dh_pk, rpk0 : dh_pk, rpk1 : kem_pk) = aead_dec_3cf(f2_ct, k_hyb1, __DOM_CTX_HS__, LBL_XX_F2, hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b)) in
  if rpk0 = exp_rpk0 && rpk1 = exp_rpk1 then
  let h2 = mix_h(__DOM_H__, LBL_XX_F2C, h0, (MODE_PSK, y_i, kem_pk_of(ek_i), y_r, ct_ei, e_r, rpk0, rpk1)) in
  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let block3a = aead_enc_hs(k_hyb2, __DOM_CTX_HS__, LBL_XX_F3A, (pk_dh(e_i), ct_sr)) in
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h0, (MODE_PSK, y_i, kem_pk_of(ek_i), y_r, ct_ei, e_r, rpk0, rpk1, pk_dh(e_i), ct_sr)) in
  let ck2 = mix_k(mix_k(mix_k(ck1, TAG_XX_ES, dh(e_i, rpk0)), TAG_XX_EE, dh(e_i, e_r)), TAG_XX_KSR, ss_sr) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2, h3a) in
  let conf_i = hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2, h3a) in
  let block3b = aead_enc_2cf(k_hyb2a, __DOM_CTX_HS__, LBL_XX_F3B, pk_dh(is0), kem_pk_of(is1), conf_i) in
  let h3 = mix_h(__DOM_H__, LBL_XX_F3B, h0, (MODE_PSK, y_i, kem_pk_of(ek_i), y_r, ct_ei, e_r, rpk0, rpk1, pk_dh(e_i), ct_sr, pk_dh(is0), kem_pk_of(is1))) in
  out(c, (block3a, block3b));

  in(c, f4_ct : bitstring);
  let k_hyb3 = hkdf_k(__DOM_K__, LBL_XX_F4, ck2, h3) in
  let ct_si = aead_dec_1cf(f4_ct, k_hyb3, __DOM_CTX_HS__, LBL_XX_F4, hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2, h3)) in
  let h_fin = mix_h(__DOM_H__, LBL_XX_F4, h0, (MODE_PSK, y_i, kem_pk_of(ek_i), y_r, ct_ei, e_r, rpk0, rpk1, pk_dh(e_i), ct_sr, pk_dh(is0), kem_pk_of(is1), ct_si)) in
  let ss_si = kem_dec(ct_si, is1) in
  let ck_fin = mix_k(mix_k(ck2, TAG_XX_SE, dh(is0, e_r)), TAG_XX_KSI, ss_si) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  out(c, aead_enc(ki2r, TAG_TR_I2R, m_i2r)).

let Responder(rs0 : dh_sk, rs1 : kem_sk, exp_ipk0 : dh_pk, exp_ipk1 : kem_pk) =
  new x_r : dh_sk;
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  let prk_psk = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, psk) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  in(c, (=HDR_XX, y_i : cpace_pt, ek_i_pub : kem_pk));
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let sid = (HDR_XX, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let y_r = cpace_pub(gen, x_r) in
  let z_cp = cpace_dh(x_r, y_i) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2b = mix_h(__DOM_H__, LBL_XX_F2, h0, (MODE_PSK, y_i, ek_i_pub, y_r, ct_ei)) in
  let ck1 = mix_k(mix_k(mix_k(ck0, TAG_CPACE, k_cpace), TAG_XX_KE, ss_ei), TAG_SYM, k_sym) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b) in
  let f2_ct = aead_enc_3cf(k_hyb1, __DOM_CTX_HS__, LBL_XX_F2, pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1), conf_r) in
  let h2 = mix_h(__DOM_H__, LBL_XX_F2C, h0, (MODE_PSK, y_i, ek_i_pub, y_r, ct_ei, pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1))) in
  out(c, (y_r, ct_ei, f2_ct));

  in(c, (block3a : bitstring, block3b : bitstring));
  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2) in
  let (e_i_pub : dh_pk, ct_sr : bitstring) = aead_dec_hs(block3a, k_hyb2, __DOM_CTX_HS__, LBL_XX_F3A) in
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h0, (MODE_PSK, y_i, ek_i_pub, y_r, ct_ei, pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1), e_i_pub, ct_sr)) in
  let ss_sr = kem_dec(ct_sr, rs1) in
  let ck2 = mix_k(mix_k(mix_k(ck1, TAG_XX_ES, dh(rs0, e_i_pub)), TAG_XX_EE, dh(e_r, e_i_pub)), TAG_XX_KSR, ss_sr) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2, h3a) in
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec_2cf(block3b, k_hyb2a, __DOM_CTX_HS__, LBL_XX_F3B, hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2, h3a)) in
  if ipk0 = exp_ipk0 && ipk1 = exp_ipk1 then
  let h3 = mix_h(__DOM_H__, LBL_XX_F3B, h0, (MODE_PSK, y_i, ek_i_pub, y_r, ct_ei, pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1), e_i_pub, ct_sr, ipk0, ipk1)) in
  let k_hyb3 = hkdf_k(__DOM_K__, LBL_XX_F4, ck2, h3) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  let conf_r2 = hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2, h3) in
  let f4_ct = aead_enc_1cf(k_hyb3, __DOM_CTX_HS__, LBL_XX_F4, ct_si, conf_r2) in
  let h_fin = mix_h(__DOM_H__, LBL_XX_F4, h0, (MODE_PSK, y_i, ek_i_pub, y_r, ct_ei, pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1), e_i_pub, ct_sr, ipk0, ipk1, ct_si)) in
  let ck_fin = mix_k(mix_k(ck2, TAG_XX_SE, dh(e_r, ipk0)), TAG_XX_KSI, ss_si) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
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

const pvV2DowngradeTemplate = `%s
(* Threat-model scope: Cross-pattern (XX vs IK) and cross-mode (PSK vs NoPSK) downgrade
   resistance under the strictly stronger CRQC adversary (all classical DH and CPace discrete
   logs broken via dh_pub / cpace_dh_crqc) with identical public ZERO_PSK in BOTH MODE_PSK
   and MODE_NOPSK so separation relies critically on transcript mode and header binding. *)
(* Domain constants encoded from spec/protocol/cascade_pqs.yml *)
__CONST_DECL__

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
  let prk_psk = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, psk_val) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let sid = (HDR_XX, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let y_i = cpace_pt_of(x_i) in
  out(c, (HDR_XX, y_i, kem_pk_of(ek_i)));

  in(c, (y_r : cpace_pt, ct_ei : bitstring, f2_ct : bitstring));
  let h2b = mix_h(__DOM_H__, LBL_XX_F2, h0, (mode_str, y_i, kem_pk_of(ek_i), y_r, ct_ei)) in
  let z_cp = cpace_dh_crqc(gen, y_i, y_r) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let ck1 = mix_k(mix_k(mix_k(ck0, TAG_CPACE, k_cpace), TAG_XX_KE, ss_ei), TAG_SYM, k_sym) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let (e_r : dh_pk, rpk0 : dh_pk, rpk1 : kem_pk) = aead_dec_3cf(f2_ct, k_hyb1, __DOM_CTX_HS__, LBL_XX_F2, hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b)) in
  if rpk0 = rpk0_exp && rpk1 = rpk1_exp then
  let h2 = mix_h(__DOM_H__, LBL_XX_F2C, h0, (mode_str, y_i, kem_pk_of(ek_i), y_r, ct_ei, e_r, rpk0, rpk1)) in

  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let block3a = aead_enc_hs(k_hyb2, __DOM_CTX_HS__, LBL_XX_F3A, (pk_dh(e_i), ct_sr)) in
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h0, (mode_str, y_i, kem_pk_of(ek_i), y_r, ct_ei, e_r, rpk0, rpk1, pk_dh(e_i), ct_sr)) in
  let ck2 = mix_k(mix_k(mix_k(ck1, TAG_XX_ES, dh_pub(pk_dh(e_i), rpk0)), TAG_XX_EE, dh_pub(pk_dh(e_i), e_r)), TAG_XX_KSR, ss_sr) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2, h3a) in
  let conf_i = hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2, h3a) in
  let block3b = aead_enc_2cf(k_hyb2a, __DOM_CTX_HS__, LBL_XX_F3B, pk_dh(is0), kem_pk_of(is1), conf_i) in
  let h3 = mix_h(__DOM_H__, LBL_XX_F3B, h0, (mode_str, y_i, kem_pk_of(ek_i), y_r, ct_ei, e_r, rpk0, rpk1, pk_dh(e_i), ct_sr, pk_dh(is0), kem_pk_of(is1))) in
  event SentMode(ROLE_INIT, HDR_XX, mode_str, pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, y_i, kem_pk_of(ek_i));
  out(c, (block3a, block3b));

  in(c, f4_ct : bitstring);
  let k_hyb3 = hkdf_k(__DOM_K__, LBL_XX_F4, ck2, h3) in
  let ct_si = aead_dec_1cf(f4_ct, k_hyb3, __DOM_CTX_HS__, LBL_XX_F4, hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2, h3)) in
  let h_fin = mix_h(__DOM_H__, LBL_XX_F4, h0, (mode_str, y_i, kem_pk_of(ek_i), y_r, ct_ei, e_r, rpk0, rpk1, pk_dh(e_i), ct_sr, pk_dh(is0), kem_pk_of(is1), ct_si)) in
  let ss_si = kem_dec(ct_si, is1) in
  let ck_fin = mix_k(mix_k(ck2, TAG_XX_SE, dh_pub(pk_dh(is0), e_r)), TAG_XX_KSI, ss_si) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  event AcceptedMode(ROLE_INIT, HDR_XX, mode_str, pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, y_i, kem_pk_of(ek_i), ki2r, kr2i);
  out(c, aead_enc(ki2r, TAG_TR_I2R, payload)).

let ResponderXXMode(rs0 : dh_sk, rs1 : kem_sk, ipk0_exp : dh_pk, ipk1_exp : kem_pk, mode_str : bitstring, psk_val : bitstring) =
  new x_r : dh_sk;
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  let prk_psk = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, psk_val) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  in(c, (=HDR_XX, y_i : cpace_pt, ek_i_pub : kem_pk));
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let sid = (HDR_XX, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let y_r = cpace_pt_of(x_r) in
  let z_cp = cpace_dh_crqc(gen, y_i, y_r) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2b = mix_h(__DOM_H__, LBL_XX_F2, h0, (mode_str, y_i, ek_i_pub, y_r, ct_ei)) in
  let ck1 = mix_k(mix_k(mix_k(ck0, TAG_CPACE, k_cpace), TAG_XX_KE, ss_ei), TAG_SYM, k_sym) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b) in
  let f2_ct = aead_enc_3cf(k_hyb1, __DOM_CTX_HS__, LBL_XX_F2, pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1), conf_r) in
  let h2 = mix_h(__DOM_H__, LBL_XX_F2C, h0, (mode_str, y_i, ek_i_pub, y_r, ct_ei, pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1))) in
  out(c, (y_r, ct_ei, f2_ct));

  in(c, (block3a : bitstring, block3b : bitstring));
  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2) in
  let (e_i_pub : dh_pk, ct_sr : bitstring) = aead_dec_hs(block3a, k_hyb2, __DOM_CTX_HS__, LBL_XX_F3A) in
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h0, (mode_str, y_i, ek_i_pub, y_r, ct_ei, pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1), e_i_pub, ct_sr)) in
  let ss_sr = kem_dec(ct_sr, rs1) in
  let ck2 = mix_k(mix_k(mix_k(ck1, TAG_XX_ES, dh_pub(e_i_pub, pk_dh(rs0))), TAG_XX_EE, dh_pub(e_i_pub, pk_dh(e_r))), TAG_XX_KSR, ss_sr) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2, h3a) in
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec_2cf(block3b, k_hyb2a, __DOM_CTX_HS__, LBL_XX_F3B, hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2, h3a)) in
  if ipk0 = ipk0_exp && ipk1 = ipk1_exp then
  let h3 = mix_h(__DOM_H__, LBL_XX_F3B, h0, (mode_str, y_i, ek_i_pub, y_r, ct_ei, pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1), e_i_pub, ct_sr, ipk0, ipk1)) in

  let k_hyb3 = hkdf_k(__DOM_K__, LBL_XX_F4, ck2, h3) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  let conf_r2 = hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2, h3) in
  let f4_ct = aead_enc_1cf(k_hyb3, __DOM_CTX_HS__, LBL_XX_F4, ct_si, conf_r2) in
  let h_fin = mix_h(__DOM_H__, LBL_XX_F4, h0, (mode_str, y_i, ek_i_pub, y_r, ct_ei, pk_dh(e_r), pk_dh(rs0), kem_pk_of(rs1), e_i_pub, ct_sr, ipk0, ipk1, ct_si)) in
  let ck_fin = mix_k(mix_k(ck2, TAG_XX_SE, dh_pub(ipk0, pk_dh(e_r))), TAG_XX_KSI, ss_si) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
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
  let prk_psk = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, psk_val) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, rpk0, rpk1)) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let sid = (HDR_IK, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let y_i = cpace_pt_of(x_i) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, y_i, pk_dh(e_i))) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh_pub(pk_dh(e_i), rpk0)) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h0, (HDR_IK, y_i, pk_dh(e_i), kem_pk_of(ek_i), ct_sr)) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let inner_enc = aead_enc_hs(k_f1i, __DOM_CTX_HS__, LBL_IK_F1I, (pk_dh(is0), kem_pk_of(is1), psk_hint)) in
  let f1_outer = aead_enc_hs(k_f1o, __DOM_CTX_HS__, LBL_IK_F1O, (kem_pk_of(ek_i), ct_sr, inner_enc)) in
  out(c, (HDR_IK, y_i, pk_dh(e_i)));
  event SentMode(ROLE_INIT, HDR_IK, mode_str, pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, y_i, kem_pk_of(ek_i));
  out(c, f1_outer);

  in(c, (y_r : cpace_pt, e_r : dh_pk, ct_ei : bitstring, f2_outer : bitstring));
  let z_cp = cpace_dh_crqc(gen, y_i, y_r) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let h2b = mix_h(__DOM_H__, LBL_IK_F2A, h0, (mode_str, y_i, pk_dh(e_i), kem_pk_of(ek_i), ct_sr, pk_dh(is0), kem_pk_of(is1), psk_hint, y_r, e_r, ct_ei)) in
  let ck2a = mix_k(mix_k(mix_k(mix_k(mix_k(ck1b, TAG_CPACE, k_cpace), TAG_IK_EE, dh_pub(pk_dh(e_i), e_r)), TAG_IK_SE, dh_pub(pk_dh(is0), e_r)), TAG_IK_KE, ss_ei), TAG_SYM, k_sym) in
  let k_f2pre = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a, h2b) in
  let (ct_si : bitstring, f2_inner : bitstring) = aead_dec_hs(f2_outer, k_f2pre, __DOM_CTX_HS__, LBL_IK_F2PRE) in
  let ss_si = kem_dec(ct_si, is1) in
  let ck_fin = mix_k(ck2a, TAG_IK_KSI, ss_si) in
  let h2c = mix_h(__DOM_H__, LBL_IK_F2S, h0, (mode_str, y_i, pk_dh(e_i), kem_pk_of(ek_i), ct_sr, pk_dh(is0), kem_pk_of(is1), psk_hint, y_r, e_r, ct_ei, ct_si)) in
  let k_f2post = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin, h2c) in
  let cf_ok = aead_verify_cf(f2_inner, k_f2post, __DOM_CTX_HS__, LBL_IK_F2POST, hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin, h2c)) in
  let h_fin = mix_h(__DOM_H__, LBL_IK_F2C, h0, (mode_str, y_i, pk_dh(e_i), kem_pk_of(ek_i), ct_sr, pk_dh(is0), kem_pk_of(is1), psk_hint, y_r, e_r, ct_ei, ct_si)) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  event AcceptedMode(ROLE_INIT, HDR_IK, mode_str, pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, y_i, kem_pk_of(ek_i), ki2r, kr2i);
  out(c, aead_enc(ki2r, TAG_TR_I2R, payload)).

let ResponderIKMode(rs0 : dh_sk, rs1 : kem_sk, ipk0_exp : dh_pk, ipk1_exp : kem_pk, mode_str : bitstring, psk_val : bitstring) =
  new x_r : dh_sk;
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  let prk_psk = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, psk_val) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  in(c, (=HDR_IK, y_i : cpace_pt, e_i_pub : dh_pk, f1_outer : bitstring));
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, pk_dh(rs0), kem_pk_of(rs1))) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let sid = (HDR_IK, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, y_i, e_i_pub)) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh_pub(e_i_pub, pk_dh(rs0))) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let (ek_i_pub : kem_pk, ct_sr : bitstring, inner_enc : bitstring) = aead_dec_hs(f1_outer, k_f1o, __DOM_CTX_HS__, LBL_IK_F1O) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h0, (HDR_IK, y_i, e_i_pub, ek_i_pub, ct_sr)) in
  let ss_sr = kem_dec(ct_sr, rs1) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let (ipk0 : dh_pk, ipk1 : kem_pk, psk_hint : bitstring) = aead_dec_hs(inner_enc, k_f1i, __DOM_CTX_HS__, LBL_IK_F1I) in
  if ipk0 = ipk0_exp && ipk1 = ipk1_exp then

  let y_r = cpace_pt_of(x_r) in
  let z_cp = cpace_dh_crqc(gen, y_i, y_r) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2b = mix_h(__DOM_H__, LBL_IK_F2A, h0, (mode_str, y_i, e_i_pub, ek_i_pub, ct_sr, ipk0, ipk1, psk_hint, y_r, pk_dh(e_r), ct_ei)) in
  let ck2a = mix_k(mix_k(mix_k(mix_k(mix_k(ck1b, TAG_CPACE, k_cpace), TAG_IK_EE, dh_pub(e_i_pub, pk_dh(e_r))), TAG_IK_SE, dh_pub(ipk0, pk_dh(e_r))), TAG_IK_KE, ss_ei), TAG_SYM, k_sym) in
  let k_f2pre = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a, h2b) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  let ck_fin = mix_k(ck2a, TAG_IK_KSI, ss_si) in
  let h2c = mix_h(__DOM_H__, LBL_IK_F2S, h0, (mode_str, y_i, e_i_pub, ek_i_pub, ct_sr, ipk0, ipk1, psk_hint, y_r, pk_dh(e_r), ct_ei, ct_si)) in
  let k_f2post = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin, h2c) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin, h2c) in
  let f2_inner = aead_enc_cf(k_f2post, __DOM_CTX_HS__, LBL_IK_F2POST, conf_r) in
  let f2_outer = aead_enc_hs(k_f2pre, __DOM_CTX_HS__, LBL_IK_F2PRE, (ct_si, f2_inner)) in
  let h_fin = mix_h(__DOM_H__, LBL_IK_F2C, h0, (mode_str, y_i, e_i_pub, ek_i_pub, ct_sr, ipk0, ipk1, psk_hint, y_r, pk_dh(e_r), ct_ei, ct_si)) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  out(c, (y_r, pk_dh(e_r), ct_ei));
  event SentMode(ROLE_RESP, HDR_IK, mode_str, ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), y_i, ek_i_pub);
  out(c, f2_outer);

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
  (* Pass identical public ZERO_PSK into BOTH MODE_PSK and MODE_NOPSK for XX and IK
     so mode separation relies critically on MODE_PSK/MODE_NOPSK transcript binding. *)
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

func emitCascadeV2XXWeakPSKModel(doms ProtocolDomainSet, dhDecl, cpaceDecl, tmpl string) func(string) (ProVerifArtifact, error) {
	return func(name string) (ProVerifArtifact, error) {
		dc, err := pqsConsts(doms.PQS, "h0", "ck0", "h", "k", "confirm", "ctx_handshake", "psk_salt", "cpace", "sym", "cpace_ci", "cpace_ad", "tr_i2r", "tr_r2i")
		if err != nil {
			return ProVerifArtifact{}, err
		}
		constDecl := pvConstDecl(
			dc["h0"], dc["ck0"], dc["h"], dc["k"], dc["confirm"], dc["ctx_handshake"],
			dc["psk_salt"], dc["cpace"], dc["sym"], dc["cpace_ci"], dc["cpace_ad"], dc["tr_i2r"], dc["tr_r2i"],
			"HDR_XX", "CTX_APP", "MODE_PSK",
			"TAG_CK0", "TAG_PSK_EX", "TAG_CPACE", "TAG_SYM", "TAG_XX_KE", "TAG_XX_ES", "TAG_XX_EE", "TAG_XX_KSR", "TAG_XX_SE", "TAG_XX_KSI", "TAG_TR_I2R", "TAG_TR_R2I",
			"LBL_XX_F2", "LBL_XX_F2C", "LBL_XX_F3A", "LBL_XX_F3B", "LBL_XX_F4",
			"ROLE_R1", "ROLE_I1", "ROLE_R2",
		)
		aeadDecl := pvV2AEADHSDecl + pvV2AEAD3CFDecl + pvV2AEAD2CFDecl + pvV2AEAD1CFDecl
		hdr := pvV2Header(dhDecl, "", aeadDecl, cpaceDecl)
		body := strings.NewReplacer(
			"__CONST_DECL__", constDecl,
			"__DOM_H0__", dc["h0"],
			"__DOM_CK0__", dc["ck0"],
			"__DOM_H__", dc["h"],
			"__DOM_K__", dc["k"],
			"__DOM_CONFIRM__", dc["confirm"],
			"__DOM_CTX_HS__", dc["ctx_handshake"],
			"__DOM_PSK_SALT__", dc["psk_salt"],
			"__DOM_CPACE__", dc["cpace"],
			"__DOM_SYM__", dc["sym"],
			"__DOM_CPACE_CI__", dc["cpace_ci"],
			"__DOM_CPACE_AD__", dc["cpace_ad"],
			"__DOM_TR_I2R__", dc["tr_i2r"],
			"__DOM_TR_R2I__", dc["tr_r2i"],
		).Replace(fmt.Sprintf(tmpl, hdr))
		return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 1}, nil
	}
}

func emitCascadeV2XXWeakPSK(doms ProtocolDomainSet) func(string) (ProVerifArtifact, error) {
	return emitCascadeV2XXWeakPSKModel(doms, pvDHCRQCDecl, pvV2CPaceCRQCDecl, pvV2XXWeakPSKTemplate)
}

func emitCascadeV2XXWeakPSKActive(doms ProtocolDomainSet) func(string) (ProVerifArtifact, error) {
	return emitCascadeV2XXWeakPSKModel(
		doms,
		pvDHStandardDecl,
		pvV2CPaceDecl+"nounif g : cpace_g, x : dh_sk; attacker(cpace_pub(g, x)).\n",
		pvV2XXWeakPSKActiveTemplate,
	)
}

func emitCascadeV2Downgrade(doms ProtocolDomainSet) func(string) (ProVerifArtifact, error) {
	return func(name string) (ProVerifArtifact, error) {
		dc, err := pqsConsts(doms.PQS, "id", "h0", "ck0", "h", "k", "confirm", "ctx_handshake", "psk_salt", "cpace", "sym", "cpace_ci", "cpace_ad", "tr_i2r", "tr_r2i")
		if err != nil {
			return ProVerifArtifact{}, err
		}
		constDecl := pvConstDecl(
			dc["id"], dc["h0"], dc["ck0"], dc["h"], dc["k"], dc["confirm"], dc["ctx_handshake"],
			dc["psk_salt"], dc["cpace"], dc["sym"], dc["cpace_ci"], dc["cpace_ad"], dc["tr_i2r"], dc["tr_r2i"],
			"HDR_XX", "HDR_IK", "CTX_APP", "MODE_PSK", "MODE_NOPSK", "PSK_HINT_ON", "PSK_HINT_NONE", "ZERO_PSK", "ROLE_INIT", "ROLE_RESP",
			"TAG_CK0", "TAG_PSK_EX", "TAG_CPACE", "TAG_SYM",
			"TAG_XX_EE", "TAG_XX_KE", "TAG_XX_ES", "TAG_XX_KSR", "TAG_XX_SE", "TAG_XX_KSI",
			"TAG_IK_ES", "TAG_IK_KSR", "TAG_IK_EE", "TAG_IK_SE", "TAG_IK_KE", "TAG_IK_KSI",
			"TAG_TR_I2R",
			"LBL_XX_F2", "LBL_XX_F2C", "LBL_XX_F3A", "LBL_XX_F3B", "LBL_XX_F4",
			"LBL_IK_F1A", "LBL_IK_F1O", "LBL_IK_F1B", "LBL_IK_F1I",
			"LBL_IK_F2A", "LBL_IK_F2PRE", "LBL_IK_F2S", "LBL_IK_F2POST", "LBL_IK_F2C",
			"ROLE_R1", "ROLE_I1", "ROLE_R2",
		)
		aeadDecl := pvV2AEADHSDecl + pvV2AEADCFDecl + pvV2AEAD3CFDecl + pvV2AEAD2CFDecl + pvV2AEAD1CFDecl
		hdr := pvV2Header(pvDHCRQCDecl, "", aeadDecl, pvV2CPaceCRQCDecl)
		body := strings.NewReplacer(
			"__CONST_DECL__", constDecl,
			"__DOM_ID__", dc["id"],
			"__DOM_H0__", dc["h0"],
			"__DOM_CK0__", dc["ck0"],
			"__DOM_H__", dc["h"],
			"__DOM_K__", dc["k"],
			"__DOM_CONFIRM__", dc["confirm"],
			"__DOM_CTX_HS__", dc["ctx_handshake"],
			"__DOM_PSK_SALT__", dc["psk_salt"],
			"__DOM_CPACE__", dc["cpace"],
			"__DOM_SYM__", dc["sym"],
			"__DOM_CPACE_CI__", dc["cpace_ci"],
			"__DOM_CPACE_AD__", dc["cpace_ad"],
			"__DOM_TR_I2R__", dc["tr_i2r"],
			"__DOM_TR_R2I__", dc["tr_r2i"],
		).Replace(fmt.Sprintf(pvV2DowngradeTemplate, hdr))
		return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 6}, nil
	}
}
