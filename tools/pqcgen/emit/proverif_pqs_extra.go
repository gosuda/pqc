package emit

import (
	"fmt"
	"strings"
)

const pvV2XXToIKResumeTemplate = `%s
(* Domain constants encoded from spec/protocol/cascade_pqs.yml *)
__CONST_DECL__

(* Local peer session ticket stores (NextPSK, NextPSKID) *)
free init_ticket_ch : channel [private].
free resp_ticket_ch : channel [private].

free si_priv_id : bitstring [private].
free m_resume_i2r : bitstring [private].
free m_resume_r2i : bitstring [private].

event RespResumeFinished(dh_pk, kem_pk, bitstring, key, key).
event InitResumeAccepted(dh_pk, kem_pk, bitstring, key, key).
event RespResumeConfirmed(dh_pk, kem_pk, bitstring, key, key).

query attacker(si_priv_id).
query attacker(m_resume_i2r).
query attacker(m_resume_r2i).
query rpk0 : dh_pk, rpk1 : kem_pk, pid : bitstring, k1 : key, k2 : key;
  event(InitResumeAccepted(rpk0, rpk1, pid, k1, k2)) ==> event(RespResumeFinished(rpk0, rpk1, pid, k1, k2)).
query rpk0 : dh_pk, rpk1 : kem_pk, pid : bitstring, k1 : key, k2 : key;
  event(RespResumeConfirmed(rpk0, rpk1, pid, k1, k2)) ==> event(InitResumeAccepted(rpk0, rpk1, pid, k1, k2)).

let InitiatorXX(is0 : dh_sk, is1 : kem_sk, rpk0_exp : dh_pk, rpk1_exp : kem_pk) =
  new e_i : dh_sk;
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let f1 = (HDR_XX, pk_dh(e_i), kem_pk_of(ek_i)) in
  let h1 = mix_h(__DOM_H__, LBL_XX_F1, h0, f1) in
  out(c, f1);

  in(c, (e_r : dh_pk, ct_ei : bitstring, f2_ct : bitstring));
  let h2a = mix_h(__DOM_H__, LBL_XX_F2A, h1, (e_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let ck1 = mix_k(mix_k(ck0, TAG_XX_EE, dh(e_i, e_r)), TAG_XX_KE, ss_ei) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let (rpk0 : dh_pk, rpk1 : kem_pk, conf_r : bitstring) = aead_dec(f2_ct, k_hyb1, (__DOM_CTX_HS__, h2b)) in
  if conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b) then
  if rpk0 = rpk0_exp && rpk1 = rpk1_exp then
  let h2 = mix_h(__DOM_H__, LBL_XX_F2C, h2b, f2_ct) in

  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let block3a = aead_enc(k_hyb2, (__DOM_CTX_HS__, h2), ct_sr) in
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h2, block3a) in
  let ck2 = mix_k(mix_k(ck1, TAG_XX_ES, dh(e_i, rpk0)), TAG_XX_KSR, ss_sr) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2, h3a) in
  let conf_i = hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2, h3a) in
  let block3b = aead_enc(k_hyb2a, (__DOM_CTX_HS__, h3a), (pk_dh(is0), kem_pk_of(is1), si_priv_id, conf_i)) in
  let h3 = mix_h(__DOM_H__, LBL_XX_F3B, h3a, block3b) in
  out(c, (block3a, block3b));

  in(c, f4_ct : bitstring);
  let k_hyb3 = hkdf_k(__DOM_K__, LBL_XX_F4, ck2, h3) in
  let (ct_si : bitstring, conf_r2 : bitstring) = aead_dec(f4_ct, k_hyb3, (__DOM_CTX_HS__, h3)) in
  if conf_r2 = hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2, h3) then
  let h_fin = mix_h(__DOM_H__, LBL_XX_F4, h3, f4_ct) in
  let ss_si = kem_dec(ct_si, is1) in
  let ck_fin = mix_k(mix_k(ck2, TAG_XX_SE, dh(is0, e_r)), TAG_XX_KSI, ss_si) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let next_psk = hkdf_bs(__DOM_PSK_NEXT__, ck_fin, h_fin) in
  let next_psk_id = hkdf_bs(__DOM_PSK_ID__, ck_fin, h_fin) in
  out(c, aead_enc(ki2r, TAG_TR_I2R, TAG_XX_CONFIRM));
  out(init_ticket_ch, (next_psk, next_psk_id)).

let ResponderXX(rs0 : dh_sk, rs1 : kem_sk, ipk0_exp : dh_pk, ipk1_exp : kem_pk) =
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  in(c, (=HDR_XX, e_i_pub : dh_pk, ek_i_pub : kem_pk));
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let h1 = mix_h(__DOM_H__, LBL_XX_F1, h0, (HDR_XX, e_i_pub, ek_i_pub)) in

  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2a = mix_h(__DOM_H__, LBL_XX_F2A, h1, (pk_dh(e_r), ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
  let ck1 = mix_k(mix_k(ck0, TAG_XX_EE, dh(e_r, e_i_pub)), TAG_XX_KE, ss_ei) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b) in
  let f2_ct = aead_enc(k_hyb1, (__DOM_CTX_HS__, h2b), (pk_dh(rs0), kem_pk_of(rs1), conf_r)) in
  let h2 = mix_h(__DOM_H__, LBL_XX_F2C, h2b, f2_ct) in
  out(c, (pk_dh(e_r), ct_ei, f2_ct));

  in(c, (block3a : bitstring, block3b : bitstring));
  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2) in
  let ct_sr = aead_dec(block3a, k_hyb2, (__DOM_CTX_HS__, h2)) in
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h2, block3a) in
  let ss_sr = kem_dec(ct_sr, rs1) in
  let ck2 = mix_k(mix_k(ck1, TAG_XX_ES, dh(rs0, e_i_pub)), TAG_XX_KSR, ss_sr) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2, h3a) in
  let (ipk0 : dh_pk, ipk1 : kem_pk, id_priv : bitstring, conf_i : bitstring) = aead_dec(block3b, k_hyb2a, (__DOM_CTX_HS__, h3a)) in
  if conf_i = hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2, h3a) then
  if ipk0 = ipk0_exp && ipk1 = ipk1_exp then
  let h3 = mix_h(__DOM_H__, LBL_XX_F3B, h3a, block3b) in

  let k_hyb3 = hkdf_k(__DOM_K__, LBL_XX_F4, ck2, h3) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  let conf_r2 = hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2, h3) in
  let f4_ct = aead_enc(k_hyb3, (__DOM_CTX_HS__, h3), (ct_si, conf_r2)) in
  let h_fin = mix_h(__DOM_H__, LBL_XX_F4, h3, f4_ct) in
  let ck_fin = mix_k(mix_k(ck2, TAG_XX_SE, dh(e_r, ipk0)), TAG_XX_KSI, ss_si) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  out(c, f4_ct);

  (* Responder releases NextPSK only after PeerConfirmed *)
  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
  let next_psk = hkdf_bs(__DOM_PSK_NEXT__, ck_fin, h_fin) in
  let next_psk_id = hkdf_bs(__DOM_PSK_ID__, ck_fin, h_fin) in
  out(resp_ticket_ch, (next_psk, next_psk_id)).

let InitiatorIKResume(is0 : dh_sk, is1 : kem_sk, rpk0 : dh_pk, rpk1 : kem_pk) =
  in(init_ticket_ch, (next_psk : bitstring, next_psk_id : bitstring));
  new e_i : dh_sk;
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let prk_psk = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, next_psk) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, rpk0, rpk1)) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, pk_dh(e_i))) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh(e_i, rpk0)) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h1a, (kem_pk_of(ek_i), ct_sr)) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let inner_enc = aead_enc(k_f1i, (__DOM_CTX_HS__, h1b), (pk_dh(is0), kem_pk_of(is1), si_priv_id, next_psk_id)) in
  let f1_outer = aead_enc(k_f1o, (__DOM_CTX_HS__, h1a), (kem_pk_of(ek_i), ct_sr, inner_enc)) in
  let h1 = mix_h(__DOM_H__, LBL_IK_F1C, h1b, f1_outer) in
  out(c, (HDR_IK, pk_dh(e_i), f1_outer));

  in(c, (e_r : dh_pk, ct_ei : bitstring, f2_outer : bitstring));
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1, (e_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_PSK) in
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let ck2a = mix_k(mix_k(mix_k(mix_k(ck1b, TAG_IK_EE, dh(e_i, e_r)), TAG_IK_SE, dh(is0, e_r)), TAG_IK_KE, ss_ei), TAG_SYM, k_sym) in
  let k_f2pre = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a, h2b) in
  let (ct_si : bitstring, f2_inner : bitstring) = aead_dec(f2_outer, k_f2pre, (__DOM_CTX_HS__, h2b)) in
  let ss_si = kem_dec(ct_si, is1) in
  let ck_fin = mix_k(ck2a, TAG_IK_KSI, ss_si) in
  let h2c = mix_h(__DOM_H__, LBL_IK_F2S, h2b, ct_si) in
  let k_f2post = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin, h2c) in
  let conf_r = aead_dec(f2_inner, k_f2post, (__DOM_CTX_HS__, h2c)) in
  if conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin, h2c) then
  let h_fin = mix_h(__DOM_H__, LBL_IK_F2C, h2c, f2_outer) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  event InitResumeAccepted(rpk0, rpk1, next_psk_id, ki2r, kr2i);
  out(c, aead_enc(ki2r, TAG_TR_I2R, m_resume_i2r)).

let ResponderIKResume(rs0 : dh_sk, rs1 : kem_sk, ipk0_exp : dh_pk, ipk1_exp : kem_pk) =
  in(resp_ticket_ch, (next_psk : bitstring, expected_pid : bitstring));
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  let prk_psk = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, next_psk) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  in(c, (=HDR_IK, e_i_pub : dh_pk, f1_outer : bitstring));
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, pk_dh(rs0), kem_pk_of(rs1))) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, e_i_pub)) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh(rs0, e_i_pub)) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let (ek_i_pub : kem_pk, ct_sr : bitstring, inner_enc : bitstring) = aead_dec(f1_outer, k_f1o, (__DOM_CTX_HS__, h1a)) in
  let ss_sr = kem_dec(ct_sr, rs1) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h1a, (ek_i_pub, ct_sr)) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let (ipk0 : dh_pk, ipk1 : kem_pk, id_priv : bitstring, pid : bitstring) = aead_dec(inner_enc, k_f1i, (__DOM_CTX_HS__, h1b)) in
  if ipk0 = ipk0_exp && ipk1 = ipk1_exp && pid = expected_pid then
  let h1 = mix_h(__DOM_H__, LBL_IK_F1C, h1b, f1_outer) in

  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1, (pk_dh(e_r), ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_PSK) in
  let ck2a = mix_k(mix_k(mix_k(mix_k(ck1b, TAG_IK_EE, dh(e_r, e_i_pub)), TAG_IK_SE, dh(e_r, ipk0)), TAG_IK_KE, ss_ei), TAG_SYM, k_sym) in
  let k_f2pre = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a, h2b) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  let ck_fin = mix_k(ck2a, TAG_IK_KSI, ss_si) in
  let h2c = mix_h(__DOM_H__, LBL_IK_F2S, h2b, ct_si) in
  let k_f2post = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin, h2c) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin, h2c) in
  let f2_inner = aead_enc(k_f2post, (__DOM_CTX_HS__, h2c), conf_r) in
  let f2_outer = aead_enc(k_f2pre, (__DOM_CTX_HS__, h2b), (ct_si, f2_inner)) in
  let h_fin = mix_h(__DOM_H__, LBL_IK_F2C, h2c, f2_outer) in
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
  let is0 = id_dh(__DOM_ID__, seed_i) in
  let is1 = id_kem(__DOM_ID__, seed_i) in
  let rs0 = id_dh(__DOM_ID__, seed_r) in
  let rs1 = id_kem(__DOM_ID__, seed_r) in
  (* Only Responder static key is public; Initiator identity remains hidden *)
  out(c, (pk_dh(rs0), kem_pk_of(rs1)));
  (
    (!InitiatorXX(is0, is1, pk_dh(rs0), kem_pk_of(rs1))) |
    (!ResponderXX(rs0, rs1, pk_dh(is0), kem_pk_of(is1))) |
    (!InitiatorIKResume(is0, is1, pk_dh(rs0), kem_pk_of(rs1))) |
    (!ResponderIKResume(rs0, rs1, pk_dh(is0), kem_pk_of(is1)))
  )
`

const pvV2ThreeStageTemplate = `%s
(* Domain constants encoded from spec/protocol/cascade_pqs.yml *)
__CONST_DECL__

free m_i2r : bitstring [private].
free m_r2i : bitstring [private].
free pub_msg : bitstring.

event RespFinished(dh_pk, kem_pk, kem_pk, dh_pk, kem_pk, kem_pk, key, key).
event InitAccepted(dh_pk, kem_pk, kem_pk, dh_pk, kem_pk, kem_pk, key, key).
event RespConfirmed(dh_pk, kem_pk, kem_pk, dh_pk, kem_pk, kem_pk, key, key).

query attacker(m_i2r).
query attacker(m_r2i).
query ipk0 : dh_pk, ipk1 : kem_pk, ipk2 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, rpk2 : kem_pk, k1 : key, k2 : key;
  event(InitAccepted(ipk0, ipk1, ipk2, rpk0, rpk1, rpk2, k1, k2)) ==>
  event(RespFinished(ipk0, ipk1, ipk2, rpk0, rpk1, rpk2, k1, k2)).
query ipk0 : dh_pk, ipk1 : kem_pk, ipk2 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, rpk2 : kem_pk, k1 : key, k2 : key;
  event(RespConfirmed(ipk0, ipk1, ipk2, rpk0, rpk1, rpk2, k1, k2)) ==>
  event(InitAccepted(ipk0, ipk1, ipk2, rpk0, rpk1, rpk2, k1, k2)).

let Initiator3(is0 : dh_sk, is1 : kem_sk, is2 : kem_sk, exp_rpk0 : dh_pk, exp_rpk1 : kem_pk, exp_rpk2 : kem_pk, peer_kind : bitstring) =
  new e_i : dh_sk;
  out(c, e_i);
  new ek_i1 : kem_sk;
  out(c, ek_i1);
  new ek_i2 : kem_sk;
  new r_sr1 : kem_rand;
  out(c, r_sr1);
  new r_sr2 : kem_rand;
  let h0 = sha512_h0(__DOM_H0__, HDR_XX3) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let f1 = (HDR_XX3, pk_dh(e_i), kem_pk_of(ek_i1), kem_pk_of(ek_i2)) in
  let h1 = mix_h(__DOM_H__, LBL_XX_F1, h0, f1) in
  out(c, f1);

  (* Flight 2: Stage 0 DH + Stage 1 ML-KEM broken; Stage 2 HQC-5 honest *)
  in(c, (e_r : dh_pk, ct_ei1 : bitstring, ct_ei2 : bitstring, f2_ct : bitstring));
  let h2a = mix_h(__DOM_H__, LBL_XX_F2A, h1, (e_r, ct_ei1, ct_ei2)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
  let ss_ei2 = kem_dec(ct_ei2, ek_i2) in
  let ck1 = mix_k(mix_k(mix_k(ck0, TAG_XX_EE, dh_pub(pk_dh(e_i), e_r)), TAG_XX_KE1, broken_s01(ct_ei1)), TAG_XX_KE2, ss_ei2) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let (rpk0 : dh_pk, rpk1 : kem_pk, rpk2 : kem_pk, conf_r : bitstring) = aead_dec(f2_ct, k_hyb1, (__DOM_CTX_HS__, h2b)) in
  if conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b) then
  if rpk0 = exp_rpk0 && rpk1 = exp_rpk1 && rpk2 = exp_rpk2 then
  let h2 = mix_h(__DOM_H__, LBL_XX_F2C, h2b, f2_ct) in

  (* Flight 3 *)
  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2) in
  let ct_sr1 = kem_ct(rpk1, r_sr1) in
  let ct_sr2 = kem_ct(rpk2, r_sr2) in
  let ss_sr2 = kem_ss(rpk2, r_sr2) in
  let block3a = aead_enc(k_hyb2, (__DOM_CTX_HS__, h2), (ct_sr1, ct_sr2)) in
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h2, block3a) in
  let ck2 = mix_k(mix_k(mix_k(ck1, TAG_XX_ES, dh_pub(pk_dh(e_i), rpk0)), TAG_XX_KSR1, broken_s01(ct_sr1)), TAG_XX_KSR2, ss_sr2) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2, h3a) in
  let conf_i = hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2, h3a) in
  let block3b = aead_enc(k_hyb2a, (__DOM_CTX_HS__, h3a), (pk_dh(is0), kem_pk_of(is1), kem_pk_of(is2), conf_i)) in
  let h3 = mix_h(__DOM_H__, LBL_XX_F3B, h3a, block3b) in
  out(c, (block3a, block3b));

  (* Flight 4 *)
  in(c, f4_ct : bitstring);
  let k_hyb3 = hkdf_k(__DOM_K__, LBL_XX_F4, ck2, h3) in
  let (ct_si1 : bitstring, ct_si2 : bitstring, conf_r2 : bitstring) = aead_dec(f4_ct, k_hyb3, (__DOM_CTX_HS__, h3)) in
  if conf_r2 = hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2, h3) then
  let h_fin = mix_h(__DOM_H__, LBL_XX_F4, h3, f4_ct) in
  let ss_si2 = kem_dec(ct_si2, is2) in
  let ck_fin = mix_k(mix_k(mix_k(ck2, TAG_XX_SE, dh_pub(pk_dh(is0), e_r)), TAG_XX_KSI1, broken_s01(ct_si1)), TAG_XX_KSI2, ss_si2) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  if peer_kind = PEER_HONEST then
    (event InitAccepted(pk_dh(is0), kem_pk_of(is1), kem_pk_of(is2), rpk0, rpk1, rpk2, ki2r, kr2i);
     out(c, aead_enc(ki2r, TAG_TR_I2R, m_i2r)))
  else
    out(c, aead_enc(ki2r, TAG_TR_I2R, pub_msg)).

let Responder3(rs0 : dh_sk, rs1 : kem_sk, rs2 : kem_sk, exp_ipk0 : dh_pk, exp_ipk1 : kem_pk, exp_ipk2 : kem_pk, peer_kind : bitstring) =
  new e_r : dh_sk;
  out(c, e_r);
  new r_ei1 : kem_rand;
  out(c, r_ei1);
  new r_ei2 : kem_rand;
  new r_si1 : kem_rand;
  out(c, r_si1);
  new r_si2 : kem_rand;
  in(c, (=HDR_XX3, e_i_pub : dh_pk, ek_i1_pub : kem_pk, ek_i2_pub : kem_pk));
  let h0 = sha512_h0(__DOM_H0__, HDR_XX3) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let h1 = mix_h(__DOM_H__, LBL_XX_F1, h0, (HDR_XX3, e_i_pub, ek_i1_pub, ek_i2_pub)) in

  let ct_ei1 = kem_ct(ek_i1_pub, r_ei1) in
  let ct_ei2 = kem_ct(ek_i2_pub, r_ei2) in
  let ss_ei2 = kem_ss(ek_i2_pub, r_ei2) in
  let h2a = mix_h(__DOM_H__, LBL_XX_F2A, h1, (pk_dh(e_r), ct_ei1, ct_ei2)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
  let ck1 = mix_k(mix_k(mix_k(ck0, TAG_XX_EE, dh_pub(e_i_pub, pk_dh(e_r))), TAG_XX_KE1, broken_s01(ct_ei1)), TAG_XX_KE2, ss_ei2) in
  let k_hyb1 = hkdf_k(__DOM_K__, LBL_XX_F2, ck1, h2b) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck1, h2b) in
  let f2_ct = aead_enc(k_hyb1, (__DOM_CTX_HS__, h2b), (pk_dh(rs0), kem_pk_of(rs1), kem_pk_of(rs2), conf_r)) in
  let h2 = mix_h(__DOM_H__, LBL_XX_F2C, h2b, f2_ct) in
  out(c, (pk_dh(e_r), ct_ei1, ct_ei2, f2_ct));

  in(c, (block3a : bitstring, block3b : bitstring));
  let k_hyb2 = hkdf_k(__DOM_K__, LBL_XX_F3A, ck1, h2) in
  let (ct_sr1 : bitstring, ct_sr2 : bitstring) = aead_dec(block3a, k_hyb2, (__DOM_CTX_HS__, h2)) in
  let h3a = mix_h(__DOM_H__, LBL_XX_F3A, h2, block3a) in
  let ss_sr2 = kem_dec(ct_sr2, rs2) in
  let ck2 = mix_k(mix_k(mix_k(ck1, TAG_XX_ES, dh_pub(e_i_pub, pk_dh(rs0))), TAG_XX_KSR1, broken_s01(ct_sr1)), TAG_XX_KSR2, ss_sr2) in
  let k_hyb2a = hkdf_k(__DOM_K__, LBL_XX_F3B, ck2, h3a) in
  let (ipk0 : dh_pk, ipk1 : kem_pk, ipk2 : kem_pk, conf_i : bitstring) = aead_dec(block3b, k_hyb2a, (__DOM_CTX_HS__, h3a)) in
  if conf_i = hkdf_cf(__DOM_CONFIRM__, ROLE_I1, ck2, h3a) then
  if ipk0 = exp_ipk0 && ipk1 = exp_ipk1 && ipk2 = exp_ipk2 then
  let h3 = mix_h(__DOM_H__, LBL_XX_F3B, h3a, block3b) in

  let k_hyb3 = hkdf_k(__DOM_K__, LBL_XX_F4, ck2, h3) in
  let ct_si1 = kem_ct(ipk1, r_si1) in
  let ct_si2 = kem_ct(ipk2, r_si2) in
  let ss_si2 = kem_ss(ipk2, r_si2) in
  let conf_r2 = hkdf_cf(__DOM_CONFIRM__, ROLE_R2, ck2, h3) in
  let f4_ct = aead_enc(k_hyb3, (__DOM_CTX_HS__, h3), (ct_si1, ct_si2, conf_r2)) in
  let h_fin = mix_h(__DOM_H__, LBL_XX_F4, h3, f4_ct) in
  let ck_fin = mix_k(mix_k(mix_k(ck2, TAG_XX_SE, dh_pub(ipk0, pk_dh(e_r))), TAG_XX_KSI1, broken_s01(ct_si1)), TAG_XX_KSI2, ss_si2) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  event RespFinished(ipk0, ipk1, ipk2, pk_dh(rs0), kem_pk_of(rs1), kem_pk_of(rs2), ki2r, kr2i);
  out(c, f4_ct);

  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
  if peer_kind = PEER_HONEST then
    (event RespConfirmed(ipk0, ipk1, ipk2, pk_dh(rs0), kem_pk_of(rs1), kem_pk_of(rs2), ki2r, kr2i);
     out(c, aead_enc(kr2i, TAG_TR_R2I, m_r2i)))
  else
    out(c, aead_enc(kr2i, TAG_TR_R2I, pub_msg)).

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
  (* Stage 0 classical AND Stage 1 PQ (static + ephemeral) completely compromised; Stage 2 HQC-5 honest *)
  out(c, (is0, is1, rs0, rs1));
  (
    (!Initiator3(is0, is1, is2, pk_dh(rs0), kem_pk_of(rs1), kem_pk_of(rs2), PEER_HONEST)) |
    (!Initiator3(is0, is1, is2, pk_dh(ds0), kem_pk_of(ds1), kem_pk_of(ds2), PEER_DISHONEST)) |
    (!Responder3(rs0, rs1, rs2, pk_dh(is0), kem_pk_of(is1), kem_pk_of(is2), PEER_HONEST)) |
    (!Responder3(rs0, rs1, rs2, pk_dh(ds0), kem_pk_of(ds1), kem_pk_of(ds2), PEER_DISHONEST)) |
    (phase 1; out(c, (is2, rs2)))
  )
`

const pvV2PCS2EpochTemplate = `%s
(* Domain constants encoded from spec/protocol/cascade_pqs.yml *)
__CONST_DECL__

(* Authenticated passive-observation channels for bilateral FrameKEMRatchet PCS healing *)
free pcs_init_ch : channel [private].
free pcs_resp_ch : channel [private].
free m_epoch1_i2r : bitstring [private].
free m_epoch1_r2i : bitstring [private].
free m_epoch1_seg1 : bitstring [private].

event RespRatchetDone(key, key, key, key, bitstring).
event InitRatchetDone(key, key, key, key, bitstring).

query attacker(m_epoch1_i2r).
query attacker(m_epoch1_r2i).
query attacker(m_epoch1_seg1).
query k1 : key, k2 : key, hp1 : key, hp2 : key, rr : bitstring;
  event(InitRatchetDone(k1, k2, hp1, hp2, rr)) ==> event(RespRatchetDone(k1, k2, hp1, hp2, rr)).

let RatchetInitiator(r_root0 : bitstring) =
  new e_r : dh_sk;
  (* Leak classical ephemeral DH to prove PQ PCS healing even under CRQC *)
  out(c, e_r);
  new ek_r : kem_sk;
  let init_frame = (RATCHET_ID_1, pk_dh(e_r), kem_pk_of(ek_r)) in
  out(c, init_frame);
  out(pcs_init_ch, init_frame);

  in(pcs_resp_ch, (=RATCHET_ID_1, =EPOCH_1, e_r2_pub : dh_pk, ct_r : bitstring, cf_tag : bitstring));
  let h_r = mix_h(__DOM_RATCHET_H__, RATCHET_ID_1, EPOCH_1, (pk_dh(e_r), kem_pk_of(ek_r), e_r2_pub, ct_r)) in
  let ss_r = kem_dec(ct_r, ek_r) in
  let rk1 = mix_k(r_root0, TAG_R_DH, dh_pub(pk_dh(e_r), e_r2_pub)) in
  let rk_fin = mix_k(rk1, TAG_R_PQ, ss_r) in
  if cf_tag = hkdf_bs(__DOM_RATCHET_CONFIRM__, rk_fin, h_r) then
  let c_i2r_1 = hkdf_bs(__DOM_R_C_I2R__, rk_fin, h_r) in
  let c_r2i_1 = hkdf_bs(__DOM_R_C_R2I__, rk_fin, h_r) in
  let k_hp_i2r_1 = hkdf_tr(__DOM_R_HP_I2R__, rk_fin, h_r) in
  let k_hp_r2i_1 = hkdf_tr(__DOM_R_HP_R2I__, rk_fin, h_r) in
  let r_root_1 = hkdf_bs(__DOM_R_ROOT__, rk_fin, h_r) in
  let seg_k0 = hkdf_tr(__DOM_SEG_K__, c_i2r_1, SEG_0) in
  let seg_iv0 = hkdf_bs(__DOM_SEG_IV__, c_i2r_1, SEG_0) in
  let c_i2r_1_s1 = hkdf_bs(__DOM_SEG_NXT__, c_i2r_1, SEG_0) in
  let seg_k1 = hkdf_tr(__DOM_SEG_K__, c_i2r_1_s1, SEG_1) in
  let seg_iv1 = hkdf_bs(__DOM_SEG_IV__, c_i2r_1_s1, SEG_1) in
  let seg_k_r2i = hkdf_tr(__DOM_SEG_K__, c_r2i_1, SEG_0) in
  event InitRatchetDone(seg_k0, seg_k_r2i, k_hp_i2r_1, k_hp_r2i_1, r_root_1);
  out(c, aead_enc(seg_k0, seg_iv0, m_epoch1_i2r));
  out(c, aead_enc(seg_k1, seg_iv1, m_epoch1_seg1)).

let RatchetResponder(r_root0 : bitstring) =
  new e_r2 : dh_sk;
  out(c, e_r2);
  new r_kem : kem_rand;
  in(pcs_init_ch, (=RATCHET_ID_1, e_r_pub : dh_pk, ek_r_pub : kem_pk));
  let ct_r = kem_ct(ek_r_pub, r_kem) in
  let ss_r = kem_ss(ek_r_pub, r_kem) in
  let h_r = mix_h(__DOM_RATCHET_H__, RATCHET_ID_1, EPOCH_1, (e_r_pub, ek_r_pub, pk_dh(e_r2), ct_r)) in
  let rk1 = mix_k(r_root0, TAG_R_DH, dh_pub(e_r_pub, pk_dh(e_r2))) in
  let rk_fin = mix_k(rk1, TAG_R_PQ, ss_r) in
  let cf_tag = hkdf_bs(__DOM_RATCHET_CONFIRM__, rk_fin, h_r) in
  let c_i2r_1 = hkdf_bs(__DOM_R_C_I2R__, rk_fin, h_r) in
  let c_r2i_1 = hkdf_bs(__DOM_R_C_R2I__, rk_fin, h_r) in
  let k_hp_i2r_1 = hkdf_tr(__DOM_R_HP_I2R__, rk_fin, h_r) in
  let k_hp_r2i_1 = hkdf_tr(__DOM_R_HP_R2I__, rk_fin, h_r) in
  let r_root_1 = hkdf_bs(__DOM_R_ROOT__, rk_fin, h_r) in
  let seg_k0 = hkdf_tr(__DOM_SEG_K__, c_i2r_1, SEG_0) in
  let seg_k_r2i = hkdf_tr(__DOM_SEG_K__, c_r2i_1, SEG_0) in
  let seg_iv_r2i = hkdf_bs(__DOM_SEG_IV__, c_r2i_1, SEG_0) in
  event RespRatchetDone(seg_k0, seg_k_r2i, k_hp_i2r_1, k_hp_r2i_1, r_root_1);
  let resp_frame = (RATCHET_ID_1, EPOCH_1, pk_dh(e_r2), ct_r, cf_tag) in
  out(c, resp_frame);
  out(pcs_resp_ch, resp_frame);
  out(c, aead_enc(seg_k_r2i, seg_iv_r2i, m_epoch1_r2i)).

process
  (* Compromise entire Epoch 0 transport, header-mask, and ratchet root state in phase 0 *)
  new ck_ep0 : bitstring;
  new h_ep0 : bitstring;
  let c_i2r_0 = hkdf_bs(__DOM_TR_I2R__, ck_ep0, h_ep0) in
  let c_r2i_0 = hkdf_bs(__DOM_TR_R2I__, ck_ep0, h_ep0) in
  let k_hp_i2r_0 = hkdf_tr(__DOM_HP_I2R__, ck_ep0, h_ep0) in
  let k_hp_r2i_0 = hkdf_tr(__DOM_HP_R2I__, ck_ep0, h_ep0) in
  let r_root_0 = hkdf_bs(__DOM_RATCHET_0__, ck_ep0, h_ep0) in
  out(c, (c_i2r_0, c_r2i_0, k_hp_i2r_0, k_hp_r2i_0, r_root_0));
  (RatchetInitiator(r_root_0) | RatchetResponder(r_root_0))
`

func emitCascadeV2XXToIKResume(doms ProtocolDomainSet) func(string) (ProVerifArtifact, error) {
	return func(name string) (ProVerifArtifact, error) {
		dc, err := pqsConsts(doms.PQS, "id", "h0", "ck0", "h", "k", "confirm", "ctx_handshake", "psk_salt", "sym", "tr_i2r", "tr_r2i", "psk_next", "psk_id")
		if err != nil {
			return ProVerifArtifact{}, err
		}
		constDecl := pvConstDecl(
			dc["id"], dc["h0"], dc["ck0"], dc["h"], dc["k"], dc["confirm"], dc["ctx_handshake"],
			dc["psk_salt"], dc["sym"], dc["tr_i2r"], dc["tr_r2i"], dc["psk_next"], dc["psk_id"],
			"HDR_XX", "HDR_IK", "MODE_NOPSK", "MODE_PSK", "TAG_XX_CONFIRM",
			"TAG_CK0", "TAG_PSK_EX", "TAG_SYM", "TAG_XX_EE", "TAG_XX_KE", "TAG_XX_ES", "TAG_XX_KSR", "TAG_XX_SE", "TAG_XX_KSI",
			"TAG_IK_ES", "TAG_IK_KSR", "TAG_IK_EE", "TAG_IK_SE", "TAG_IK_KE", "TAG_IK_KSI", "TAG_TR_I2R", "TAG_TR_R2I",
			"LBL_XX_F1", "LBL_XX_F2A", "LBL_MODE", "LBL_XX_F2", "LBL_XX_F2C", "LBL_XX_F3A", "LBL_XX_F3B", "LBL_XX_F4",
			"LBL_IK_F1A", "LBL_IK_F1O", "LBL_IK_F1B", "LBL_IK_F1I", "LBL_IK_F1C", "LBL_IK_F2A", "LBL_IK_F2PRE", "LBL_IK_F2S", "LBL_IK_F2POST", "LBL_IK_F2C",
			"ROLE_R1", "ROLE_I1", "ROLE_R2",
		)
		hdr := pvV2Header(pvDHStandardDecl, "", "", true)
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
			"__DOM_SYM__", dc["sym"],
			"__DOM_TR_I2R__", dc["tr_i2r"],
			"__DOM_TR_R2I__", dc["tr_r2i"],
			"__DOM_PSK_NEXT__", dc["psk_next"],
			"__DOM_PSK_ID__", dc["psk_id"],
		).Replace(fmt.Sprintf(pvV2XXToIKResumeTemplate, hdr))
		return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 5}, nil
	}
}

func emitCascadeV2ThreeStage(doms ProtocolDomainSet) func(string) (ProVerifArtifact, error) {
	return func(name string) (ProVerifArtifact, error) {
		dc, err := pqsConsts(doms.PQS, "id", "h0", "ck0", "h", "k", "confirm", "ctx_handshake", "tr_i2r", "tr_r2i")
		if err != nil {
			return ProVerifArtifact{}, err
		}
		constDecl := pvConstDecl(
			dc["id"], dc["h0"], dc["ck0"], dc["h"], dc["k"], dc["confirm"], dc["ctx_handshake"], dc["tr_i2r"], dc["tr_r2i"],
			"HDR_XX3", "MODE_NOPSK", "PEER_HONEST", "PEER_DISHONEST",
			"TAG_CK0", "TAG_XX_EE", "TAG_XX_KE1", "TAG_XX_KE2", "TAG_XX_ES", "TAG_XX_KSR1", "TAG_XX_KSR2",
			"TAG_XX_SE", "TAG_XX_KSI1", "TAG_XX_KSI2", "TAG_TR_I2R", "TAG_TR_R2I",
			"LBL_XX_F1", "LBL_XX_F2A", "LBL_MODE", "LBL_XX_F2", "LBL_XX_F2C", "LBL_XX_F3A", "LBL_XX_F3B", "LBL_XX_F4",
			"ROLE_R1", "ROLE_I1", "ROLE_R2",
		)
		hdr := pvV2Header(pvDHCRQCDecl, "fun broken_s01(bitstring) : bitstring.\n", "", true)
		body := strings.NewReplacer(
			"__CONST_DECL__", constDecl,
			"__DOM_ID__", dc["id"],
			"__DOM_H0__", dc["h0"],
			"__DOM_CK0__", dc["ck0"],
			"__DOM_H__", dc["h"],
			"__DOM_K__", dc["k"],
			"__DOM_CONFIRM__", dc["confirm"],
			"__DOM_CTX_HS__", dc["ctx_handshake"],
			"__DOM_TR_I2R__", dc["tr_i2r"],
			"__DOM_TR_R2I__", dc["tr_r2i"],
		).Replace(fmt.Sprintf(pvV2ThreeStageTemplate, hdr))
		return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 4}, nil
	}
}

func emitCascadeV2PCS2Epoch(doms ProtocolDomainSet) func(string) (ProVerifArtifact, error) {
	return func(name string) (ProVerifArtifact, error) {
		dc, err := pqsConsts(doms.PQS,
			"tr_i2r", "tr_r2i", "hp_i2r", "hp_r2i", "ratchet_0",
			"seg_k", "seg_iv", "seg_nxt",
			"ratchet_h", "ratchet_confirm", "ratchet_c_i2r", "ratchet_c_r2i",
			"ratchet_hp_i2r", "ratchet_hp_r2i", "ratchet_root",
		)
		if err != nil {
			return ProVerifArtifact{}, err
		}
		constDecl := pvConstDecl(
			dc["tr_i2r"], dc["tr_r2i"], dc["hp_i2r"], dc["hp_r2i"], dc["ratchet_0"],
			dc["seg_k"], dc["seg_iv"], dc["seg_nxt"],
			dc["ratchet_h"], dc["ratchet_confirm"], dc["ratchet_c_i2r"], dc["ratchet_c_r2i"],
			dc["ratchet_hp_i2r"], dc["ratchet_hp_r2i"], dc["ratchet_root"],
			"RATCHET_ID_1", "EPOCH_1", "TAG_R_DH", "TAG_R_PQ", "SEG_0", "SEG_1",
		)
		hdr := pvV2Header(pvDHCRQCDecl, "", "set preciseActions = true.\n", true)
		body := strings.NewReplacer(
			"__CONST_DECL__", constDecl,
			"__DOM_TR_I2R__", dc["tr_i2r"],
			"__DOM_TR_R2I__", dc["tr_r2i"],
			"__DOM_HP_I2R__", dc["hp_i2r"],
			"__DOM_HP_R2I__", dc["hp_r2i"],
			"__DOM_RATCHET_0__", dc["ratchet_0"],
			"__DOM_SEG_K__", dc["seg_k"],
			"__DOM_SEG_IV__", dc["seg_iv"],
			"__DOM_SEG_NXT__", dc["seg_nxt"],
			"__DOM_RATCHET_H__", dc["ratchet_h"],
			"__DOM_RATCHET_CONFIRM__", dc["ratchet_confirm"],
			"__DOM_R_C_I2R__", dc["ratchet_c_i2r"],
			"__DOM_R_C_R2I__", dc["ratchet_c_r2i"],
			"__DOM_R_HP_I2R__", dc["ratchet_hp_i2r"],
			"__DOM_R_HP_R2I__", dc["ratchet_hp_r2i"],
			"__DOM_R_ROOT__", dc["ratchet_root"],
		).Replace(fmt.Sprintf(pvV2PCS2EpochTemplate, hdr))
		return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 4}, nil
	}
}
