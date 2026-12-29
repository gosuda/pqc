package emit

import (
	"fmt"
	"strings"
)

const pvV2IKNormalFSTemplate = `%s
(* Threat-model scope: Pattern IK normal hybrid forward secrecy and mutual authentication
   with both classical DH (equational) and post-quantum KEM active under phase-1 compromise
   of all static keys (is0, is1, rs0, rs1). Dishonest-peer multi-party isolation and
   bidirectional PQ KCI (Responder-side and Initiator-side) for Pattern IK are verified
   under the strictly stronger CRQC adversary in cascade_v2_ik_crqc_stage0.pv. *)
(* Domain constants encoded from spec/protocol/cascade_pqs.yml *)
__CONST_DECL__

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
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, rpk0, rpk1)) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, pk_dh(e_i))) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh(e_i, rpk0)) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h0, (HDR_IK, pk_dh(e_i), kem_pk_of(ek_i), ct_sr)) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let inner_enc = aead_enc_hs(k_f1i, __DOM_CTX_HS__, LBL_IK_F1I, (pk_dh(is0), kem_pk_of(is1))) in
  let f1_outer = aead_enc_hs(k_f1o, __DOM_CTX_HS__, LBL_IK_F1O, (kem_pk_of(ek_i), ct_sr, inner_enc)) in
  out(c, (HDR_IK, pk_dh(e_i), f1_outer));

  (* Flight 2: ct_ei in cleartext prefix; mix ee, se, ss_ei before k_f2pre; ss_si before k_f2post *)
  in(c, (e_r : dh_pk, ct_ei : bitstring, f2_outer : bitstring));
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let h2b = mix_h(__DOM_H__, LBL_IK_F2A, h0, (MODE_NOPSK, pk_dh(e_i), kem_pk_of(ek_i), ct_sr, pk_dh(is0), kem_pk_of(is1), e_r, ct_ei)) in
  let ck2a = mix_k(mix_k(mix_k(ck1b, TAG_IK_EE, dh(e_i, e_r)), TAG_IK_SE, dh(is0, e_r)), TAG_IK_KE, ss_ei) in
  let k_f2pre = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a, h2b) in
  let (ct_si : bitstring, f2_inner : bitstring) = aead_dec_hs(f2_outer, k_f2pre, __DOM_CTX_HS__, LBL_IK_F2PRE) in
  let ss_si = kem_dec(ct_si, is1) in
  let ck_fin = mix_k(ck2a, TAG_IK_KSI, ss_si) in
  let h2c = mix_h(__DOM_H__, LBL_IK_F2S, h0, (MODE_NOPSK, pk_dh(e_i), kem_pk_of(ek_i), ct_sr, pk_dh(is0), kem_pk_of(is1), e_r, ct_ei, ct_si)) in
  let k_f2post = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin, h2c) in
  let cf_ok = aead_verify_cf(f2_inner, k_f2post, __DOM_CTX_HS__, LBL_IK_F2POST, hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin, h2c)) in
  let h_fin = mix_h(__DOM_H__, LBL_IK_F2C, h0, (MODE_NOPSK, pk_dh(e_i), kem_pk_of(ek_i), ct_sr, pk_dh(is0), kem_pk_of(is1), e_r, ct_ei, ct_si)) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  event InitAccepted(pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
  out(c, aead_enc(ki2r, TAG_TR_I2R, m_i2r)).

let Responder(rs0 : dh_sk, rs1 : kem_sk, exp_ipk0 : dh_pk, exp_ipk1 : kem_pk) =
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  in(c, (=HDR_IK, e_i_pub : dh_pk, f1_outer : bitstring));
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, pk_dh(rs0), kem_pk_of(rs1))) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, e_i_pub)) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh(rs0, e_i_pub)) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let (ek_i_pub : kem_pk, ct_sr : bitstring, inner_enc : bitstring) = aead_dec_hs(f1_outer, k_f1o, __DOM_CTX_HS__, LBL_IK_F1O) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h0, (HDR_IK, e_i_pub, ek_i_pub, ct_sr)) in
  let ss_sr = kem_dec(ct_sr, rs1) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec_hs(inner_enc, k_f1i, __DOM_CTX_HS__, LBL_IK_F1I) in
  if ipk0 = exp_ipk0 && ipk1 = exp_ipk1 then

  (* Flight 2 *)
  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2b = mix_h(__DOM_H__, LBL_IK_F2A, h0, (MODE_NOPSK, e_i_pub, ek_i_pub, ct_sr, ipk0, ipk1, pk_dh(e_r), ct_ei)) in
  let ck2a = mix_k(mix_k(mix_k(ck1b, TAG_IK_EE, dh(e_r, e_i_pub)), TAG_IK_SE, dh(e_r, ipk0)), TAG_IK_KE, ss_ei) in
  let k_f2pre = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a, h2b) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  let ck_fin = mix_k(ck2a, TAG_IK_KSI, ss_si) in
  let h2c = mix_h(__DOM_H__, LBL_IK_F2S, h0, (MODE_NOPSK, e_i_pub, ek_i_pub, ct_sr, ipk0, ipk1, pk_dh(e_r), ct_ei, ct_si)) in
  let k_f2post = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin, h2c) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin, h2c) in
  let f2_inner = aead_enc_cf(k_f2post, __DOM_CTX_HS__, LBL_IK_F2POST, conf_r) in
  let f2_outer = aead_enc_hs(k_f2pre, __DOM_CTX_HS__, LBL_IK_F2PRE, (ct_si, f2_inner)) in
  let h_fin = mix_h(__DOM_H__, LBL_IK_F2C, h0, (MODE_NOPSK, e_i_pub, ek_i_pub, ct_sr, ipk0, ipk1, pk_dh(e_r), ct_ei, ct_si)) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  out(c, (pk_dh(e_r), ct_ei));
  event RespFinished(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, f2_outer);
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

const pvV2IKCRQCTemplate = `%s
(* Threat-model scope: Pattern IK under CRQC (all classical DH values computed directly from
   public keys via dh_pub) with phase-1 PQ static compromise, attacker-controlled dishonest
   peer (ds0, ds1), and BOTH Responder-side and Initiator-side PQ KCI resistance. *)
(* Domain constants encoded from spec/protocol/cascade_pqs.yml *)
__CONST_DECL__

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
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, rpk0, rpk1)) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, pk_dh(e_i))) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh_pub(pk_dh(e_i), rpk0)) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h0, (HDR_IK, pk_dh(e_i), kem_pk_of(ek_i), ct_sr)) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let inner_enc = aead_enc_hs(k_f1i, __DOM_CTX_HS__, LBL_IK_F1I, (pk_dh(is0), kem_pk_of(is1))) in
  let f1_outer = aead_enc_hs(k_f1o, __DOM_CTX_HS__, LBL_IK_F1O, (kem_pk_of(ek_i), ct_sr, inner_enc)) in
  out(c, (HDR_IK, pk_dh(e_i), f1_outer));

  (* Flight 2: ct_ei in cleartext prefix; mix ee, se, ss_ei before k_f2pre; ss_si before k_f2post *)
  in(c, (e_r : dh_pk, ct_ei : bitstring, f2_outer : bitstring));
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let h2b = mix_h(__DOM_H__, LBL_IK_F2A, h0, (MODE_NOPSK, pk_dh(e_i), kem_pk_of(ek_i), ct_sr, pk_dh(is0), kem_pk_of(is1), e_r, ct_ei)) in
  let ck2a = mix_k(mix_k(mix_k(ck1b, TAG_IK_EE, dh_pub(pk_dh(e_i), e_r)), TAG_IK_SE, dh_pub(pk_dh(is0), e_r)), TAG_IK_KE, ss_ei) in
  let k_f2pre = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a, h2b) in
  let (ct_si : bitstring, f2_inner : bitstring) = aead_dec_hs(f2_outer, k_f2pre, __DOM_CTX_HS__, LBL_IK_F2PRE) in
  let ss_si = kem_dec(ct_si, is1) in
  let ck_fin = mix_k(ck2a, TAG_IK_KSI, ss_si) in
  let h2c = mix_h(__DOM_H__, LBL_IK_F2S, h0, (MODE_NOPSK, pk_dh(e_i), kem_pk_of(ek_i), ct_sr, pk_dh(is0), kem_pk_of(is1), e_r, ct_ei, ct_si)) in
  let k_f2post = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin, h2c) in
  let cf_ok = aead_verify_cf(f2_inner, k_f2post, __DOM_CTX_HS__, LBL_IK_F2POST, hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin, h2c)) in
  let h_fin = mix_h(__DOM_H__, LBL_IK_F2C, h0, (MODE_NOPSK, pk_dh(e_i), kem_pk_of(ek_i), ct_sr, pk_dh(is0), kem_pk_of(is1), e_r, ct_ei, ct_si)) in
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
  in(c, (=HDR_IK, e_i_pub : dh_pk, f1_outer : bitstring));
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, pk_dh(rs0), kem_pk_of(rs1))) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, e_i_pub)) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh_pub(e_i_pub, pk_dh(rs0))) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let (ek_i_pub : kem_pk, ct_sr : bitstring, inner_enc : bitstring) = aead_dec_hs(f1_outer, k_f1o, __DOM_CTX_HS__, LBL_IK_F1O) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h0, (HDR_IK, e_i_pub, ek_i_pub, ct_sr)) in
  let ss_sr = kem_dec(ct_sr, rs1) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec_hs(inner_enc, k_f1i, __DOM_CTX_HS__, LBL_IK_F1I) in
  if ipk0 = exp_ipk0 && ipk1 = exp_ipk1 then

  (* Flight 2 *)
  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2b = mix_h(__DOM_H__, LBL_IK_F2A, h0, (MODE_NOPSK, e_i_pub, ek_i_pub, ct_sr, ipk0, ipk1, pk_dh(e_r), ct_ei)) in
  let ck2a = mix_k(mix_k(mix_k(ck1b, TAG_IK_EE, dh_pub(e_i_pub, pk_dh(e_r))), TAG_IK_SE, dh_pub(ipk0, pk_dh(e_r))), TAG_IK_KE, ss_ei) in
  let k_f2pre = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a, h2b) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  let ck_fin = mix_k(ck2a, TAG_IK_KSI, ss_si) in
  let h2c = mix_h(__DOM_H__, LBL_IK_F2S, h0, (MODE_NOPSK, e_i_pub, ek_i_pub, ct_sr, ipk0, ipk1, pk_dh(e_r), ct_ei, ct_si)) in
  let k_f2post = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin, h2c) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin, h2c) in
  let f2_inner = aead_enc_cf(k_f2post, __DOM_CTX_HS__, LBL_IK_F2POST, conf_r) in
  let f2_outer = aead_enc_hs(k_f2pre, __DOM_CTX_HS__, LBL_IK_F2PRE, (ct_si, f2_inner)) in
  let h_fin = mix_h(__DOM_H__, LBL_IK_F2C, h0, (MODE_NOPSK, e_i_pub, ek_i_pub, ct_sr, ipk0, ipk1, pk_dh(e_r), ct_ei, ct_si)) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  out(c, (pk_dh(e_r), ct_ei));
  if peer_kind = PEER_HONEST then
    (event RespFinished(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
     out(c, f2_outer);
     (* First transport confirmation authenticates Initiator static key possession *)
     in(c, ct_i2r : bitstring);
     let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
     event RespConfirmed(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
     out(c, aead_enc(kr2i, TAG_TR_R2I, m_r2i)))
  else
    (out(c, f2_outer);
     in(c, ct_i2r : bitstring);
     let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
     out(c, aead_enc(kr2i, TAG_TR_R2I, pub_msg))).

(* Responder-side PQ KCI: classical DH + Responder static key rs1_k compromised in phase 0; is1_k honest *)
let InitiatorKCI(is0 : dh_sk, is1 : kem_sk, rpk0 : dh_pk, rpk1 : kem_pk) =
  new e_i : dh_sk;
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, rpk0, rpk1)) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, pk_dh(e_i))) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh_pub(pk_dh(e_i), rpk0)) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h0, (HDR_IK, pk_dh(e_i), kem_pk_of(ek_i), ct_sr)) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let inner_enc = aead_enc_hs(k_f1i, __DOM_CTX_HS__, LBL_IK_F1I, (pk_dh(is0), kem_pk_of(is1))) in
  let f1_outer = aead_enc_hs(k_f1o, __DOM_CTX_HS__, LBL_IK_F1O, (kem_pk_of(ek_i), ct_sr, inner_enc)) in
  out(c, (HDR_IK, pk_dh(e_i), f1_outer));

  in(c, (e_r : dh_pk, ct_ei : bitstring, f2_outer : bitstring));
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let h2b = mix_h(__DOM_H__, LBL_IK_F2A, h0, (MODE_NOPSK, pk_dh(e_i), kem_pk_of(ek_i), ct_sr, pk_dh(is0), kem_pk_of(is1), e_r, ct_ei)) in
  let ck2a = mix_k(mix_k(mix_k(ck1b, TAG_IK_EE, dh_pub(pk_dh(e_i), e_r)), TAG_IK_SE, dh_pub(pk_dh(is0), e_r)), TAG_IK_KE, ss_ei) in
  let k_f2pre = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a, h2b) in
  let (ct_si : bitstring, f2_inner : bitstring) = aead_dec_hs(f2_outer, k_f2pre, __DOM_CTX_HS__, LBL_IK_F2PRE) in
  let ss_si = kem_dec(ct_si, is1) in
  let ck_fin = mix_k(ck2a, TAG_IK_KSI, ss_si) in
  let h2c = mix_h(__DOM_H__, LBL_IK_F2S, h0, (MODE_NOPSK, pk_dh(e_i), kem_pk_of(ek_i), ct_sr, pk_dh(is0), kem_pk_of(is1), e_r, ct_ei, ct_si)) in
  let k_f2post = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin, h2c) in
  let cf_ok = aead_verify_cf(f2_inner, k_f2post, __DOM_CTX_HS__, LBL_IK_F2POST, hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin, h2c)) in
  let h_fin = mix_h(__DOM_H__, LBL_IK_F2C, h0, (MODE_NOPSK, pk_dh(e_i), kem_pk_of(ek_i), ct_sr, pk_dh(is0), kem_pk_of(is1), e_r, ct_ei, ct_si)) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  event InitKCISent(pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
  out(c, aead_enc(ki2r, TAG_TR_I2R, pub_msg)).

let ResponderKCI(rs0 : dh_sk, rs1 : kem_sk, exp_ipk0 : dh_pk, exp_ipk1 : kem_pk) =
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  in(c, (=HDR_IK, e_i_pub : dh_pk, f1_outer : bitstring));
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, pk_dh(rs0), kem_pk_of(rs1))) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, e_i_pub)) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh_pub(e_i_pub, pk_dh(rs0))) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let (ek_i_pub : kem_pk, ct_sr : bitstring, inner_enc : bitstring) = aead_dec_hs(f1_outer, k_f1o, __DOM_CTX_HS__, LBL_IK_F1O) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h0, (HDR_IK, e_i_pub, ek_i_pub, ct_sr)) in
  let ss_sr = kem_dec(ct_sr, rs1) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec_hs(inner_enc, k_f1i, __DOM_CTX_HS__, LBL_IK_F1I) in
  if ipk0 = exp_ipk0 && ipk1 = exp_ipk1 then

  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2b = mix_h(__DOM_H__, LBL_IK_F2A, h0, (MODE_NOPSK, e_i_pub, ek_i_pub, ct_sr, ipk0, ipk1, pk_dh(e_r), ct_ei)) in
  let ck2a = mix_k(mix_k(mix_k(ck1b, TAG_IK_EE, dh_pub(e_i_pub, pk_dh(e_r))), TAG_IK_SE, dh_pub(ipk0, pk_dh(e_r))), TAG_IK_KE, ss_ei) in
  let k_f2pre = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a, h2b) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  let ck_fin = mix_k(ck2a, TAG_IK_KSI, ss_si) in
  let h2c = mix_h(__DOM_H__, LBL_IK_F2S, h0, (MODE_NOPSK, e_i_pub, ek_i_pub, ct_sr, ipk0, ipk1, pk_dh(e_r), ct_ei, ct_si)) in
  let k_f2post = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin, h2c) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin, h2c) in
  let f2_inner = aead_enc_cf(k_f2post, __DOM_CTX_HS__, LBL_IK_F2POST, conf_r) in
  let f2_outer = aead_enc_hs(k_f2pre, __DOM_CTX_HS__, LBL_IK_F2PRE, (ct_si, f2_inner)) in
  let h_fin = mix_h(__DOM_H__, LBL_IK_F2C, h0, (MODE_NOPSK, e_i_pub, ek_i_pub, ct_sr, ipk0, ipk1, pk_dh(e_r), ct_ei, ct_si)) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  out(c, (pk_dh(e_r), ct_ei, f2_outer));

  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
  event RespKCIConfirmed(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, aead_enc(kr2i, TAG_TR_R2I, m_kci_r2i)).

(* Initiator-side PQ KCI: classical DH + Initiator static key is1_ik compromised in phase 0; rs1_ik honest *)
let InitiatorIKCI(is0 : dh_sk, is1 : kem_sk, rpk0 : dh_pk, rpk1 : kem_pk) =
  new e_i : dh_sk;
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, rpk0, rpk1)) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, pk_dh(e_i))) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh_pub(pk_dh(e_i), rpk0)) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h0, (HDR_IK, pk_dh(e_i), kem_pk_of(ek_i), ct_sr)) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let inner_enc = aead_enc_hs(k_f1i, __DOM_CTX_HS__, LBL_IK_F1I, (pk_dh(is0), kem_pk_of(is1))) in
  let f1_outer = aead_enc_hs(k_f1o, __DOM_CTX_HS__, LBL_IK_F1O, (kem_pk_of(ek_i), ct_sr, inner_enc)) in
  out(c, (HDR_IK, pk_dh(e_i), f1_outer));

  in(c, (e_r : dh_pk, ct_ei : bitstring, f2_outer : bitstring));
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let h2b = mix_h(__DOM_H__, LBL_IK_F2A, h0, (MODE_NOPSK, pk_dh(e_i), kem_pk_of(ek_i), ct_sr, pk_dh(is0), kem_pk_of(is1), e_r, ct_ei)) in
  let ck2a = mix_k(mix_k(mix_k(ck1b, TAG_IK_EE, dh_pub(pk_dh(e_i), e_r)), TAG_IK_SE, dh_pub(pk_dh(is0), e_r)), TAG_IK_KE, ss_ei) in
  let k_f2pre = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a, h2b) in
  let (ct_si : bitstring, f2_inner : bitstring) = aead_dec_hs(f2_outer, k_f2pre, __DOM_CTX_HS__, LBL_IK_F2PRE) in
  let ss_si = kem_dec(ct_si, is1) in
  let ck_fin = mix_k(ck2a, TAG_IK_KSI, ss_si) in
  let h2c = mix_h(__DOM_H__, LBL_IK_F2S, h0, (MODE_NOPSK, pk_dh(e_i), kem_pk_of(ek_i), ct_sr, pk_dh(is0), kem_pk_of(is1), e_r, ct_ei, ct_si)) in
  let k_f2post = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin, h2c) in
  let cf_ok = aead_verify_cf(f2_inner, k_f2post, __DOM_CTX_HS__, LBL_IK_F2POST, hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin, h2c)) in
  let h_fin = mix_h(__DOM_H__, LBL_IK_F2C, h0, (MODE_NOPSK, pk_dh(e_i), kem_pk_of(ek_i), ct_sr, pk_dh(is0), kem_pk_of(is1), e_r, ct_ei, ct_si)) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  event InitKCIAccepted(pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
  out(c, aead_enc(ki2r, TAG_TR_I2R, m_kci_i2r)).

let ResponderIKCI(rs0 : dh_sk, rs1 : kem_sk, exp_ipk0 : dh_pk, exp_ipk1 : kem_pk) =
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  in(c, (=HDR_IK, e_i_pub : dh_pk, f1_outer : bitstring));
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, pk_dh(rs0), kem_pk_of(rs1))) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, e_i_pub)) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh_pub(e_i_pub, pk_dh(rs0))) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let (ek_i_pub : kem_pk, ct_sr : bitstring, inner_enc : bitstring) = aead_dec_hs(f1_outer, k_f1o, __DOM_CTX_HS__, LBL_IK_F1O) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h0, (HDR_IK, e_i_pub, ek_i_pub, ct_sr)) in
  let ss_sr = kem_dec(ct_sr, rs1) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec_hs(inner_enc, k_f1i, __DOM_CTX_HS__, LBL_IK_F1I) in
  if ipk0 = exp_ipk0 && ipk1 = exp_ipk1 then

  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2b = mix_h(__DOM_H__, LBL_IK_F2A, h0, (MODE_NOPSK, e_i_pub, ek_i_pub, ct_sr, ipk0, ipk1, pk_dh(e_r), ct_ei)) in
  let ck2a = mix_k(mix_k(mix_k(ck1b, TAG_IK_EE, dh_pub(e_i_pub, pk_dh(e_r))), TAG_IK_SE, dh_pub(ipk0, pk_dh(e_r))), TAG_IK_KE, ss_ei) in
  let k_f2pre = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a, h2b) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  let ck_fin = mix_k(ck2a, TAG_IK_KSI, ss_si) in
  let h2c = mix_h(__DOM_H__, LBL_IK_F2S, h0, (MODE_NOPSK, e_i_pub, ek_i_pub, ct_sr, ipk0, ipk1, pk_dh(e_r), ct_ei, ct_si)) in
  let k_f2post = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin, h2c) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin, h2c) in
  let f2_inner = aead_enc_cf(k_f2post, __DOM_CTX_HS__, LBL_IK_F2POST, conf_r) in
  let f2_outer = aead_enc_hs(k_f2pre, __DOM_CTX_HS__, LBL_IK_F2PRE, (ct_si, f2_inner)) in
  let h_fin = mix_h(__DOM_H__, LBL_IK_F2C, h0, (MODE_NOPSK, e_i_pub, ek_i_pub, ct_sr, ipk0, ipk1, pk_dh(e_r), ct_ei, ct_si)) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  out(c, (pk_dh(e_r), ct_ei));
  event RespKCIFinished(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, f2_outer).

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
  (* Responder-side KCI compromise: leak Responder PQ static key rs1_k in phase 0 (DH already broken by CRQC) *)
  out(c, (pk_dh(is0_k), kem_pk_of(is1_k), pk_dh(rs0_k), kem_pk_of(rs1_k), rs1_k));
  (* Initiator-side KCI compromise: leak Initiator PQ static key is1_ik in phase 0 (DH already broken by CRQC) *)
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

const pvV2IKWeakPSKTemplate = `%s
(* Threat-model scope: Passive HNDL CRQC offline-dictionary resistance for Pattern IK.
   All classical static and ephemeral discrete logs (is0, rs0, x_i, e_i, x_r, e_r) are
   leaked and CPace is broken by the CRQC (cpace_dh_crqc). Passive HNDL offline dictionary
   attacks on a low-entropy psk ARE resisted because neither k_sym nor k_cpace is mixed
   before PQ KEM encapsulation (ss_sr in Flight 1 and ss_ei in Flight 2). Active
   classical-CPace offline-dictionary resistance is proved in cascade_v2_xx_weakpsk_active.pv. *)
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
  new r_sr : kem_rand;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  (* Passive HNDL CRQC adversary knows all classical static + ephemeral discrete logs *)
  out(c, (is0, rs0, x_i, e_i, x_r, e_r, pk_dh(is0), kem_pk_of(is1), pk_dh(rs0), kem_pk_of(rs1)));

  let prk_psk = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, psk) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, pk_dh(rs0), kem_pk_of(rs1))) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  (* sid excludes S_R, matching cascade/crypto.go makeCPaceSID *)
  let sid = (HDR_IK, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let y_i = cpace_pt_of(x_i) in

  (* Flight 1: NO k_sym or k_cpace mixed before PQ KEM ss_sr *)
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, y_i, pk_dh(e_i))) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh_pub(pk_dh(e_i), pk_dh(rs0))) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let ct_sr = kem_ct(kem_pk_of(rs1), r_sr) in
  let ss_sr = kem_ss(kem_pk_of(rs1), r_sr) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h0, (HDR_IK, y_i, pk_dh(e_i), kem_pk_of(ek_i), ct_sr)) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let inner_enc = aead_enc_hs(k_f1i, __DOM_CTX_HS__, LBL_IK_F1I, (pk_dh(is0), kem_pk_of(is1))) in
  let f1_outer = aead_enc_hs(k_f1o, __DOM_CTX_HS__, LBL_IK_F1O, (kem_pk_of(ek_i), ct_sr, inner_enc)) in
  out(c, (HDR_IK, y_i, pk_dh(e_i), f1_outer));

  (* Flight 2: Responder decrypts Flight 1 and mixes CRQC-broken CPace + PQ KEM + deferred k_sym *)
  let (ek_i_pub : kem_pk, ct_sr_r : bitstring, inner_enc_r : bitstring) = aead_dec_hs(f1_outer, k_f1o, __DOM_CTX_HS__, LBL_IK_F1O) in
  let ss_sr_r = kem_dec(ct_sr_r, rs1) in
  let h1b_r = mix_h(__DOM_H__, LBL_IK_F1B, h0, (HDR_IK, y_i, pk_dh(e_i), ek_i_pub, ct_sr_r)) in
  let ck1b_r = mix_k(ck1a, TAG_IK_KSR, ss_sr_r) in
  let k_f1i_r = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b_r, h1b_r) in
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec_hs(inner_enc_r, k_f1i_r, __DOM_CTX_HS__, LBL_IK_F1I) in

  let y_r = cpace_pt_of(x_r) in
  let z_cp = cpace_dh_crqc(gen, y_i, y_r) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2b_r = mix_h(__DOM_H__, LBL_IK_F2A, h0, (MODE_PSK, y_i, pk_dh(e_i), ek_i_pub, ct_sr_r, ipk0, ipk1, y_r, pk_dh(e_r), ct_ei)) in
  let ck2a_r = mix_k(mix_k(mix_k(mix_k(mix_k(ck1b_r, TAG_CPACE, k_cpace), TAG_IK_EE, dh_pub(pk_dh(e_i), pk_dh(e_r))), TAG_IK_SE, dh_pub(ipk0, pk_dh(e_r))), TAG_IK_KE, ss_ei), TAG_SYM, k_sym) in
  let k_f2pre_r = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a_r, h2b_r) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  let ck_fin_r = mix_k(ck2a_r, TAG_IK_KSI, ss_si) in
  let h2c_r = mix_h(__DOM_H__, LBL_IK_F2S, h0, (MODE_PSK, y_i, pk_dh(e_i), ek_i_pub, ct_sr_r, ipk0, ipk1, y_r, pk_dh(e_r), ct_ei, ct_si)) in
  let k_f2post_r = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin_r, h2c_r) in
  let conf_r = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin_r, h2c_r) in
  let f2_inner = aead_enc_cf(k_f2post_r, __DOM_CTX_HS__, LBL_IK_F2POST, conf_r) in
  let f2_outer = aead_enc_hs(k_f2pre_r, __DOM_CTX_HS__, LBL_IK_F2PRE, (ct_si, f2_inner)) in
  out(c, (y_r, pk_dh(e_r), ct_ei, f2_outer));

  (* Initiator verifies Flight 2 and sends transport confirmation; Responder confirms *)
  let h2b_i = mix_h(__DOM_H__, LBL_IK_F2A, h0, (MODE_PSK, y_i, pk_dh(e_i), kem_pk_of(ek_i), ct_sr, pk_dh(is0), kem_pk_of(is1), y_r, pk_dh(e_r), ct_ei)) in
  let ss_ei_i = kem_dec(ct_ei, ek_i) in
  let ck2a_i = mix_k(mix_k(mix_k(mix_k(mix_k(ck1b, TAG_CPACE, k_cpace), TAG_IK_EE, dh_pub(pk_dh(e_i), pk_dh(e_r))), TAG_IK_SE, dh_pub(pk_dh(is0), pk_dh(e_r))), TAG_IK_KE, ss_ei_i), TAG_SYM, k_sym) in
  let k_f2pre_i = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a_i, h2b_i) in
  let (ct_si_i : bitstring, f2_inner_i : bitstring) = aead_dec_hs(f2_outer, k_f2pre_i, __DOM_CTX_HS__, LBL_IK_F2PRE) in
  let ss_si_i = kem_dec(ct_si_i, is1) in
  let ck_fin_i = mix_k(ck2a_i, TAG_IK_KSI, ss_si_i) in
  let h2c_i = mix_h(__DOM_H__, LBL_IK_F2S, h0, (MODE_PSK, y_i, pk_dh(e_i), kem_pk_of(ek_i), ct_sr, pk_dh(is0), kem_pk_of(is1), y_r, pk_dh(e_r), ct_ei, ct_si_i)) in
  let k_f2post_i = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin_i, h2c_i) in
  let cf_ok = aead_verify_cf(f2_inner_i, k_f2post_i, __DOM_CTX_HS__, LBL_IK_F2POST, hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin_i, h2c_i)) in
  let h_fin_i = mix_h(__DOM_H__, LBL_IK_F2C, h0, (MODE_PSK, y_i, pk_dh(e_i), kem_pk_of(ek_i), ct_sr, pk_dh(is0), kem_pk_of(is1), y_r, pk_dh(e_r), ct_ei, ct_si_i)) in
  let ki2r_i = hkdf_tr(__DOM_TR_I2R__, ck_fin_i, h_fin_i) in
  let ct_tr = aead_enc(ki2r_i, TAG_TR_I2R, m_i2r) in
  out(c, ct_tr);

  let h_fin_r = mix_h(__DOM_H__, LBL_IK_F2C, h0, (MODE_PSK, y_i, pk_dh(e_i), ek_i_pub, ct_sr_r, ipk0, ipk1, y_r, pk_dh(e_r), ct_ei, ct_si)) in
  let ki2r_r = hkdf_tr(__DOM_TR_I2R__, ck_fin_r, h_fin_r) in
  let kr2i_r = hkdf_tr(__DOM_TR_R2I__, ck_fin_r, h_fin_r) in
  let pt_tr = aead_dec(ct_tr, ki2r_r, TAG_TR_I2R) in
  event RespConfirmed(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r_r, kr2i_r);
  out(c, aead_enc(kr2i_r, TAG_TR_R2I, m_r2i))
`

func emitCascadeV2IK(doms ProtocolDomainSet, crqc bool) func(string) (ProVerifArtifact, error) {
	return func(name string) (ProVerifArtifact, error) {
		dc, err := pqsConsts(doms.PQS, "id", "h0", "ck0", "h", "k", "confirm", "ctx_handshake", "tr_i2r", "tr_r2i")
		if err != nil {
			return ProVerifArtifact{}, err
		}
		consts := []string{
			dc["id"], dc["h0"], dc["ck0"], dc["h"], dc["k"], dc["confirm"], dc["ctx_handshake"], dc["tr_i2r"], dc["tr_r2i"],
			"HDR_IK", "MODE_NOPSK",
			"TAG_CK0", "TAG_IK_ES", "TAG_IK_KSR", "TAG_IK_EE", "TAG_IK_SE", "TAG_IK_KE", "TAG_IK_KSI", "TAG_TR_I2R", "TAG_TR_R2I",
			"LBL_IK_F1A", "LBL_IK_F1O", "LBL_IK_F1B", "LBL_IK_F1I",
			"LBL_IK_F2A", "LBL_IK_F2PRE", "LBL_IK_F2S", "LBL_IK_F2POST", "LBL_IK_F2C", "ROLE_R1",
		}
		dhDecl := pvDHStandardDecl
		tmpl := pvV2IKNormalFSTemplate
		expectedTrues := 4
		if crqc {
			consts = append(consts, "PEER_HONEST", "PEER_DISHONEST")
			dhDecl = pvDHCRQCDecl
			tmpl = pvV2IKCRQCTemplate
			expectedTrues = 8
		}
		hdr := pvV2Header(dhDecl, "", pvV2AEADHSDecl+pvV2AEADCFDecl, "")
		body := strings.NewReplacer(
			"__CONST_DECL__", pvConstDecl(consts...),
			"__DOM_ID__", dc["id"],
			"__DOM_H0__", dc["h0"],
			"__DOM_CK0__", dc["ck0"],
			"__DOM_H__", dc["h"],
			"__DOM_K__", dc["k"],
			"__DOM_CONFIRM__", dc["confirm"],
			"__DOM_CTX_HS__", dc["ctx_handshake"],
			"__DOM_TR_I2R__", dc["tr_i2r"],
			"__DOM_TR_R2I__", dc["tr_r2i"],
		).Replace(fmt.Sprintf(tmpl, hdr))
		return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: expectedTrues}, nil
	}
}

func emitCascadeV2IKWeakPSK(doms ProtocolDomainSet) func(string) (ProVerifArtifact, error) {
	return func(name string) (ProVerifArtifact, error) {
		dc, err := pqsConsts(doms.PQS, "h0", "ck0", "h", "k", "confirm", "ctx_handshake", "psk_salt", "cpace", "sym", "cpace_ci", "cpace_ad", "tr_i2r", "tr_r2i")
		if err != nil {
			return ProVerifArtifact{}, err
		}
		constDecl := pvConstDecl(
			dc["h0"], dc["ck0"], dc["h"], dc["k"], dc["confirm"], dc["ctx_handshake"],
			dc["psk_salt"], dc["cpace"], dc["sym"], dc["cpace_ci"], dc["cpace_ad"], dc["tr_i2r"], dc["tr_r2i"],
			"HDR_IK", "CTX_APP", "MODE_PSK",
			"TAG_CK0", "TAG_PSK_EX", "TAG_CPACE", "TAG_SYM", "TAG_IK_ES", "TAG_IK_KSR", "TAG_IK_EE", "TAG_IK_SE", "TAG_IK_KE", "TAG_IK_KSI", "TAG_TR_I2R", "TAG_TR_R2I",
			"LBL_IK_F1A", "LBL_IK_F1O", "LBL_IK_F1B", "LBL_IK_F1I",
			"LBL_IK_F2A", "LBL_IK_F2PRE", "LBL_IK_F2S", "LBL_IK_F2POST", "LBL_IK_F2C", "ROLE_R1",
		)
		hdr := pvV2Header(pvDHCRQCDecl, "", pvV2AEADHSDecl+pvV2AEADCFDecl, pvV2CPaceCRQCDecl)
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
		).Replace(fmt.Sprintf(pvV2IKWeakPSKTemplate, hdr))
		return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 1}, nil
	}
}
