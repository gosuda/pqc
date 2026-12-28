package emit

import (
	"fmt"
	"strings"
)

const pvV2IKTemplate = `%s
(* Domain constants encoded from spec/protocol/cascade_pqs.yml *)
__CONST_DECL__

free m_i2r : bitstring [private].
free m_r2i : bitstring [private].
free m_kci_r2i : bitstring [private].
free pub_msg : bitstring.

event RespFinished(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event InitAccepted(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event RespConfirmed(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event InitKCISent(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event RespKCIConfirmed(dh_pk, kem_pk, dh_pk, kem_pk, key, key).

query attacker(m_i2r).
query attacker(m_r2i).
query attacker(m_kci_r2i).
query ipk0 : dh_pk, ipk1 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, k1 : key, k2 : key;
  event(InitAccepted(ipk0, ipk1, rpk0, rpk1, k1, k2)) ==> event(RespFinished(ipk0, ipk1, rpk0, rpk1, k1, k2)).
query ipk0 : dh_pk, ipk1 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, k1 : key, k2 : key;
  event(RespConfirmed(ipk0, ipk1, rpk0, rpk1, k1, k2)) ==> event(InitAccepted(ipk0, ipk1, rpk0, rpk1, k1, k2)).
query ipk0 : dh_pk, ipk1 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, k1 : key, k2 : key;
  event(RespKCIConfirmed(ipk0, ipk1, rpk0, rpk1, k1, k2)) ==> event(InitKCISent(ipk0, ipk1, rpk0, rpk1, k1, k2)).

let Initiator(is0 : dh_sk, is1 : kem_sk, rpk0 : dh_pk, rpk1 : kem_pk, peer_kind : bitstring) =
  new e_i : dh_sk;
%s  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, rpk0, rpk1)) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, pk_dh(e_i))) in
  let ck1a = mix_k(ck0, TAG_IK_ES, __INIT_ES__) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h1a, (kem_pk_of(ek_i), ct_sr)) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let inner_enc = aead_enc(k_f1i, (__DOM_CTX_HS__, h1b), (pk_dh(is0), kem_pk_of(is1))) in
  let f1_outer = aead_enc(k_f1o, (__DOM_CTX_HS__, h1a), (kem_pk_of(ek_i), ct_sr, inner_enc)) in
  let h1 = mix_h(__DOM_H__, LBL_IK_F1C, h1b, f1_outer) in
  out(c, (HDR_IK, pk_dh(e_i), f1_outer));

  (* Flight 2 *)
  in(c, (e_r : dh_pk, ct_ei : bitstring, f2_outer : bitstring));
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1, (e_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let ck2a = mix_k(mix_k(mix_k(ck1b, TAG_IK_EE, __INIT_EE__), TAG_IK_SE, __INIT_SE__), TAG_IK_KE, ss_ei) in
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
  if peer_kind = PEER_HONEST then
    (event InitAccepted(pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
     out(c, aead_enc(ki2r, TAG_TR_I2R, m_i2r)))
  else if peer_kind = PEER_KCI then
    (event InitKCISent(pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
     out(c, aead_enc(ki2r, TAG_TR_I2R, pub_msg)))
  else
    out(c, aead_enc(ki2r, TAG_TR_I2R, pub_msg)).

let Responder(rs0 : dh_sk, rs1 : kem_sk, exp_ipk0 : dh_pk, exp_ipk1 : kem_pk, peer_kind : bitstring) =
  new e_r : dh_sk;
%s  new r_ei : kem_rand;
  new r_si : kem_rand;
  in(c, (=HDR_IK, e_i_pub : dh_pk, f1_outer : bitstring));
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, pk_dh(rs0), kem_pk_of(rs1))) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, e_i_pub)) in
  let ck1a = mix_k(ck0, TAG_IK_ES, __RESP_ES__) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let (ek_i_pub : kem_pk, ct_sr : bitstring, inner_enc : bitstring) = aead_dec(f1_outer, k_f1o, (__DOM_CTX_HS__, h1a)) in
  let ss_sr = kem_dec(ct_sr, rs1) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h1a, (ek_i_pub, ct_sr)) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec(inner_enc, k_f1i, (__DOM_CTX_HS__, h1b)) in
  if ipk0 = exp_ipk0 && ipk1 = exp_ipk1 then
  let h1 = mix_h(__DOM_H__, LBL_IK_F1C, h1b, f1_outer) in

  (* Flight 2 *)
  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1, (pk_dh(e_r), ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_NOPSK) in
  let ck2a = mix_k(mix_k(mix_k(ck1b, TAG_IK_EE, __RESP_EE__), TAG_IK_SE, __RESP_SE__), TAG_IK_KE, ss_ei) in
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
  event RespFinished(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, (pk_dh(e_r), ct_ei, f2_outer));

  (* First transport confirmation authenticates Initiator static key possession *)
  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
  if peer_kind = PEER_HONEST then
    (event RespConfirmed(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
     out(c, aead_enc(kr2i, TAG_TR_R2I, m_r2i)))
  else if peer_kind = PEER_KCI then
    (event RespKCIConfirmed(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
     out(c, aead_enc(kr2i, TAG_TR_R2I, m_kci_r2i)))
  else
    out(c, aead_enc(kr2i, TAG_TR_R2I, pub_msg)).

process
  new seed_i : bitstring;
  new seed_r : bitstring;
  new seed_d : bitstring;
  new seed_ik : bitstring;
  new seed_rk : bitstring;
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
  out(c, (pk_dh(is0), kem_pk_of(is1), pk_dh(rs0), kem_pk_of(rs1)));
  out(c, (ds0, ds1, pk_dh(ds0), kem_pk_of(ds1)));
  (* KCI compromise: leak Responder static keys (rs0_k, rs1_k) in phase 0 *)
  out(c, (pk_dh(is0_k), kem_pk_of(is1_k), pk_dh(rs0_k), kem_pk_of(rs1_k), rs0_k, rs1_k));
%s  (
    (!Initiator(is0, is1, pk_dh(rs0), kem_pk_of(rs1), PEER_HONEST)) |
    (!Initiator(is0, is1, pk_dh(ds0), kem_pk_of(ds1), PEER_DISHONEST)) |
    (!Responder(rs0, rs1, pk_dh(is0), kem_pk_of(is1), PEER_HONEST)) |
    (!Responder(rs0, rs1, pk_dh(ds0), kem_pk_of(ds1), PEER_DISHONEST)) |
    (!Initiator(is0_k, is1_k, pk_dh(rs0_k), kem_pk_of(rs1_k), PEER_KCI)) |
    (!Responder(rs0_k, rs1_k, pk_dh(is0_k), kem_pk_of(is1_k), PEER_KCI)) |
    (phase 1; out(c, (is0, is1, rs0, rs1)))
  )
`

const pvV2IKWeakPSKTemplate = `%s
(* Domain constants encoded from spec/protocol/cascade_pqs.yml *)
__CONST_DECL__

(* Observed wire transcript channels for offline dictionary resistance *)
free obs_i2r : channel [private].
free obs_r2i : channel [private].

free psk : bitstring [private].
free m_i2r : bitstring [private].
free m_r2i : bitstring [private].

event RespConfirmed(dh_pk, kem_pk, dh_pk, kem_pk, key, key).

weaksecret psk.

let Initiator(is0 : dh_sk, is1 : kem_sk, rpk0 : dh_pk, rpk1 : kem_pk) =
  new x_i : dh_sk;
  new e_i : dh_sk;
  (* Passive HNDL CRQC adversary computes all classical discrete logs *)
  out(c, (x_i, e_i));
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let prk_psk = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, psk) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, rpk0, rpk1)) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  (* sid excludes S_R, matching cascade/crypto.go makeCPaceSID *)
  let sid = (HDR_IK, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let y_i = cpace_pt_of(x_i) in
  (* Flight 1: NO k_sym or k_cpace mixed before PQ KEM ss_sr *)
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, y_i, pk_dh(e_i))) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh_pub(pk_dh(e_i), rpk0)) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h1a, (kem_pk_of(ek_i), ct_sr)) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let inner_enc = aead_enc(k_f1i, (__DOM_CTX_HS__, h1b), (pk_dh(is0), kem_pk_of(is1))) in
  let f1_outer = aead_enc(k_f1o, (__DOM_CTX_HS__, h1a), (kem_pk_of(ek_i), ct_sr, inner_enc)) in
  let h1 = mix_h(__DOM_H__, LBL_IK_F1C, h1b, f1_outer) in
  out(c, (HDR_IK, y_i, pk_dh(e_i), f1_outer));
  out(obs_i2r, (HDR_IK, y_i, pk_dh(e_i), f1_outer));

  (* Flight 2: CRQC-broken CPace + DH + PQ KEM + deferred k_sym *)
  in(obs_r2i, (y_r : cpace_pt, e_r : dh_pk, ct_ei : bitstring, f2_outer : bitstring));
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1, (y_r, e_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_PSK) in
  let z_cp = cpace_dh_crqc(gen, y_i, y_r) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let ck2a = mix_k(mix_k(mix_k(mix_k(mix_k(ck1b, TAG_CPACE, k_cpace), TAG_IK_EE, dh_pub(pk_dh(e_i), e_r)), TAG_IK_SE, dh_pub(pk_dh(is0), e_r)), TAG_IK_KE, ss_ei), TAG_SYM, k_sym) in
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
  let ct_tr = aead_enc(ki2r, TAG_TR_I2R, m_i2r) in
  out(c, ct_tr);
  out(obs_i2r, ct_tr).

let Responder(rs0 : dh_sk, rs1 : kem_sk) =
  new x_r : dh_sk;
  new e_r : dh_sk;
  out(c, (x_r, e_r));
  new r_ei : kem_rand;
  new r_si : kem_rand;
  let prk_psk = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, psk) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  in(obs_i2r, (=HDR_IK, y_i : cpace_pt, e_i_pub : dh_pk, f1_outer : bitstring));
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, pk_dh(rs0), kem_pk_of(rs1))) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let sid = (HDR_IK, CTX_APP) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, y_i, e_i_pub)) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh_pub(e_i_pub, pk_dh(rs0))) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let (ek_i_pub : kem_pk, ct_sr : bitstring, inner_enc : bitstring) = aead_dec(f1_outer, k_f1o, (__DOM_CTX_HS__, h1a)) in
  let ss_sr = kem_dec(ct_sr, rs1) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h1a, (ek_i_pub, ct_sr)) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec(inner_enc, k_f1i, (__DOM_CTX_HS__, h1b)) in
  let h1 = mix_h(__DOM_H__, LBL_IK_F1C, h1b, f1_outer) in

  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let y_r = cpace_pt_of(x_r) in
  let z_cp = cpace_dh_crqc(gen, y_i, y_r) in
  let k_cpace = cpace_isk(sid, z_cp, y_i, __DOM_CPACE_AD__, y_r) in
  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1, (y_r, pk_dh(e_r), ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_PSK) in
  let ck2a = mix_k(mix_k(mix_k(mix_k(mix_k(ck1b, TAG_CPACE, k_cpace), TAG_IK_EE, dh_pub(e_i_pub, pk_dh(e_r))), TAG_IK_SE, dh_pub(ipk0, pk_dh(e_r))), TAG_IK_KE, ss_ei), TAG_SYM, k_sym) in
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
  out(c, (y_r, pk_dh(e_r), ct_ei, f2_outer));
  out(obs_r2i, (y_r, pk_dh(e_r), ct_ei, f2_outer));

  in(obs_i2r, ct_tr : bitstring);
  let pt_tr = aead_dec(ct_tr, ki2r, TAG_TR_I2R) in
  event RespConfirmed(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, aead_enc(kr2i, TAG_TR_R2I, m_r2i)).

process
  new is0 : dh_sk;
  new is1 : kem_sk;
  new rs0 : dh_sk;
  new rs1 : kem_sk;
  (* Passive HNDL CRQC adversary knows classical static keys is0, rs0 *)
  out(c, (is0, rs0, pk_dh(is0), kem_pk_of(is1), pk_dh(rs0), kem_pk_of(rs1)));
  (Initiator(is0, is1, pk_dh(rs0), kem_pk_of(rs1)) | Responder(rs0, rs1))
`

const pvV2DowngradeTemplate = `%s
(* Domain constants encoded from spec/protocol/cascade_pqs.yml *)
__CONST_DECL__

free m_xx_psk : bitstring [private].
free m_xx_nopsk : bitstring [private].
free m_ik_psk : bitstring [private].
free m_ik_nopsk : bitstring [private].

event SentMode(bitstring, bitstring, bitstring, dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event AcceptedMode(bitstring, bitstring, bitstring, dh_pk, kem_pk, dh_pk, kem_pk, key, key).

query attacker(m_xx_psk).
query attacker(m_xx_nopsk).
query attacker(m_ik_psk).
query attacker(m_ik_nopsk).
query pat : bitstring, mode : bitstring, ipk0 : dh_pk, ipk1 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, k1 : key, k2 : key;
  event(AcceptedMode(ROLE_INIT, pat, mode, ipk0, ipk1, rpk0, rpk1, k1, k2)) ==>
  event(SentMode(ROLE_RESP, pat, mode, ipk0, ipk1, rpk0, rpk1, k1, k2)).
query pat : bitstring, mode : bitstring, ipk0 : dh_pk, ipk1 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, k1 : key, k2 : key;
  event(AcceptedMode(ROLE_RESP, pat, mode, ipk0, ipk1, rpk0, rpk1, k1, k2)) ==>
  event(SentMode(ROLE_INIT, pat, mode, ipk0, ipk1, rpk0, rpk1, k1, k2)).

let InitiatorXXMode(is0 : dh_sk, is1 : kem_sk, rpk0_exp : dh_pk, rpk1_exp : kem_pk, mode_str : bitstring, psk_val : bitstring, payload : bitstring) =
  new e_i : dh_sk;
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let prk_psk = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, psk_val) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let f1 = (HDR_XX, pk_dh(e_i), kem_pk_of(ek_i)) in
  let h1 = mix_h(__DOM_H__, LBL_XX_F1, h0, f1) in
  out(c, f1);

  in(c, (e_r : dh_pk, ct_ei : bitstring, f2_ct : bitstring));
  let h2a = mix_h(__DOM_H__, LBL_XX_F2A, h1, (e_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, mode_str) in
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let ck1 = mix_k(mix_k(mix_k(ck0, TAG_XX_EE, dh(e_i, e_r)), TAG_XX_KE, ss_ei), TAG_SYM, k_sym) in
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
  let block3b = aead_enc(k_hyb2a, (__DOM_CTX_HS__, h3a), (pk_dh(is0), kem_pk_of(is1), conf_i)) in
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
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  event AcceptedMode(ROLE_INIT, HDR_XX, mode_str, pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
  event SentMode(ROLE_INIT, HDR_XX, mode_str, pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
  out(c, aead_enc(ki2r, TAG_TR_I2R, payload)).

let ResponderXXMode(rs0 : dh_sk, rs1 : kem_sk, ipk0_exp : dh_pk, ipk1_exp : kem_pk, mode_str : bitstring, psk_val : bitstring) =
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  let prk_psk = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, psk_val) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  in(c, (=HDR_XX, e_i_pub : dh_pk, ek_i_pub : kem_pk));
  let h0 = sha512_h0(__DOM_H0__, HDR_XX) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let h1 = mix_h(__DOM_H__, LBL_XX_F1, h0, (HDR_XX, e_i_pub, ek_i_pub)) in

  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2a = mix_h(__DOM_H__, LBL_XX_F2A, h1, (pk_dh(e_r), ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, mode_str) in
  let ck1 = mix_k(mix_k(mix_k(ck0, TAG_XX_EE, dh(e_r, e_i_pub)), TAG_XX_KE, ss_ei), TAG_SYM, k_sym) in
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
  let (ipk0 : dh_pk, ipk1 : kem_pk, conf_i : bitstring) = aead_dec(block3b, k_hyb2a, (__DOM_CTX_HS__, h3a)) in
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
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  event SentMode(ROLE_RESP, HDR_XX, mode_str, ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, f4_ct);

  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
  event AcceptedMode(ROLE_RESP, HDR_XX, mode_str, ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i).

let InitiatorIKMode(is0 : dh_sk, is1 : kem_sk, rpk0 : dh_pk, rpk1 : kem_pk, mode_str : bitstring, psk_val : bitstring, payload : bitstring) =
  new e_i : dh_sk;
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let prk_psk = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, psk_val) in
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
  let inner_enc = aead_enc(k_f1i, (__DOM_CTX_HS__, h1b), (pk_dh(is0), kem_pk_of(is1))) in
  let f1_outer = aead_enc(k_f1o, (__DOM_CTX_HS__, h1a), (kem_pk_of(ek_i), ct_sr, inner_enc)) in
  let h1 = mix_h(__DOM_H__, LBL_IK_F1C, h1b, f1_outer) in
  out(c, (HDR_IK, pk_dh(e_i), f1_outer));

  in(c, (e_r : dh_pk, ct_ei : bitstring, f2_outer : bitstring));
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1, (e_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, mode_str) in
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
  event AcceptedMode(ROLE_INIT, HDR_IK, mode_str, pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
  event SentMode(ROLE_INIT, HDR_IK, mode_str, pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
  out(c, aead_enc(ki2r, TAG_TR_I2R, payload)).

let ResponderIKMode(rs0 : dh_sk, rs1 : kem_sk, ipk0_exp : dh_pk, ipk1_exp : kem_pk, mode_str : bitstring, psk_val : bitstring) =
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  let prk_psk = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, psk_val) in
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
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec(inner_enc, k_f1i, (__DOM_CTX_HS__, h1b)) in
  if ipk0 = ipk0_exp && ipk1 = ipk1_exp then
  let h1 = mix_h(__DOM_H__, LBL_IK_F1C, h1b, f1_outer) in

  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1, (pk_dh(e_r), ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, mode_str) in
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
  event SentMode(ROLE_RESP, HDR_IK, mode_str, ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, (pk_dh(e_r), ct_ei, f2_outer));

  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
  event AcceptedMode(ROLE_RESP, HDR_IK, mode_str, ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i).

process
  new seed_i : bitstring;
  new seed_r : bitstring;
  let is0 = id_dh(__DOM_ID__, seed_i) in
  let is1 = id_kem(__DOM_ID__, seed_i) in
  let rs0 = id_dh(__DOM_ID__, seed_r) in
  let rs1 = id_kem(__DOM_ID__, seed_r) in
  out(c, (pk_dh(is0), kem_pk_of(is1), pk_dh(rs0), kem_pk_of(rs1)));
  (* Pass identical public ZERO_PSK into BOTH MODE_PSK and MODE_NOPSK for XX and IK
     so mode separation relies critically on LBL_MODE transcript binding. *)
  (
    (!InitiatorXXMode(is0, is1, pk_dh(rs0), kem_pk_of(rs1), MODE_PSK, ZERO_PSK, m_xx_psk)) |
    (!InitiatorXXMode(is0, is1, pk_dh(rs0), kem_pk_of(rs1), MODE_NOPSK, ZERO_PSK, m_xx_nopsk)) |
    (!ResponderXXMode(rs0, rs1, pk_dh(is0), kem_pk_of(is1), MODE_PSK, ZERO_PSK)) |
    (!ResponderXXMode(rs0, rs1, pk_dh(is0), kem_pk_of(is1), MODE_NOPSK, ZERO_PSK)) |
    (!InitiatorIKMode(is0, is1, pk_dh(rs0), kem_pk_of(rs1), MODE_PSK, ZERO_PSK, m_ik_psk)) |
    (!InitiatorIKMode(is0, is1, pk_dh(rs0), kem_pk_of(rs1), MODE_NOPSK, ZERO_PSK, m_ik_nopsk)) |
    (!ResponderIKMode(rs0, rs1, pk_dh(is0), kem_pk_of(is1), MODE_PSK, ZERO_PSK)) |
    (!ResponderIKMode(rs0, rs1, pk_dh(is0), kem_pk_of(is1), MODE_NOPSK, ZERO_PSK))
  )
`

func emitCascadeV2IK(doms ProtocolDomainSet, crqc bool) func(string) (ProVerifArtifact, error) {
	return func(name string) (ProVerifArtifact, error) {
		dc, err := pqsConsts(doms.PQS, "id", "h0", "ck0", "h", "k", "confirm", "ctx_handshake", "tr_i2r", "tr_r2i")
		if err != nil {
			return ProVerifArtifact{}, err
		}
		dhDecl := pvDHStandardDecl
		var lEI, lER, lStatic string
		if crqc {
			dhDecl = pvDHCRQCDecl
			lEI = "  out(c, e_i);\n"
			lER = "  out(c, e_r);\n"
			lStatic = "  out(c, (is0, rs0, is0_k));\n"
		}
		constDecl := pvConstDecl(
			dc["id"], dc["h0"], dc["ck0"], dc["h"], dc["k"], dc["confirm"], dc["ctx_handshake"], dc["tr_i2r"], dc["tr_r2i"],
			"HDR_IK", "MODE_NOPSK", "PEER_HONEST", "PEER_DISHONEST", "PEER_KCI",
			"TAG_CK0", "TAG_IK_ES", "TAG_IK_KSR", "TAG_IK_EE", "TAG_IK_SE", "TAG_IK_KE", "TAG_IK_KSI", "TAG_TR_I2R", "TAG_TR_R2I",
			"LBL_IK_F1A", "LBL_IK_F1O", "LBL_IK_F1B", "LBL_IK_F1I", "LBL_IK_F1C",
			"LBL_IK_F2A", "LBL_MODE", "LBL_IK_F2PRE", "LBL_IK_F2S", "LBL_IK_F2POST", "LBL_IK_F2C", "ROLE_R1",
		)
		hdr := pvV2Header(dhDecl, "", "", true)
		body := fmt.Sprintf(pvV2IKTemplate, hdr, lEI, lER, lStatic)
		if crqc {
			body = strings.NewReplacer(
				"__INIT_ES__", "dh_pub(pk_dh(e_i), rpk0)",
				"__INIT_EE__", "dh_pub(pk_dh(e_i), e_r)",
				"__INIT_SE__", "dh_pub(pk_dh(is0), e_r)",
				"__RESP_ES__", "dh_pub(e_i_pub, pk_dh(rs0))",
				"__RESP_EE__", "dh_pub(e_i_pub, pk_dh(e_r))",
				"__RESP_SE__", "dh_pub(ipk0, pk_dh(e_r))",
			).Replace(body)
		} else {
			body = strings.NewReplacer(
				"__INIT_ES__", "dh(e_i, rpk0)",
				"__INIT_EE__", "dh(e_i, e_r)",
				"__INIT_SE__", "dh(is0, e_r)",
				"__RESP_ES__", "dh(rs0, e_i_pub)",
				"__RESP_EE__", "dh(e_r, e_i_pub)",
				"__RESP_SE__", "dh(e_r, ipk0)",
			).Replace(body)
		}
		body = strings.NewReplacer(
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
		).Replace(body)
		return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 6}, nil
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
			"LBL_IK_F1A", "LBL_IK_F1O", "LBL_IK_F1B", "LBL_IK_F1I", "LBL_IK_F1C",
			"LBL_IK_F2A", "LBL_MODE", "LBL_IK_F2PRE", "LBL_IK_F2S", "LBL_IK_F2POST", "LBL_IK_F2C", "ROLE_R1",
		)
		hdr := pvV2Header(pvDHCRQCDecl, "", pvV2CPaceCRQCDecl, false)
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

func emitCascadeV2Downgrade(doms ProtocolDomainSet) func(string) (ProVerifArtifact, error) {
	return func(name string) (ProVerifArtifact, error) {
		dc, err := pqsConsts(doms.PQS, "id", "h0", "ck0", "h", "k", "confirm", "ctx_handshake", "psk_salt", "sym", "tr_i2r", "tr_r2i")
		if err != nil {
			return ProVerifArtifact{}, err
		}
		constDecl := pvConstDecl(
			dc["id"], dc["h0"], dc["ck0"], dc["h"], dc["k"], dc["confirm"], dc["ctx_handshake"],
			dc["psk_salt"], dc["sym"], dc["tr_i2r"], dc["tr_r2i"],
			"HDR_XX", "HDR_IK", "MODE_PSK", "MODE_NOPSK", "ZERO_PSK", "ROLE_INIT", "ROLE_RESP",
			"TAG_CK0", "TAG_PSK_EX", "TAG_SYM",
			"TAG_XX_EE", "TAG_XX_KE", "TAG_XX_ES", "TAG_XX_KSR", "TAG_XX_SE", "TAG_XX_KSI",
			"TAG_IK_ES", "TAG_IK_KSR", "TAG_IK_EE", "TAG_IK_SE", "TAG_IK_KE", "TAG_IK_KSI",
			"TAG_TR_I2R",
			"LBL_XX_F1", "LBL_XX_F2A", "LBL_MODE", "LBL_XX_F2", "LBL_XX_F2C", "LBL_XX_F3A", "LBL_XX_F3B", "LBL_XX_F4",
			"LBL_IK_F1A", "LBL_IK_F1O", "LBL_IK_F1B", "LBL_IK_F1I", "LBL_IK_F1C",
			"LBL_IK_F2A", "LBL_IK_F2PRE", "LBL_IK_F2S", "LBL_IK_F2POST", "LBL_IK_F2C",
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
		).Replace(fmt.Sprintf(pvV2DowngradeTemplate, hdr))
		return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 6}, nil
	}
}
