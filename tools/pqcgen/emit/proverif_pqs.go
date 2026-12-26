package emit

import (
	"fmt"
	"strings"
)

type cxxMode uint8

const (
	cxxNormalFS cxxMode = iota
	cxxNormalAuth
	cxxCRQCAll
	cxxPQ1BrokenFS
	cxxPQ1BrokenAuth
)

const pvCascadeCIKTemplate = `%s
free m_i2r : bitstring [private].
free m_r2i : bitstring [private].

event RespFinished(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event InitFinished(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event RespConfirmedInit(dh_pk, kem_pk, dh_pk, kem_pk, key, key).

query attacker(m_i2r).
query attacker(m_r2i).
query ipk0 : dh_pk, ipk1 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, k1 : key, k2 : key;
  event(InitFinished(ipk0, ipk1, rpk0, rpk1, k1, k2)) ==> event(RespFinished(ipk0, ipk1, rpk0, rpk1, k1, k2)).
query ipk0 : dh_pk, ipk1 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, k1 : key, k2 : key;
  event(RespConfirmedInit(ipk0, ipk1, rpk0, rpk1, k1, k2)) ==> event(InitFinished(ipk0, ipk1, rpk0, rpk1, k1, k2)).

let Initiator(is0 : dh_sk, is1 : kem_sk, rpk0 : dh_pk, rpk1 : kem_pk) =
  new ie0 : dh_sk;
%s  new ie1 : kem_sk;
  new r_rs1 : kem_rand;
  let ck0 = DOM_CK0 in
  let ss0 = __INIT_DH_IE0_RPK0__ in
  let ck1 = kdf_ck(ck0, TAG_F1_S0, ss0) in
  let k0 = derive_k(ck1) in
  let ct_rs1 = kem_ct(rpk1, r_rs1) in
  let ss1 = kem_ss(rpk1, r_rs1) in
  let ck2 = kdf_ck(ck1, TAG_F1_S1, ss1) in
  let k1 = derive_k(ck2) in
  let id_blk = (kem_pk_of(ie1), pk_dh(is0), kem_pk_of(is1)) in
  let enc_id = aead_enc(k1, TAG_F1_S1, id_blk) in
  let enc0 = aead_enc(k0, TAG_F1_S0, (ct_rs1, enc_id)) in
  let ss_is = __INIT_DH_IS0_RPK0__ in
  let ck3 = kdf_ck(ck2, TAG_F1_P1, ss_is) in
  let kp1 = derive_k(ck3) in
  let enc_p1 = aead_enc(kp1, TAG_F1_P1, DOM_SIG) in
  out(c, (pk_dh(ie0), enc0, enc_p1));

  (* Flight 2 *)
  in(c, (repk0 : dh_pk, f2_enc0 : bitstring));
  let f2_ss0 = (__INIT_DH_IE0_REPK0__, __INIT_DH_IS0_REPK0__) in
  let ck4 = kdf_ck(ck3, TAG_F2_S0, f2_ss0) in
  let f2_k0 = derive_k(ck4) in
  let (ct_ie1 : bitstring, ct_is1 : bitstring, f2_enc1 : bitstring) = aead_dec(f2_enc0, f2_k0, TAG_F2_S0) in
  let ss_ie1 = kem_dec(ct_ie1, ie1) in
  let ss_is1 = kem_dec(ct_is1, is1) in
  let ck5 = kdf_ck(ck4, TAG_F2_S1, (ss_ie1, ss_is1)) in
  let f2_k1 = derive_k(ck5) in
  let p2 = aead_dec(f2_enc1, f2_k1, TAG_F2_S1) in
  if p2 = DOM_PQS then
  let ki2r = kdf_split1(ck5, DOM_PQS) in
  let kr2i = kdf_split2(ck5, DOM_PQS) in
  event InitFinished(pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
  out(c, aead_enc(ki2r, TAG_TR_I2R, m_i2r)).

let Responder(rs0 : dh_sk, rs1 : kem_sk, ipk0_exp : dh_pk, ipk1_exp : kem_pk) =
  new re0 : dh_sk;
%s  new r_ie1 : kem_rand;
  new r_is1 : kem_rand;
  in(c, (iepk0 : dh_pk, enc0 : bitstring, enc_p1 : bitstring));
  let ck0 = DOM_CK0 in
  let ss0 = __RESP_DH_RS0_IEPK0__ in
  let ck1 = kdf_ck(ck0, TAG_F1_S0, ss0) in
  let k0 = derive_k(ck1) in
  let (ct_rs1 : bitstring, enc_id : bitstring) = aead_dec(enc0, k0, TAG_F1_S0) in
  let ss1 = kem_dec(ct_rs1, rs1) in
  let ck2 = kdf_ck(ck1, TAG_F1_S1, ss1) in
  let k1 = derive_k(ck2) in
  let id_blk = aead_dec(enc_id, k1, TAG_F1_S1) in
  let (iepk1 : kem_pk, ispk0 : dh_pk, ispk1 : kem_pk) = id_blk in
  if ispk0 = ipk0_exp && ispk1 = ipk1_exp then
  let ss_is = __RESP_DH_RS0_ISPK0__ in
  let ck3 = kdf_ck(ck2, TAG_F1_P1, ss_is) in
  let kp1 = derive_k(ck3) in
  let p1 = aead_dec(enc_p1, kp1, TAG_F1_P1) in
  if p1 = DOM_SIG then

  (* Flight 2 *)
  let f2_ss0 = (__RESP_DH_RE0_IEPK0__, __RESP_DH_RE0_ISPK0__) in
  let ck4 = kdf_ck(ck3, TAG_F2_S0, f2_ss0) in
  let f2_k0 = derive_k(ck4) in
  let ct_ie1 = kem_ct(iepk1, r_ie1) in
  let ss_ie1 = kem_ss(iepk1, r_ie1) in
  let ct_is1 = kem_ct(ispk1, r_is1) in
  let ss_is1 = kem_ss(ispk1, r_is1) in
  let ck5 = kdf_ck(ck4, TAG_F2_S1, (ss_ie1, ss_is1)) in
  let f2_k1 = derive_k(ck5) in
  let f2_enc1 = aead_enc(f2_k1, TAG_F2_S1, DOM_PQS) in
  let f2_enc0 = aead_enc(f2_k0, TAG_F2_S0, (ct_ie1, ct_is1, f2_enc1)) in
  let ki2r = kdf_split1(ck5, DOM_PQS) in
  let kr2i = kdf_split2(ck5, DOM_PQS) in
  event RespFinished(ispk0, ispk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, (pk_dh(re0), f2_enc0));

  (* First transport confirmation authenticates Initiator possession of is1; Responder transport reply has strong FS *)
  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
  event RespConfirmedInit(ispk0, ispk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, aead_enc(kr2i, TAG_TR_R2I, m_r2i)).

process
  new is0 : dh_sk;
  new is1 : kem_sk;
  new rs0 : dh_sk;
  new rs1 : kem_sk;
  out(c, (pk_dh(is0), kem_pk_of(is1), pk_dh(rs0), kem_pk_of(rs1)));
%s  (Initiator(is0, is1, pk_dh(rs0), kem_pk_of(rs1)) | Responder(rs0, rs1, pk_dh(is0), kem_pk_of(is1)) | (phase 1; out(c, (is0, is1, rs0, rs1))))
`

const pvCascadeCXXTemplate = `%s
free m_i2r : bitstring [private].
free m_r2i : bitstring [private].

event InitFinished(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event RespFinished(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event RespConfirmedInit(dh_pk, kem_pk, dh_pk, kem_pk, key, key).

%s

let Initiator(is0 : dh_sk, is1 : kem_sk, rpk0_exp : dh_pk, rpk1_exp : kem_pk) =
  new ie0 : dh_sk;
%s  new ie1 : kem_sk;
%s  new ie20 : dh_sk;
%s  new r_rs1 : kem_rand;
%s  let ck0 = DOM_CK0 in
  out(c, (pk_dh(ie0), kem_pk_of(ie1)));

  (* F2 *)
  in(c, (repk0 : dh_pk, f2_enc0 : bitstring));
  let ss_f2_0 = __INIT_F2_DH__ in
  let ck1 = kdf_ck(ck0, TAG_F2_S0, ss_f2_0) in
  let k_f2_0 = derive_k(ck1) in
  let (ct_ie1 : bitstring, f2_enc1 : bitstring) = aead_dec(f2_enc0, k_f2_0, TAG_F2_S0) in
  let ss_f2_1 = __INIT_F2_KEM__ in
  let ck2 = kdf_ck(ck1, TAG_F2_S1, ss_f2_1) in
  let k_f2_1 = derive_k(ck2) in
  let (rpk0 : dh_pk, rpk1 : kem_pk) = aead_dec(f2_enc1, k_f2_1, TAG_F2_S1) in
  if rpk0 = rpk0_exp && rpk1 = rpk1_exp then

  (* F3 *)
  let ss_f3_0 = (__INIT_F3_DH_A__, __INIT_F3_DH_B__) in
  let ck3 = kdf_ck(ck2, TAG_F3_S0, ss_f3_0) in
  let k_f3_0 = derive_k(ck3) in
  let ct_rs1 = kem_ct(rpk1, r_rs1) in
  let ss_f3_1 = __INIT_F3_KEM__ in
  let ck4 = kdf_ck(ck3, TAG_F3_S1, ss_f3_1) in
  let k_f3_1 = derive_k(ck4) in
  let f3_enc1 = aead_enc(k_f3_1, TAG_F3_S1, (pk_dh(is0), kem_pk_of(is1))) in
  let f3_enc0 = aead_enc(k_f3_0, TAG_F3_S0, (ct_rs1, f3_enc1)) in
  out(c, (pk_dh(ie20), f3_enc0));

  (* F4 *)
  in(c, (re2pk0 : dh_pk, f4_enc0 : bitstring));
  let ss_f4_0 = (__INIT_F4_DH_A__, __INIT_F4_DH_B__) in
  let ck5 = kdf_ck(ck4, TAG_F4_S0, ss_f4_0) in
  let k_f4_0 = derive_k(ck5) in
  let (ct_is1 : bitstring, f4_enc1 : bitstring) = aead_dec(f4_enc0, k_f4_0, TAG_F4_S0) in
  let ss_f4_1 = __INIT_F4_KEM__ in
  let ck6 = kdf_ck(ck5, TAG_F4_S1, ss_f4_1) in
  let k_f4_1 = derive_k(ck6) in
  let p4 = aead_dec(f4_enc1, k_f4_1, TAG_F4_S1) in
  if p4 = DOM_PQS then
  let ki2r = kdf_split1(ck6, DOM_PQS) in
  let kr2i = kdf_split2(ck6, DOM_PQS) in
  event InitFinished(pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
  out(c, aead_enc(ki2r, TAG_TR_I2R, m_i2r)).

let Responder(rs0 : dh_sk, rs1 : kem_sk, ipk0_exp : dh_pk, ipk1_exp : kem_pk) =
  new re0 : dh_sk;
%s  new r_ie1 : kem_rand;
%s  new re20 : dh_sk;
%s  new r_is1 : kem_rand;
%s  in(c, (iepk0 : dh_pk, iepk1 : kem_pk));
  let ck0 = DOM_CK0 in

  (* F2 *)
  let ss_f2_0 = __RESP_F2_DH__ in
  let ck1 = kdf_ck(ck0, TAG_F2_S0, ss_f2_0) in
  let k_f2_0 = derive_k(ck1) in
  let ct_ie1 = kem_ct(iepk1, r_ie1) in
  let ss_f2_1 = __RESP_F2_KEM__ in
  let ck2 = kdf_ck(ck1, TAG_F2_S1, ss_f2_1) in
  let k_f2_1 = derive_k(ck2) in
  let f2_enc1 = aead_enc(k_f2_1, TAG_F2_S1, (pk_dh(rs0), kem_pk_of(rs1))) in
  let f2_enc0 = aead_enc(k_f2_0, TAG_F2_S0, (ct_ie1, f2_enc1)) in
  out(c, (pk_dh(re0), f2_enc0));

  (* F3 *)
  in(c, (ie2pk0 : dh_pk, f3_enc0 : bitstring));
  let ss_f3_0 = (__RESP_F3_DH_A__, __RESP_F3_DH_B__) in
  let ck3 = kdf_ck(ck2, TAG_F3_S0, ss_f3_0) in
  let k_f3_0 = derive_k(ck3) in
  let (ct_rs1 : bitstring, f3_enc1 : bitstring) = aead_dec(f3_enc0, k_f3_0, TAG_F3_S0) in
  let ss_f3_1 = __RESP_F3_KEM__ in
  let ck4 = kdf_ck(ck3, TAG_F3_S1, ss_f3_1) in
  let k_f3_1 = derive_k(ck4) in
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec(f3_enc1, k_f3_1, TAG_F3_S1) in
  if ipk0 = ipk0_exp && ipk1 = ipk1_exp then

  (* F4 *)
  let ss_f4_0 = (__RESP_F4_DH_A__, __RESP_F4_DH_B__) in
  let ck5 = kdf_ck(ck4, TAG_F4_S0, ss_f4_0) in
  let k_f4_0 = derive_k(ck5) in
  let ct_is1 = kem_ct(ipk1, r_is1) in
  let ss_f4_1 = __RESP_F4_KEM__ in
  let ck6 = kdf_ck(ck5, TAG_F4_S1, ss_f4_1) in
  let k_f4_1 = derive_k(ck6) in
  let f4_enc1 = aead_enc(k_f4_1, TAG_F4_S1, DOM_PQS) in
  let f4_enc0 = aead_enc(k_f4_0, TAG_F4_S0, (ct_is1, f4_enc1)) in
  let ki2r = kdf_split1(ck6, DOM_PQS) in
  let kr2i = kdf_split2(ck6, DOM_PQS) in
  event RespFinished(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, (pk_dh(re20), f4_enc0));

  (* First transport confirmation authenticates Initiator possession of static keys; Responder transport reply has strong FS *)
  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
  event RespConfirmedInit(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, aead_enc(kr2i, TAG_TR_R2I, m_r2i)).

process
  new is0 : dh_sk;
  new is1 : kem_sk;
  new rs0 : dh_sk;
  new rs1 : kem_sk;
  out(c, (pk_dh(is0), kem_pk_of(is1), pk_dh(rs0), kem_pk_of(rs1)));
%s  (Initiator(is0, is1, pk_dh(rs0), kem_pk_of(rs1)) | Responder(rs0, rs1, pk_dh(is0), kem_pk_of(is1))%s)
`

const pvCascadeCXX3StageTemplate = `%s
free m_i2r : bitstring [private].
free m_r2i : bitstring [private].

event InitFinished(dh_pk, kem_pk, kem_pk, dh_pk, kem_pk, kem_pk, key, key).
event RespFinished(dh_pk, kem_pk, kem_pk, dh_pk, kem_pk, kem_pk, key, key).
event RespConfirmedInit(dh_pk, kem_pk, kem_pk, dh_pk, kem_pk, kem_pk, key, key).

query attacker(m_i2r).
query attacker(m_r2i).
query ipk0 : dh_pk, ipk1 : kem_pk, ipk2 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, rpk2 : kem_pk, k1 : key, k2 : key;
  event(InitFinished(ipk0, ipk1, ipk2, rpk0, rpk1, rpk2, k1, k2)) ==> event(RespFinished(ipk0, ipk1, ipk2, rpk0, rpk1, rpk2, k1, k2)).
query ipk0 : dh_pk, ipk1 : kem_pk, ipk2 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, rpk2 : kem_pk, k1 : key, k2 : key;
  event(RespConfirmedInit(ipk0, ipk1, ipk2, rpk0, rpk1, rpk2, k1, k2)) ==> event(InitFinished(ipk0, ipk1, ipk2, rpk0, rpk1, rpk2, k1, k2)).

let Initiator(is0 : dh_sk, is1 : kem_sk, is2 : kem_sk, rpk0_exp : dh_pk, rpk1_exp : kem_pk, rpk2_exp : kem_pk) =
  new ie0 : dh_sk;
  out(c, ie0);
  new ie1 : kem_sk;
  out(c, ie1);
  new ie2 : kem_sk;
  new ie20 : dh_sk;
  out(c, ie20);
  new r_rs1 : kem_rand;
  out(c, r_rs1);
  new r_rs2 : kem_rand;
  let ck0 = DOM_CK0 in
  out(c, (pk_dh(ie0), kem_pk_of(ie1), kem_pk_of(ie2)));

  (* F2: Stage 0 (DH) + Stage 1 (ML-KEM) completely broken via broken_s01; Stage 2 (HQC-5) honest IND-CCA2 *)
  in(c, (repk0 : dh_pk, f2_enc0 : bitstring));
  let ck1 = kdf_ck(ck0, TAG_F2_S0, broken_s01(dpk2bs(repk0))) in
  let k_f2_0 = derive_k(ck1) in
  let (ct_ie1 : bitstring, f2_env1 : bitstring) = aead_dec(f2_enc0, k_f2_0, TAG_F2_S0) in
  let ck2a = kdf_ck(ck0, TAG_F2_S1, broken_s01(ct_ie1)) in
  let k_f2_1 = derive_k(ck2a) in
  let (ct_ie2 : bitstring, f2_enc2 : bitstring) = aead_dec(f2_env1, k_f2_1, TAG_F2_S1) in
  let ss_f2_2 = kem_dec(ct_ie2, ie2) in
  let ck2b = kdf_ck(ck2a, TAG_F2_S2, ss_f2_2) in
  let k_f2_2 = derive_k(ck2b) in
  let (rpk0 : dh_pk, rpk1 : kem_pk, rpk2 : kem_pk) = aead_dec(f2_enc2, k_f2_2, TAG_F2_S2) in
  if rpk0 = rpk0_exp && rpk1 = rpk1_exp && rpk2 = rpk2_exp then

  (* F3 *)
  let ck3 = kdf_ck(ck2b, TAG_F3_S0, broken_s01(dpk2bs(pk_dh(ie20)))) in
  let k_f3_0 = derive_k(ck3) in
  let ct_rs1 = kem_ct(rpk1, r_rs1) in
  let ck4a = kdf_ck(ck2b, TAG_F3_S1, broken_s01(ct_rs1)) in
  let k_f3_1 = derive_k(ck4a) in
  let ct_rs2 = kem_ct(rpk2, r_rs2) in
  let ss_f3_2 = kem_ss(rpk2, r_rs2) in
  let ck4b = kdf_ck(ck4a, TAG_F3_S2, ss_f3_2) in
  let k_f3_2 = derive_k(ck4b) in
  let f3_enc2 = aead_enc(k_f3_2, TAG_F3_S2, (pk_dh(is0), kem_pk_of(is1), kem_pk_of(is2))) in
  let f3_env1 = aead_enc(k_f3_1, TAG_F3_S1, (ct_rs2, f3_enc2)) in
  let f3_enc0 = aead_enc(k_f3_0, TAG_F3_S0, (ct_rs1, f3_env1)) in
  out(c, (pk_dh(ie20), f3_enc0));

  (* F4 *)
  in(c, (re2pk0 : dh_pk, f4_enc0 : bitstring));
  let ck5 = kdf_ck(ck4b, TAG_F4_S0, broken_s01(dpk2bs(re2pk0))) in
  let k_f4_0 = derive_k(ck5) in
  let (ct_is1 : bitstring, f4_env1 : bitstring) = aead_dec(f4_enc0, k_f4_0, TAG_F4_S0) in
  let ck6a = kdf_ck(ck4b, TAG_F4_S1, broken_s01(ct_is1)) in
  let k_f4_1 = derive_k(ck6a) in
  let (ct_is2 : bitstring, f4_enc2 : bitstring) = aead_dec(f4_env1, k_f4_1, TAG_F4_S1) in
  let ss_f4_2 = kem_dec(ct_is2, is2) in
  let ck6b = kdf_ck(ck6a, TAG_F4_S2, ss_f4_2) in
  let k_f4_2 = derive_k(ck6b) in
  let p4 = aead_dec(f4_enc2, k_f4_2, TAG_F4_S2) in
  if p4 = DOM_PQS then
  let ki2r = kdf_split1(ck6b, DOM_PQS) in
  let kr2i = kdf_split2(ck6b, DOM_PQS) in
  event InitFinished(pk_dh(is0), kem_pk_of(is1), kem_pk_of(is2), rpk0, rpk1, rpk2, ki2r, kr2i);
  out(c, aead_enc(ki2r, TAG_TR_I2R, m_i2r)).

let Responder(rs0 : dh_sk, rs1 : kem_sk, rs2 : kem_sk, ipk0_exp : dh_pk, ipk1_exp : kem_pk, ipk2_exp : kem_pk) =
  new re0 : dh_sk;
  out(c, re0);
  new r_ie1 : kem_rand;
  out(c, r_ie1);
  new r_ie2 : kem_rand;
  new re20 : dh_sk;
  out(c, re20);
  new r_is1 : kem_rand;
  out(c, r_is1);
  new r_is2 : kem_rand;
  in(c, (iepk0 : dh_pk, iepk1 : kem_pk, iepk2 : kem_pk));
  let ck0 = DOM_CK0 in

  (* F2 *)
  let ck1 = kdf_ck(ck0, TAG_F2_S0, broken_s01(dpk2bs(pk_dh(re0)))) in
  let k_f2_0 = derive_k(ck1) in
  let ct_ie1 = kem_ct(iepk1, r_ie1) in
  let ck2a = kdf_ck(ck0, TAG_F2_S1, broken_s01(ct_ie1)) in
  let k_f2_1 = derive_k(ck2a) in
  let ct_ie2 = kem_ct(iepk2, r_ie2) in
  let ss_f2_2 = kem_ss(iepk2, r_ie2) in
  let ck2b = kdf_ck(ck2a, TAG_F2_S2, ss_f2_2) in
  let k_f2_2 = derive_k(ck2b) in
  let f2_enc2 = aead_enc(k_f2_2, TAG_F2_S2, (pk_dh(rs0), kem_pk_of(rs1), kem_pk_of(rs2))) in
  let f2_env1 = aead_enc(k_f2_1, TAG_F2_S1, (ct_ie2, f2_enc2)) in
  let f2_enc0 = aead_enc(k_f2_0, TAG_F2_S0, (ct_ie1, f2_env1)) in
  out(c, (pk_dh(re0), f2_enc0));

  (* F3 *)
  in(c, (ie2pk0 : dh_pk, f3_enc0 : bitstring));
  let ck3 = kdf_ck(ck2b, TAG_F3_S0, broken_s01(dpk2bs(ie2pk0))) in
  let k_f3_0 = derive_k(ck3) in
  let (ct_rs1 : bitstring, f3_env1 : bitstring) = aead_dec(f3_enc0, k_f3_0, TAG_F3_S0) in
  let ck4a = kdf_ck(ck2b, TAG_F3_S1, broken_s01(ct_rs1)) in
  let k_f3_1 = derive_k(ck4a) in
  let (ct_rs2 : bitstring, f3_enc2 : bitstring) = aead_dec(f3_env1, k_f3_1, TAG_F3_S1) in
  let ss_f3_2 = kem_dec(ct_rs2, rs2) in
  let ck4b = kdf_ck(ck4a, TAG_F3_S2, ss_f3_2) in
  let k_f3_2 = derive_k(ck4b) in
  let (ipk0 : dh_pk, ipk1 : kem_pk, ipk2 : kem_pk) = aead_dec(f3_enc2, k_f3_2, TAG_F3_S2) in
  if ipk0 = ipk0_exp && ipk1 = ipk1_exp && ipk2 = ipk2_exp then

  (* F4 *)
  let ck5 = kdf_ck(ck4b, TAG_F4_S0, broken_s01(dpk2bs(pk_dh(re20)))) in
  let k_f4_0 = derive_k(ck5) in
  let ct_is1 = kem_ct(ipk1, r_is1) in
  let ck6a = kdf_ck(ck4b, TAG_F4_S1, broken_s01(ct_is1)) in
  let k_f4_1 = derive_k(ck6a) in
  let ct_is2 = kem_ct(ipk2, r_is2) in
  let ss_f4_2 = kem_ss(ipk2, r_is2) in
  let ck6b = kdf_ck(ck6a, TAG_F4_S2, ss_f4_2) in
  let k_f4_2 = derive_k(ck6b) in
  let f4_enc2 = aead_enc(k_f4_2, TAG_F4_S2, DOM_PQS) in
  let f4_env1 = aead_enc(k_f4_1, TAG_F4_S1, (ct_is2, f4_enc2)) in
  let f4_enc0 = aead_enc(k_f4_0, TAG_F4_S0, (ct_is1, f4_env1)) in
  let ki2r = kdf_split1(ck6b, DOM_PQS) in
  let kr2i = kdf_split2(ck6b, DOM_PQS) in
  event RespFinished(ipk0, ipk1, ipk2, pk_dh(rs0), kem_pk_of(rs1), kem_pk_of(rs2), ki2r, kr2i);
  out(c, (pk_dh(re20), f4_enc0));

  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, TAG_TR_I2R) in
  event RespConfirmedInit(ipk0, ipk1, ipk2, pk_dh(rs0), kem_pk_of(rs1), kem_pk_of(rs2), ki2r, kr2i);
  out(c, aead_enc(kr2i, TAG_TR_R2I, m_r2i)).

process
  new is0 : dh_sk;
  new is1 : kem_sk;
  new is2 : kem_sk;
  new rs0 : dh_sk;
  new rs1 : kem_sk;
  new rs2 : kem_sk;
  out(c, (pk_dh(is0), kem_pk_of(is1), kem_pk_of(is2), pk_dh(rs0), kem_pk_of(rs1), kem_pk_of(rs2)));
  (* Stage 0 classical AND Stage 1 PQ (static + ephemeral) compromised; Stage 2 Cat. 5 PQ (HQC-5) honest *)
  out(c, (is0, is1, rs0, rs1));
  (Initiator(is0, is1, is2, pk_dh(rs0), kem_pk_of(rs1), kem_pk_of(rs2)) | Responder(rs0, rs1, rs2, pk_dh(is0), kem_pk_of(is1), kem_pk_of(is2)) | (phase 1; out(c, (is2, rs2))))
`

const pvCascadePCS2EpochTemplate = `%s
set preciseActions = true.

(* Authenticated passive-observation channel for post-compromise healing exchange *)
free pcs_init_ch : channel [private].
free pcs_resp_ch : channel [private].
free m_epoch2_i2r : bitstring [private].
free m_epoch2_r2i : bitstring [private].

event RespRatchetDone(key, key).
event InitRatchetDone(key, key).

query attacker(m_epoch2_i2r).
query attacker(m_epoch2_r2i).
query k1 : key, k2 : key;
  event(InitRatchetDone(k1, k2)) ==> event(RespRatchetDone(k1, k2)).

let RatchetInitiator(k1_i2r : key, k1_r2i : key) =
  new ep0 : dh_sk;
  (* Also leak Stage 0 ephemeral DH to verify PQ PCS healing even under CRQC *)
  out(c, ep0);
  new ep1 : kem_sk;
  let init_body = (pk_dh(ep0), kem_pk_of(ep1)) in
  out(c, init_body);
  out(pcs_init_ch, init_body);

  in(pcs_resp_ch, (repk0 : dh_pk, enc0 : bitstring));
  let ss0 = dh(ep0, repk0) in
  let h_r = h4(DOM_RATCHET, (k1_i2r, k1_r2i), init_body, dpk2bs(repk0)) in
  let ck0 = kdf_ck(h2(DOM_RATCHET, (k1_i2r, k1_r2i)), dpk2bs(repk0), ss0) in
  let kr0 = derive_k(ck0) in
  let nr0 = n_of(h_r) in
  let ct1 = aead_dec(enc0, kr0, nr0, h_r) in
  let ss1 = kem_dec(ct1, ep1) in
  let h_r1 = h2(h_r, ct1) in
  let ck1 = kdf_ck(ck0, ct1, ss1) in
  let k2_i2r = kdf_split1(ck1, h_r1) in
  let k2_r2i = kdf_split2(ck1, h_r1) in
  event InitRatchetDone(k2_i2r, k2_r2i);
  out(c, aead_enc(k2_i2r, n_of(h_r1), h_r1, m_epoch2_i2r)).

let RatchetResponder(k1_i2r : key, k1_r2i : key) =
  new re0 : dh_sk;
  out(c, re0);
  new r1 : kem_rand;
  in(pcs_init_ch, init_body : bitstring);
  let (epk0 : dh_pk, epk1 : kem_pk) = init_body in
  let ss0 = dh(re0, epk0) in
  let h_r = h4(DOM_RATCHET, (k1_i2r, k1_r2i), init_body, dpk2bs(pk_dh(re0))) in
  let ck0 = kdf_ck(h2(DOM_RATCHET, (k1_i2r, k1_r2i)), dpk2bs(pk_dh(re0)), ss0) in
  let kr0 = derive_k(ck0) in
  let nr0 = n_of(h_r) in
  let ct1 = kem_ct(epk1, r1) in
  let ss1 = kem_ss(epk1, r1) in
  let enc0 = aead_enc(kr0, nr0, h_r, ct1) in
  let h_r1 = h2(h_r, ct1) in
  let ck1 = kdf_ck(ck0, ct1, ss1) in
  let k2_i2r = kdf_split1(ck1, h_r1) in
  let k2_r2i = kdf_split2(ck1, h_r1) in
  event RespRatchetDone(k2_i2r, k2_r2i);
  out(c, (pk_dh(re0), enc0));
  out(pcs_resp_ch, (pk_dh(re0), enc0));
  out(c, aead_enc(k2_r2i, n_of(h_r1), h_r1, m_epoch2_r2i)).

process
  (* Epoch 1 transport keys are fully compromised in phase 0; bounded 2-epoch cascaded KEM ratchet heals secrecy *)
  new k1_i2r : key;
  new k1_r2i : key;
  out(c, (k1_i2r, k1_r2i));
  (RatchetInitiator(k1_i2r, k1_r2i) | RatchetResponder(k1_i2r, k1_r2i))
`

const (
	pvCXXFSQueries = `query attacker(m_i2r).
query attacker(m_r2i).`

	pvCXXAuthQueries = `query ipk0 : dh_pk, ipk1 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, k1 : key, k2 : key;
  event(InitFinished(ipk0, ipk1, rpk0, rpk1, k1, k2)) ==> event(RespFinished(ipk0, ipk1, rpk0, rpk1, k1, k2)).
query ipk0 : dh_pk, ipk1 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, k1 : key, k2 : key;
  event(RespConfirmedInit(ipk0, ipk1, rpk0, rpk1, k1, k2)) ==> event(InitFinished(ipk0, ipk1, rpk0, rpk1, k1, k2)).`

	pvCXXAllQueries = pvCXXFSQueries + "\n" + pvCXXAuthQueries
)

func applyCIKDHExprs(body string, crqc bool) string {
	if crqc {
		return strings.NewReplacer(
			"__INIT_DH_IE0_RPK0__", "dh_pub(pk_dh(ie0), rpk0)",
			"__INIT_DH_IS0_RPK0__", "dh_pub(pk_dh(is0), rpk0)",
			"__INIT_DH_IE0_REPK0__", "dh_pub(pk_dh(ie0), repk0)",
			"__INIT_DH_IS0_REPK0__", "dh_pub(pk_dh(is0), repk0)",
			"__RESP_DH_RS0_IEPK0__", "dh_pub(iepk0, pk_dh(rs0))",
			"__RESP_DH_RS0_ISPK0__", "dh_pub(ispk0, pk_dh(rs0))",
			"__RESP_DH_RE0_IEPK0__", "dh_pub(iepk0, pk_dh(re0))",
			"__RESP_DH_RE0_ISPK0__", "dh_pub(ispk0, pk_dh(re0))",
		).Replace(body)
	}
	return strings.NewReplacer(
		"__INIT_DH_IE0_RPK0__", "dh(ie0, rpk0)",
		"__INIT_DH_IS0_RPK0__", "dh(is0, rpk0)",
		"__INIT_DH_IE0_REPK0__", "dh(ie0, repk0)",
		"__INIT_DH_IS0_REPK0__", "dh(is0, repk0)",
		"__RESP_DH_RS0_IEPK0__", "dh(rs0, iepk0)",
		"__RESP_DH_RS0_ISPK0__", "dh(rs0, ispk0)",
		"__RESP_DH_RE0_IEPK0__", "dh(re0, iepk0)",
		"__RESP_DH_RE0_ISPK0__", "dh(re0, ispk0)",
	).Replace(body)
}

func emitCascadeCIK(name string, leakStage0 bool) ProVerifArtifact {
	var leakStatic, leakInitEph0, leakRespEph0 string
	dhDecl := pvDHStandardDecl
	if leakStage0 {
		dhDecl = pvDHCRQCDecl
		leakStatic = "  out(c, (is0, rs0));\n"
		leakInitEph0 = "  out(c, ie0);\n"
		leakRespEph0 = "  out(c, re0);\n"
	}
	hdr := fmt.Sprintf(pvPQSHeader, dhDecl)
	body := fmt.Sprintf(pvCascadeCIKTemplate, hdr, leakInitEph0, leakRespEph0, leakStatic)
	body = applyCIKDHExprs(body, leakStage0)
	return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 4}
}

func applyCXXDHAndKEMExprs(body string, crqc, pq1Broken bool) string {
	var dhRep, kemRep *strings.Replacer
	if crqc {
		dhRep = strings.NewReplacer(
			"__INIT_F2_DH__", "dh_pub(pk_dh(ie0), repk0)",
			"__INIT_F3_DH_A__", "dh_pub(pk_dh(ie20), repk0)",
			"__INIT_F3_DH_B__", "dh_pub(pk_dh(ie20), rpk0)",
			"__INIT_F4_DH_A__", "dh_pub(pk_dh(ie20), re2pk0)",
			"__INIT_F4_DH_B__", "dh_pub(pk_dh(is0), re2pk0)",
			"__RESP_F2_DH__", "dh_pub(iepk0, pk_dh(re0))",
			"__RESP_F3_DH_A__", "dh_pub(ie2pk0, pk_dh(re0))",
			"__RESP_F3_DH_B__", "dh_pub(ie2pk0, pk_dh(rs0))",
			"__RESP_F4_DH_A__", "dh_pub(ie2pk0, pk_dh(re20))",
			"__RESP_F4_DH_B__", "dh_pub(ipk0, pk_dh(re20))",
		)
	} else {
		dhRep = strings.NewReplacer(
			"__INIT_F2_DH__", "dh(ie0, repk0)",
			"__INIT_F3_DH_A__", "dh(ie20, repk0)",
			"__INIT_F3_DH_B__", "dh(ie20, rpk0)",
			"__INIT_F4_DH_A__", "dh(ie20, re2pk0)",
			"__INIT_F4_DH_B__", "dh(is0, re2pk0)",
			"__RESP_F2_DH__", "dh(re0, iepk0)",
			"__RESP_F3_DH_A__", "dh(re0, ie2pk0)",
			"__RESP_F3_DH_B__", "dh(rs0, ie2pk0)",
			"__RESP_F4_DH_A__", "dh(re20, ie2pk0)",
			"__RESP_F4_DH_B__", "dh(re20, ipk0)",
		)
	}
	if pq1Broken {
		kemRep = strings.NewReplacer(
			"__INIT_F2_KEM__", "kem1_break(ct_ie1)",
			"__INIT_F3_KEM__", "kem1_break(ct_rs1)",
			"__INIT_F4_KEM__", "kem1_break(ct_is1)",
			"__RESP_F2_KEM__", "kem1_break(ct_ie1)",
			"__RESP_F3_KEM__", "kem1_break(ct_rs1)",
			"__RESP_F4_KEM__", "kem1_break(ct_is1)",
		)
	} else {
		kemRep = strings.NewReplacer(
			"__INIT_F2_KEM__", "kem_dec(ct_ie1, ie1)",
			"__INIT_F3_KEM__", "kem_ss(rpk1, r_rs1)",
			"__INIT_F4_KEM__", "kem_dec(ct_is1, is1)",
			"__RESP_F2_KEM__", "kem_ss(iepk1, r_ie1)",
			"__RESP_F3_KEM__", "kem_dec(ct_rs1, rs1)",
			"__RESP_F4_KEM__", "kem_ss(ipk1, r_is1)",
		)
	}
	return kemRep.Replace(dhRep.Replace(body))
}

type cxxModeConfig struct {
	crqc      bool
	pq1Broken bool
	withFS    bool
	queries   string
	trues     int
}

func configForCXXMode(mode cxxMode) cxxModeConfig {
	switch mode {
	case cxxNormalAuth:
		return cxxModeConfig{queries: pvCXXAuthQueries, trues: 2}
	case cxxCRQCAll:
		return cxxModeConfig{crqc: true, withFS: true, queries: pvCXXAllQueries, trues: 4}
	case cxxPQ1BrokenFS:
		return cxxModeConfig{pq1Broken: true, withFS: true, queries: pvCXXFSQueries, trues: 2}
	case cxxPQ1BrokenAuth:
		return cxxModeConfig{pq1Broken: true, queries: pvCXXAuthQueries, trues: 2}
	default:
		return cxxModeConfig{withFS: true, queries: pvCXXFSQueries, trues: 2}
	}
}

func emitCascadeCXX(name string, mode cxxMode) ProVerifArtifact {
	cfg := configForCXXMode(mode)
	var leakStatic, leakIE0, leakIE1, leakIE20, leakRE0, leakRE20, leakRIE1, leakRRS1, leakRIS1 string
	dhDecl := pvDHStandardDecl
	if cfg.crqc {
		dhDecl = pvDHCRQCDecl
		leakStatic += "  out(c, (is0, rs0));\n"
		leakIE0 = "  out(c, ie0);\n"
		leakIE20 = "  out(c, ie20);\n"
		leakRE0 = "  out(c, re0);\n"
		leakRE20 = "  out(c, re20);\n"
	}
	if cfg.pq1Broken {
		leakStatic += "  out(c, (is1, rs1));\n"
		leakIE1 = "  out(c, ie1);\n"
		leakRIE1 = "  out(c, r_ie1);\n"
		leakRRS1 = "  out(c, r_rs1);\n"
		leakRIS1 = "  out(c, r_is1);\n"
	}
	phase1 := ""
	if cfg.withFS {
		phase1 = " | (phase 1; out(c, (is0, is1, rs0, rs1)))"
	}
	hdr := fmt.Sprintf(pvPQSHeader, dhDecl)
	body := fmt.Sprintf(pvCascadeCXXTemplate, hdr, cfg.queries, leakIE0, leakIE1, leakIE20, leakRRS1, leakRE0, leakRIE1, leakRE20, leakRIS1, leakStatic, phase1)
	body = applyCXXDHAndKEMExprs(body, cfg.crqc, cfg.pq1Broken)
	return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: cfg.trues}
}

func emitCascadeCXX3Stage(name string) ProVerifArtifact {
	hdr := fmt.Sprintf(pvPQSHeader, pvDHCRQCDecl)
	body := fmt.Sprintf(pvCascadeCXX3StageTemplate, hdr)
	return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 4}
}

func emitCascadePCS2Epoch(name string) ProVerifArtifact {
	body := fmt.Sprintf(pvCascadePCS2EpochTemplate, pvHeader)
	return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 3}
}
