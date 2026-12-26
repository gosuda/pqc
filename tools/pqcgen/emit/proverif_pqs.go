package emit

import "fmt"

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
  let h0 = h3(DOM_PQS, dpk2bs(rpk0), kpk2bs(rpk1)) in
  let ck0 = h2(DOM_CK0, h0) in
  let h1 = h3(TAG_F1_S0, h0, dpk2bs(pk_dh(ie0))) in
  let ss0 = dh(ie0, rpk0) in
  let ck1 = kdf_ck(ck0, (TAG_F1_S0, pk_dh(ie0)), ss0) in
  let k0 = derive_k(ck1) in
  let n0 = n_of((TAG_F1_S0, h1)) in
  let ct_rs1 = kem_ct(rpk1, r_rs1) in
  let ss1 = kem_ss(rpk1, r_rs1) in
  let h2v = h3(TAG_F1_S1, h1, ct_rs1) in
  let ck2 = kdf_ck(ck1, (TAG_F1_S1, ct_rs1), ss1) in
  let k1 = derive_k(ck2) in
  let n1 = n_of((TAG_F1_S1, h2v)) in
  let id_blk = (kem_pk_of(ie1), pk_dh(is0), kem_pk_of(is1)) in
  let enc_id = aead_enc(k1, n1, (TAG_F1_S1, h2v), id_blk) in
  let enc0 = aead_enc(k0, n0, (TAG_F1_S0, h1), (ct_rs1, enc_id)) in
  let h3v = h3(TAG_F1_P1, h2v, id_blk) in
  let ss_is = dh(is0, rpk0) in
  let ck3 = kdf_ck(ck2, (TAG_F1_P1, id_blk), ss_is) in
  let kp1 = derive_k(ck3) in
  let np1 = n_of((TAG_F1_P1, h3v)) in
  let enc_p1 = aead_enc(kp1, np1, (TAG_F1_P1, h3v), DOM_SIG) in
  let h3p = h3(TAG_F1_P1, h3v, DOM_SIG) in
  out(c, (pk_dh(ie0), enc0, enc_p1));

  (* Flight 2 *)
  in(c, (repk0 : dh_pk, f2_enc0 : bitstring));
  let h4v = h3(TAG_F2_S0, h3p, dpk2bs(repk0)) in
  let f2_ss0 = (dh(ie0, repk0), dh(is0, repk0)) in
  let ck4 = kdf_ck(ck3, (TAG_F2_S0, repk0), f2_ss0) in
  let f2_k0 = derive_k(ck4) in
  let f2_n0 = n_of((TAG_F2_S0, h4v)) in
  let (ct_ie1 : bitstring, ct_is1 : bitstring, f2_enc1 : bitstring) = aead_dec(f2_enc0, f2_k0, f2_n0, (TAG_F2_S0, h4v)) in
  let ss_ie1 = kem_dec(ct_ie1, ie1) in
  let ss_is1 = kem_dec(ct_is1, is1) in
  let h5v = h4(TAG_F2_S1, h4v, ct_ie1, ct_is1) in
  let ck5 = kdf_ck(ck4, (TAG_F2_S1, ct_ie1, ct_is1), (ss_ie1, ss_is1)) in
  let f2_k1 = derive_k(ck5) in
  let f2_n1 = n_of((TAG_F2_S1, h5v)) in
  let p2 = aead_dec(f2_enc1, f2_k1, f2_n1, (TAG_F2_S1, h5v)) in
  if p2 = DOM_PQS then
  let h5p = h3(TAG_F2_S1, h5v, DOM_PQS) in
  let ki2r = kdf_split1(ck5, h5p) in
  let kr2i = kdf_split2(ck5, h5p) in
  event InitFinished(pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
  out(c, aead_enc(ki2r, n_of((TAG_TR_I2R, h5p)), (TAG_TR_I2R, h5p), m_i2r)).

let Responder(rs0 : dh_sk, rs1 : kem_sk, ipk0_exp : dh_pk, ipk1_exp : kem_pk) =
  new re0 : dh_sk;
%s  new r_ie1 : kem_rand;
  new r_is1 : kem_rand;
  in(c, (iepk0 : dh_pk, enc0 : bitstring, enc_p1 : bitstring));
  let h0 = h3(DOM_PQS, dpk2bs(pk_dh(rs0)), kpk2bs(kem_pk_of(rs1))) in
  let ck0 = h2(DOM_CK0, h0) in
  let h1 = h3(TAG_F1_S0, h0, dpk2bs(iepk0)) in
  let ss0 = dh(rs0, iepk0) in
  let ck1 = kdf_ck(ck0, (TAG_F1_S0, iepk0), ss0) in
  let k0 = derive_k(ck1) in
  let n0 = n_of((TAG_F1_S0, h1)) in
  let (ct_rs1 : bitstring, enc_id : bitstring) = aead_dec(enc0, k0, n0, (TAG_F1_S0, h1)) in
  let ss1 = kem_dec(ct_rs1, rs1) in
  let h2v = h3(TAG_F1_S1, h1, ct_rs1) in
  let ck2 = kdf_ck(ck1, (TAG_F1_S1, ct_rs1), ss1) in
  let k1 = derive_k(ck2) in
  let n1 = n_of((TAG_F1_S1, h2v)) in
  let id_blk = aead_dec(enc_id, k1, n1, (TAG_F1_S1, h2v)) in
  let (iepk1 : kem_pk, ispk0 : dh_pk, ispk1 : kem_pk) = id_blk in
  if ispk0 = ipk0_exp && ispk1 = ipk1_exp then
  let h3v = h3(TAG_F1_P1, h2v, id_blk) in
  let ss_is = dh(rs0, ispk0) in
  let ck3 = kdf_ck(ck2, (TAG_F1_P1, id_blk), ss_is) in
  let kp1 = derive_k(ck3) in
  let np1 = n_of((TAG_F1_P1, h3v)) in
  let p1 = aead_dec(enc_p1, kp1, np1, (TAG_F1_P1, h3v)) in
  if p1 = DOM_SIG then
  let h3p = h3(TAG_F1_P1, h3v, DOM_SIG) in

  (* Flight 2 *)
  let h4v = h3(TAG_F2_S0, h3p, dpk2bs(pk_dh(re0))) in
  let f2_ss0 = (dh(re0, iepk0), dh(re0, ispk0)) in
  let ck4 = kdf_ck(ck3, (TAG_F2_S0, pk_dh(re0)), f2_ss0) in
  let f2_k0 = derive_k(ck4) in
  let f2_n0 = n_of((TAG_F2_S0, h4v)) in
  let ct_ie1 = kem_ct(iepk1, r_ie1) in
  let ss_ie1 = kem_ss(iepk1, r_ie1) in
  let ct_is1 = kem_ct(ispk1, r_is1) in
  let ss_is1 = kem_ss(ispk1, r_is1) in
  let h5v = h4(TAG_F2_S1, h4v, ct_ie1, ct_is1) in
  let ck5 = kdf_ck(ck4, (TAG_F2_S1, ct_ie1, ct_is1), (ss_ie1, ss_is1)) in
  let f2_k1 = derive_k(ck5) in
  let f2_n1 = n_of((TAG_F2_S1, h5v)) in
  let f2_enc1 = aead_enc(f2_k1, f2_n1, (TAG_F2_S1, h5v), DOM_PQS) in
  let f2_enc0 = aead_enc(f2_k0, f2_n0, (TAG_F2_S0, h4v), (ct_ie1, ct_is1, f2_enc1)) in
  let h5p = h3(TAG_F2_S1, h5v, DOM_PQS) in
  let ki2r = kdf_split1(ck5, h5p) in
  let kr2i = kdf_split2(ck5, h5p) in
  event RespFinished(ispk0, ispk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, (pk_dh(re0), f2_enc0));

  (* First transport confirmation authenticates Initiator possession of is1; Responder transport reply has strong FS *)
  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, n_of((TAG_TR_I2R, h5p)), (TAG_TR_I2R, h5p)) in
  event RespConfirmedInit(ispk0, ispk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, aead_enc(kr2i, n_of((TAG_TR_R2I, h5p)), (TAG_TR_R2I, h5p), m_r2i)).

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

query attacker(m_i2r).
query attacker(m_r2i).
query ipk0 : dh_pk, ipk1 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, k1 : key, k2 : key;
  event(InitFinished(ipk0, ipk1, rpk0, rpk1, k1, k2)) ==> event(RespFinished(ipk0, ipk1, rpk0, rpk1, k1, k2)).
query ipk0 : dh_pk, ipk1 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, k1 : key, k2 : key;
  event(RespConfirmedInit(ipk0, ipk1, rpk0, rpk1, k1, k2)) ==> event(InitFinished(ipk0, ipk1, rpk0, rpk1, k1, k2)).

let Initiator(is0 : dh_sk, is1 : kem_sk, rpk0_exp : dh_pk, rpk1_exp : kem_pk) =
  new ie0 : dh_sk;
%s  new ie1 : kem_sk;
%s  new ie20 : dh_sk;
%s  new r_rs1 : kem_rand;
%s  let h0 = h2(DOM_PQS, (pk_dh(ie0), kem_pk_of(ie1))) in
  let ck0 = h2(DOM_CK0, h0) in
  out(c, (pk_dh(ie0), kem_pk_of(ie1)));

  (* F2 *)
  in(c, (repk0 : dh_pk, f2_enc0 : bitstring));
  let h1 = h3(TAG_F2_S0, h0, dpk2bs(repk0)) in
  let ss_f2_0 = dh(ie0, repk0) in
  let ck1 = kdf_ck(ck0, (TAG_F2_S0, repk0), ss_f2_0) in
  let k_f2_0 = derive_k(ck1) in
  let n_f2_0 = n_of((TAG_F2_S0, h1)) in
  let (ct_ie1 : bitstring, f2_enc1 : bitstring) = aead_dec(f2_enc0, k_f2_0, n_f2_0, (TAG_F2_S0, h1)) in
  let ss_f2_1 = kem_dec(ct_ie1, ie1) in
  let h2v = h3(TAG_F2_S1, h1, ct_ie1) in
  let ck2 = kdf_ck(ck1, (TAG_F2_S1, ct_ie1), ss_f2_1) in
  let k_f2_1 = derive_k(ck2) in
  let n_f2_1 = n_of((TAG_F2_S1, h2v)) in
  let (rpk0 : dh_pk, rpk1 : kem_pk) = aead_dec(f2_enc1, k_f2_1, n_f2_1, (TAG_F2_S1, h2v)) in
  if rpk0 = rpk0_exp && rpk1 = rpk1_exp then
  let h3v = h4(TAG_F2_S1, h2v, dpk2bs(rpk0), kpk2bs(rpk1)) in

  (* F3 *)
  let h4v = h3(TAG_F3_S0, h3v, dpk2bs(pk_dh(ie20))) in
  let ss_f3_0 = (dh(ie20, repk0), dh(ie20, rpk0)) in
  let ck3 = kdf_ck(ck2, (TAG_F3_S0, pk_dh(ie20)), ss_f3_0) in
  let k_f3_0 = derive_k(ck3) in
  let n_f3_0 = n_of((TAG_F3_S0, h4v)) in
  let ct_rs1 = kem_ct(rpk1, r_rs1) in
  let ss_f3_1 = kem_ss(rpk1, r_rs1) in
  let h5v = h3(TAG_F3_S1, h4v, ct_rs1) in
  let ck4 = kdf_ck(ck3, (TAG_F3_S1, ct_rs1), ss_f3_1) in
  let k_f3_1 = derive_k(ck4) in
  let n_f3_1 = n_of((TAG_F3_S1, h5v)) in
  let f3_enc1 = aead_enc(k_f3_1, n_f3_1, (TAG_F3_S1, h5v), (pk_dh(is0), kem_pk_of(is1))) in
  let f3_enc0 = aead_enc(k_f3_0, n_f3_0, (TAG_F3_S0, h4v), (ct_rs1, f3_enc1)) in
  let h6v = h4(TAG_F3_S1, h5v, dpk2bs(pk_dh(is0)), kpk2bs(kem_pk_of(is1))) in
  out(c, (pk_dh(ie20), f3_enc0));

  (* F4 *)
  in(c, (re2pk0 : dh_pk, f4_enc0 : bitstring));
  let h7v = h3(TAG_F4_S0, h6v, dpk2bs(re2pk0)) in
  let ss_f4_0 = (dh(ie20, re2pk0), dh(is0, re2pk0)) in
  let ck5 = kdf_ck(ck4, (TAG_F4_S0, re2pk0), ss_f4_0) in
  let k_f4_0 = derive_k(ck5) in
  let n_f4_0 = n_of((TAG_F4_S0, h7v)) in
  let (ct_is1 : bitstring, f4_enc1 : bitstring) = aead_dec(f4_enc0, k_f4_0, n_f4_0, (TAG_F4_S0, h7v)) in
  let ss_f4_1 = kem_dec(ct_is1, is1) in
  let h8v = h3(TAG_F4_S1, h7v, ct_is1) in
  let ck6 = kdf_ck(ck5, (TAG_F4_S1, ct_is1), ss_f4_1) in
  let k_f4_1 = derive_k(ck6) in
  let n_f4_1 = n_of((TAG_F4_S1, h8v)) in
  let p4 = aead_dec(f4_enc1, k_f4_1, n_f4_1, (TAG_F4_S1, h8v)) in
  if p4 = DOM_PQS then
  let h8p = h3(TAG_F4_S1, h8v, DOM_PQS) in
  let ki2r = kdf_split1(ck6, h8p) in
  let kr2i = kdf_split2(ck6, h8p) in
  event InitFinished(pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
  out(c, aead_enc(ki2r, n_of((TAG_TR_I2R, h8p)), (TAG_TR_I2R, h8p), m_i2r)).

let Responder(rs0 : dh_sk, rs1 : kem_sk, ipk0_exp : dh_pk, ipk1_exp : kem_pk) =
  new re0 : dh_sk;
%s  new r_ie1 : kem_rand;
%s  new re20 : dh_sk;
%s  new r_is1 : kem_rand;
%s  in(c, (iepk0 : dh_pk, iepk1 : kem_pk));
  let h0 = h2(DOM_PQS, (iepk0, iepk1)) in
  let ck0 = h2(DOM_CK0, h0) in

  (* F2 *)
  let h1 = h3(TAG_F2_S0, h0, dpk2bs(pk_dh(re0))) in
  let ss_f2_0 = dh(re0, iepk0) in
  let ck1 = kdf_ck(ck0, (TAG_F2_S0, pk_dh(re0)), ss_f2_0) in
  let k_f2_0 = derive_k(ck1) in
  let n_f2_0 = n_of((TAG_F2_S0, h1)) in
  let ct_ie1 = kem_ct(iepk1, r_ie1) in
  let ss_f2_1 = kem_ss(iepk1, r_ie1) in
  let h2v = h3(TAG_F2_S1, h1, ct_ie1) in
  let ck2 = kdf_ck(ck1, (TAG_F2_S1, ct_ie1), ss_f2_1) in
  let k_f2_1 = derive_k(ck2) in
  let n_f2_1 = n_of((TAG_F2_S1, h2v)) in
  let f2_enc1 = aead_enc(k_f2_1, n_f2_1, (TAG_F2_S1, h2v), (pk_dh(rs0), kem_pk_of(rs1))) in
  let f2_enc0 = aead_enc(k_f2_0, n_f2_0, (TAG_F2_S0, h1), (ct_ie1, f2_enc1)) in
  let h3v = h4(TAG_F2_S1, h2v, dpk2bs(pk_dh(rs0)), kpk2bs(kem_pk_of(rs1))) in
  out(c, (pk_dh(re0), f2_enc0));

  (* F3 *)
  in(c, (ie2pk0 : dh_pk, f3_enc0 : bitstring));
  let h4v = h3(TAG_F3_S0, h3v, dpk2bs(ie2pk0)) in
  let ss_f3_0 = (dh(re0, ie2pk0), dh(rs0, ie2pk0)) in
  let ck3 = kdf_ck(ck2, (TAG_F3_S0, ie2pk0), ss_f3_0) in
  let k_f3_0 = derive_k(ck3) in
  let n_f3_0 = n_of((TAG_F3_S0, h4v)) in
  let (ct_rs1 : bitstring, f3_enc1 : bitstring) = aead_dec(f3_enc0, k_f3_0, n_f3_0, (TAG_F3_S0, h4v)) in
  let ss_f3_1 = kem_dec(ct_rs1, rs1) in
  let h5v = h3(TAG_F3_S1, h4v, ct_rs1) in
  let ck4 = kdf_ck(ck3, (TAG_F3_S1, ct_rs1), ss_f3_1) in
  let k_f3_1 = derive_k(ck4) in
  let n_f3_1 = n_of((TAG_F3_S1, h5v)) in
  let (ipk0 : dh_pk, ipk1 : kem_pk) = aead_dec(f3_enc1, k_f3_1, n_f3_1, (TAG_F3_S1, h5v)) in
  if ipk0 = ipk0_exp && ipk1 = ipk1_exp then
  let h6v = h4(TAG_F3_S1, h5v, dpk2bs(ipk0), kpk2bs(ipk1)) in

  (* F4 *)
  let h7v = h3(TAG_F4_S0, h6v, dpk2bs(pk_dh(re20))) in
  let ss_f4_0 = (dh(re20, ie2pk0), dh(re20, ipk0)) in
  let ck5 = kdf_ck(ck4, (TAG_F4_S0, pk_dh(re20)), ss_f4_0) in
  let k_f4_0 = derive_k(ck5) in
  let n_f4_0 = n_of((TAG_F4_S0, h7v)) in
  let ct_is1 = kem_ct(ipk1, r_is1) in
  let ss_f4_1 = kem_ss(ipk1, r_is1) in
  let h8v = h3(TAG_F4_S1, h7v, ct_is1) in
  let ck6 = kdf_ck(ck5, (TAG_F4_S1, ct_is1), ss_f4_1) in
  let k_f4_1 = derive_k(ck6) in
  let n_f4_1 = n_of((TAG_F4_S1, h8v)) in
  let f4_enc1 = aead_enc(k_f4_1, n_f4_1, (TAG_F4_S1, h8v), DOM_PQS) in
  let f4_enc0 = aead_enc(k_f4_0, n_f4_0, (TAG_F4_S0, h7v), (ct_is1, f4_enc1)) in
  let h8p = h3(TAG_F4_S1, h8v, DOM_PQS) in
  let ki2r = kdf_split1(ck6, h8p) in
  let kr2i = kdf_split2(ck6, h8p) in
  event RespFinished(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, (pk_dh(re20), f4_enc0));

  (* First transport confirmation authenticates Initiator possession of static keys; Responder transport reply has strong FS *)
  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, n_of((TAG_TR_I2R, h8p)), (TAG_TR_I2R, h8p)) in
  event RespConfirmedInit(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r, kr2i);
  out(c, aead_enc(kr2i, n_of((TAG_TR_R2I, h8p)), (TAG_TR_R2I, h8p), m_r2i)).

process
  new is0 : dh_sk;
  new is1 : kem_sk;
  new rs0 : dh_sk;
  new rs1 : kem_sk;
  out(c, (pk_dh(is0), kem_pk_of(is1), pk_dh(rs0), kem_pk_of(rs1)));
%s  (Initiator(is0, is1, pk_dh(rs0), kem_pk_of(rs1)) | Responder(rs0, rs1, pk_dh(is0), kem_pk_of(is1)) | (phase 1; out(c, (is0, is1, rs0, rs1))))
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
  (* F1: full 3-stage ephemeral public keys *)
  let h0 = h4(DOM_PQS, dpk2bs(pk_dh(ie0)), kpk2bs(kem_pk_of(ie1)), kpk2bs(kem_pk_of(ie2))) in
  let ck0 = h2(DOM_CK0, h0) in
  out(c, (pk_dh(ie0), kem_pk_of(ie1), kem_pk_of(ie2)));

  (* F2 *)
  in(c, (repk0 : dh_pk, f2_enc0 : bitstring));
  let h1 = h3(TAG_F2_S0, h0, dpk2bs(repk0)) in
  let ss_f2_0 = dh(ie0, repk0) in
  let ck1 = kdf_ck(ck0, (TAG_F2_S0, repk0), ss_f2_0) in
  let k_f2_0 = derive_k(ck1) in
  let n_f2_0 = n_of((TAG_F2_S0, h1)) in
  let (ct_ie1 : bitstring, f2_env1 : bitstring) = aead_dec(f2_enc0, k_f2_0, n_f2_0, (TAG_F2_S0, h1)) in
  let ss_f2_1 = kem_dec(ct_ie1, ie1) in
  let h2a = h3(TAG_F2_S1, h1, ct_ie1) in
  let ck2a = kdf_ck(ck1, (TAG_F2_S1, ct_ie1), ss_f2_1) in
  let k_f2_1 = derive_k(ck2a) in
  let n_f2_1 = n_of((TAG_F2_S1, h2a)) in
  let (ct_ie2 : bitstring, f2_enc2 : bitstring) = aead_dec(f2_env1, k_f2_1, n_f2_1, (TAG_F2_S1, h2a)) in
  let ss_f2_2 = kem_dec(ct_ie2, ie2) in
  let h2b = h3(TAG_F2_S2, h2a, ct_ie2) in
  let ck2b = kdf_ck(ck2a, (TAG_F2_S2, ct_ie2), ss_f2_2) in
  let k_f2_2 = derive_k(ck2b) in
  let n_f2_2 = n_of((TAG_F2_S2, h2b)) in
  let (rpk0 : dh_pk, rpk1 : kem_pk, rpk2 : kem_pk) = aead_dec(f2_enc2, k_f2_2, n_f2_2, (TAG_F2_S2, h2b)) in
  if rpk0 = rpk0_exp && rpk1 = rpk1_exp && rpk2 = rpk2_exp then
  let h3v = h4(TAG_F2_S2, h2b, (rpk0, rpk1), kpk2bs(rpk2)) in

  (* F3 *)
  let h4v = h3(TAG_F3_S0, h3v, dpk2bs(pk_dh(ie20))) in
  let ss_f3_0 = (dh(ie20, repk0), dh(ie20, rpk0)) in
  let ck3 = kdf_ck(ck2b, (TAG_F3_S0, pk_dh(ie20)), ss_f3_0) in
  let k_f3_0 = derive_k(ck3) in
  let n_f3_0 = n_of((TAG_F3_S0, h4v)) in
  let ct_rs1 = kem_ct(rpk1, r_rs1) in
  let ss_f3_1 = kem_ss(rpk1, r_rs1) in
  let h5a = h3(TAG_F3_S1, h4v, ct_rs1) in
  let ck4a = kdf_ck(ck3, (TAG_F3_S1, ct_rs1), ss_f3_1) in
  let k_f3_1 = derive_k(ck4a) in
  let n_f3_1 = n_of((TAG_F3_S1, h5a)) in
  let ct_rs2 = kem_ct(rpk2, r_rs2) in
  let ss_f3_2 = kem_ss(rpk2, r_rs2) in
  let h5b = h3(TAG_F3_S2, h5a, ct_rs2) in
  let ck4b = kdf_ck(ck4a, (TAG_F3_S2, ct_rs2), ss_f3_2) in
  let k_f3_2 = derive_k(ck4b) in
  let n_f3_2 = n_of((TAG_F3_S2, h5b)) in
  let f3_enc2 = aead_enc(k_f3_2, n_f3_2, (TAG_F3_S2, h5b), (pk_dh(is0), kem_pk_of(is1), kem_pk_of(is2))) in
  let f3_env1 = aead_enc(k_f3_1, n_f3_1, (TAG_F3_S1, h5a), (ct_rs2, f3_enc2)) in
  let f3_enc0 = aead_enc(k_f3_0, n_f3_0, (TAG_F3_S0, h4v), (ct_rs1, f3_env1)) in
  let h6v = h4(TAG_F3_S2, h5b, (pk_dh(is0), kem_pk_of(is1)), kpk2bs(kem_pk_of(is2))) in
  out(c, (pk_dh(ie20), f3_enc0));

  (* F4 *)
  in(c, (re2pk0 : dh_pk, f4_enc0 : bitstring));
  let h7v = h3(TAG_F4_S0, h6v, dpk2bs(re2pk0)) in
  let ss_f4_0 = (dh(ie20, re2pk0), dh(is0, re2pk0)) in
  let ck5 = kdf_ck(ck4b, (TAG_F4_S0, re2pk0), ss_f4_0) in
  let k_f4_0 = derive_k(ck5) in
  let n_f4_0 = n_of((TAG_F4_S0, h7v)) in
  let (ct_is1 : bitstring, f4_env1 : bitstring) = aead_dec(f4_enc0, k_f4_0, n_f4_0, (TAG_F4_S0, h7v)) in
  let ss_f4_1 = kem_dec(ct_is1, is1) in
  let h8a = h3(TAG_F4_S1, h7v, ct_is1) in
  let ck6a = kdf_ck(ck5, (TAG_F4_S1, ct_is1), ss_f4_1) in
  let k_f4_1 = derive_k(ck6a) in
  let n_f4_1 = n_of((TAG_F4_S1, h8a)) in
  let (ct_is2 : bitstring, f4_enc2 : bitstring) = aead_dec(f4_env1, k_f4_1, n_f4_1, (TAG_F4_S1, h8a)) in
  let ss_f4_2 = kem_dec(ct_is2, is2) in
  let h8b = h3(TAG_F4_S2, h8a, ct_is2) in
  let ck6b = kdf_ck(ck6a, (TAG_F4_S2, ct_is2), ss_f4_2) in
  let k_f4_2 = derive_k(ck6b) in
  let n_f4_2 = n_of((TAG_F4_S2, h8b)) in
  let p4 = aead_dec(f4_enc2, k_f4_2, n_f4_2, (TAG_F4_S2, h8b)) in
  if p4 = DOM_PQS then
  let h8p = h3(TAG_F4_S2, h8b, DOM_PQS) in
  let ki2r = kdf_split1(ck6b, h8p) in
  let kr2i = kdf_split2(ck6b, h8p) in
  event InitFinished(pk_dh(is0), kem_pk_of(is1), kem_pk_of(is2), rpk0, rpk1, rpk2, ki2r, kr2i);
  out(c, aead_enc(ki2r, n_of((TAG_TR_I2R, h8p)), (TAG_TR_I2R, h8p), m_i2r)).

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
  let h0 = h4(DOM_PQS, dpk2bs(iepk0), kpk2bs(iepk1), kpk2bs(iepk2)) in
  let ck0 = h2(DOM_CK0, h0) in

  (* F2 *)
  let h1 = h3(TAG_F2_S0, h0, dpk2bs(pk_dh(re0))) in
  let ss_f2_0 = dh(re0, iepk0) in
  let ck1 = kdf_ck(ck0, (TAG_F2_S0, pk_dh(re0)), ss_f2_0) in
  let k_f2_0 = derive_k(ck1) in
  let n_f2_0 = n_of((TAG_F2_S0, h1)) in
  let ct_ie1 = kem_ct(iepk1, r_ie1) in
  let ss_f2_1 = kem_ss(iepk1, r_ie1) in
  let h2a = h3(TAG_F2_S1, h1, ct_ie1) in
  let ck2a = kdf_ck(ck1, (TAG_F2_S1, ct_ie1), ss_f2_1) in
  let k_f2_1 = derive_k(ck2a) in
  let n_f2_1 = n_of((TAG_F2_S1, h2a)) in
  let ct_ie2 = kem_ct(iepk2, r_ie2) in
  let ss_f2_2 = kem_ss(iepk2, r_ie2) in
  let h2b = h3(TAG_F2_S2, h2a, ct_ie2) in
  let ck2b = kdf_ck(ck2a, (TAG_F2_S2, ct_ie2), ss_f2_2) in
  let k_f2_2 = derive_k(ck2b) in
  let n_f2_2 = n_of((TAG_F2_S2, h2b)) in
  let f2_enc2 = aead_enc(k_f2_2, n_f2_2, (TAG_F2_S2, h2b), (pk_dh(rs0), kem_pk_of(rs1), kem_pk_of(rs2))) in
  let f2_env1 = aead_enc(k_f2_1, n_f2_1, (TAG_F2_S1, h2a), (ct_ie2, f2_enc2)) in
  let f2_enc0 = aead_enc(k_f2_0, n_f2_0, (TAG_F2_S0, h1), (ct_ie1, f2_env1)) in
  let h3v = h4(TAG_F2_S2, h2b, (pk_dh(rs0), kem_pk_of(rs1)), kpk2bs(kem_pk_of(rs2))) in
  out(c, (pk_dh(re0), f2_enc0));

  (* F3 *)
  in(c, (ie2pk0 : dh_pk, f3_enc0 : bitstring));
  let h4v = h3(TAG_F3_S0, h3v, dpk2bs(ie2pk0)) in
  let ss_f3_0 = (dh(re0, ie2pk0), dh(rs0, ie2pk0)) in
  let ck3 = kdf_ck(ck2b, (TAG_F3_S0, ie2pk0), ss_f3_0) in
  let k_f3_0 = derive_k(ck3) in
  let n_f3_0 = n_of((TAG_F3_S0, h4v)) in
  let (ct_rs1 : bitstring, f3_env1 : bitstring) = aead_dec(f3_enc0, k_f3_0, n_f3_0, (TAG_F3_S0, h4v)) in
  let ss_f3_1 = kem_dec(ct_rs1, rs1) in
  let h5a = h3(TAG_F3_S1, h4v, ct_rs1) in
  let ck4a = kdf_ck(ck3, (TAG_F3_S1, ct_rs1), ss_f3_1) in
  let k_f3_1 = derive_k(ck4a) in
  let n_f3_1 = n_of((TAG_F3_S1, h5a)) in
  let (ct_rs2 : bitstring, f3_enc2 : bitstring) = aead_dec(f3_env1, k_f3_1, n_f3_1, (TAG_F3_S1, h5a)) in
  let ss_f3_2 = kem_dec(ct_rs2, rs2) in
  let h5b = h3(TAG_F3_S2, h5a, ct_rs2) in
  let ck4b = kdf_ck(ck4a, (TAG_F3_S2, ct_rs2), ss_f3_2) in
  let k_f3_2 = derive_k(ck4b) in
  let n_f3_2 = n_of((TAG_F3_S2, h5b)) in
  let (ipk0 : dh_pk, ipk1 : kem_pk, ipk2 : kem_pk) = aead_dec(f3_enc2, k_f3_2, n_f3_2, (TAG_F3_S2, h5b)) in
  if ipk0 = ipk0_exp && ipk1 = ipk1_exp && ipk2 = ipk2_exp then
  let h6v = h4(TAG_F3_S2, h5b, (ipk0, ipk1), kpk2bs(ipk2)) in

  (* F4 *)
  let h7v = h3(TAG_F4_S0, h6v, dpk2bs(pk_dh(re20))) in
  let ss_f4_0 = (dh(re20, ie2pk0), dh(re20, ipk0)) in
  let ck5 = kdf_ck(ck4b, (TAG_F4_S0, pk_dh(re20)), ss_f4_0) in
  let k_f4_0 = derive_k(ck5) in
  let n_f4_0 = n_of((TAG_F4_S0, h7v)) in
  let ct_is1 = kem_ct(ipk1, r_is1) in
  let ss_f4_1 = kem_ss(ipk1, r_is1) in
  let h8a = h3(TAG_F4_S1, h7v, ct_is1) in
  let ck6a = kdf_ck(ck5, (TAG_F4_S1, ct_is1), ss_f4_1) in
  let k_f4_1 = derive_k(ck6a) in
  let n_f4_1 = n_of((TAG_F4_S1, h8a)) in
  let ct_is2 = kem_ct(ipk2, r_is2) in
  let ss_f4_2 = kem_ss(ipk2, r_is2) in
  let h8b = h3(TAG_F4_S2, h8a, ct_is2) in
  let ck6b = kdf_ck(ck6a, (TAG_F4_S2, ct_is2), ss_f4_2) in
  let k_f4_2 = derive_k(ck6b) in
  let n_f4_2 = n_of((TAG_F4_S2, h8b)) in
  let f4_enc2 = aead_enc(k_f4_2, n_f4_2, (TAG_F4_S2, h8b), DOM_PQS) in
  let f4_env1 = aead_enc(k_f4_1, n_f4_1, (TAG_F4_S1, h8a), (ct_is2, f4_enc2)) in
  let f4_enc0 = aead_enc(k_f4_0, n_f4_0, (TAG_F4_S0, h7v), (ct_is1, f4_env1)) in
  let h8p = h3(TAG_F4_S2, h8b, DOM_PQS) in
  let ki2r = kdf_split1(ck6b, h8p) in
  let kr2i = kdf_split2(ck6b, h8p) in
  event RespFinished(ipk0, ipk1, ipk2, pk_dh(rs0), kem_pk_of(rs1), kem_pk_of(rs2), ki2r, kr2i);
  out(c, (pk_dh(re20), f4_enc0));

  in(c, ct_i2r : bitstring);
  let pt_i2r = aead_dec(ct_i2r, ki2r, n_of((TAG_TR_I2R, h8p)), (TAG_TR_I2R, h8p)) in
  event RespConfirmedInit(ipk0, ipk1, ipk2, pk_dh(rs0), kem_pk_of(rs1), kem_pk_of(rs2), ki2r, kr2i);
  out(c, aead_enc(kr2i, n_of((TAG_TR_R2I, h8p)), (TAG_TR_R2I, h8p), m_r2i)).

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

func emitCascadeCIK(name string, leakStage0 bool) ProVerifArtifact {
	var leakStatic, leakInitEph0, leakRespEph0 string
	if leakStage0 {
		leakStatic = "  out(c, (is0, rs0));\n"
		leakInitEph0 = "  out(c, ie0);\n"
		leakRespEph0 = "  out(c, re0);\n"
	}
	body := fmt.Sprintf(pvCascadeCIKTemplate, pvHeader, leakInitEph0, leakRespEph0, leakStatic)
	return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 4}
}

func emitCascadeCXX(name string, leakStage0, leakStage1 bool) ProVerifArtifact {
	var leakStatic, leakIE0, leakIE1, leakIE20, leakRE0, leakRE20, leakRIE1, leakRRS1, leakRIS1 string
	if leakStage0 {
		leakStatic += "  out(c, (is0, rs0));\n"
		leakIE0 = "  out(c, ie0);\n"
		leakIE20 = "  out(c, ie20);\n"
		leakRE0 = "  out(c, re0);\n"
		leakRE20 = "  out(c, re20);\n"
	}
	if leakStage1 {
		leakStatic += "  out(c, (is1, rs1));\n"
		leakIE1 = "  out(c, ie1);\n"
		leakRIE1 = "  out(c, r_ie1);\n"
		leakRRS1 = "  out(c, r_rs1);\n"
		leakRIS1 = "  out(c, r_is1);\n"
	}
	body := fmt.Sprintf(pvCascadeCXXTemplate, pvHeader, leakIE0, leakIE1, leakIE20, leakRRS1, leakRE0, leakRIE1, leakRE20, leakRIS1, leakStatic)
	return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 4}
}

func emitCascadeCXX3Stage(name string) ProVerifArtifact {
	body := fmt.Sprintf(pvCascadeCXX3StageTemplate, pvHeader)
	return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 4}
}

func emitCascadePCS2Epoch(name string) ProVerifArtifact {
	body := fmt.Sprintf(pvCascadePCS2EpochTemplate, pvHeader)
	return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 3}
}
