package emit

import "fmt"

const pvSealBox2StageTemplate = `%s
free payload : bitstring [private].
free aad : bitstring.

query attacker(payload).

let Sender(pk0 : dh_pk, pk1 : kem_pk) =
  new e0 : dh_sk;
%s  let epk0 = pk_dh(e0) in
  let pkh = h2(DOM_H0, (pk0, pk1)) in
  let h0 = h4(DOM_H0, pkh, dpk2bs(epk0), aad) in
  let ck0 = h2(DOM_CK0, h0) in
  let ss0 = dh(e0, pk0) in
  let ck1 = kdf_ck(ck0, h0, ss0) in
  let k0 = kdf_k(ck0, h0, ss0) in
  let n0 = kdf_n(ck0, h0, ss0) in
  new r1 : kem_rand;
%s  let ct1 = kem_ct(pk1, r1) in
  let ss1 = kem_ss(pk1, r1) in
  let enc0 = aead_enc(k0, n0, h0, ct1) in
  let h1 = h3(DOM_HI, h0, ct1) in
  let k1 = kdf_k(ck1, h1, ss1) in
  let n1 = kdf_n(ck1, h1, ss1) in
  let dem = aead_enc(k1, n1, h1, payload) in
  out(c, (epk0, enc0, dem)).

let Recipient(sk0 : dh_sk, sk1 : kem_sk) =
  in(c, (epk0 : dh_pk, enc0 : bitstring, dem : bitstring));
  let pkh = h2(DOM_H0, (pk_dh(sk0), kem_pk_of(sk1))) in
  let h0 = h4(DOM_H0, pkh, dpk2bs(epk0), aad) in
  let ck0 = h2(DOM_CK0, h0) in
  let ss0 = dh(sk0, epk0) in
  let ck1 = kdf_ck(ck0, h0, ss0) in
  let k0 = kdf_k(ck0, h0, ss0) in
  let n0 = kdf_n(ck0, h0, ss0) in
  let ct1 = aead_dec(enc0, k0, n0, h0) in
  let ss1 = kem_dec(ct1, sk1) in
  let h1 = h3(DOM_HI, h0, ct1) in
  let k1 = kdf_k(ck1, h1, ss1) in
  let n1 = kdf_n(ck1, h1, ss1) in
  let pt = aead_dec(dem, k1, n1, h1) in
  0.

process
  new r_sk0 : dh_sk;
  new r_sk1 : kem_sk;
  out(c, (pk_dh(r_sk0), kem_pk_of(r_sk1)));
%s  ((!Sender(pk_dh(r_sk0), kem_pk_of(r_sk1))) | (!Recipient(r_sk0, r_sk1)))
`

const pvSealBox3StageTemplate = `%s
free payload : bitstring [private].
free aad : bitstring.

query attacker(payload).

let Sender(pk0 : dh_pk, pk1 : kem_pk, pk2 : kem_pk) =
  new e0 : dh_sk;
  out(c, e0);
  let epk0 = pk_dh(e0) in
  let pkh = h3(DOM_H0, (pk0, pk1), kpk2bs(pk2)) in
  let h0 = h4(DOM_H0, pkh, dpk2bs(epk0), aad) in
  let ck0 = h2(DOM_CK0, h0) in
  let ss0 = dh(e0, pk0) in
  let ck1 = kdf_ck(ck0, h0, ss0) in
  let k0 = kdf_k(ck0, h0, ss0) in
  let n0 = kdf_n(ck0, h0, ss0) in
  new r1 : kem_rand;
  out(c, r1);
  let ct1 = kem_ct(pk1, r1) in
  let ss1 = kem_ss(pk1, r1) in
  let h1 = h3(DOM_HI, h0, ct1) in
  let ck2 = kdf_ck(ck1, h1, ss1) in
  let k1 = kdf_k(ck1, h1, ss1) in
  let n1 = kdf_n(ck1, h1, ss1) in
  new r2 : kem_rand;
  let ct2 = kem_ct(pk2, r2) in
  let ss2 = kem_ss(pk2, r2) in
  let enc1 = aead_enc(k1, n1, h1, ct2) in
  let enc0 = aead_enc(k0, n0, h0, (ct1, enc1)) in
  let h2v = h3(DOM_HI, h1, ct2) in
  let k2 = kdf_k(ck2, h2v, ss2) in
  let n2 = kdf_n(ck2, h2v, ss2) in
  let dem = aead_enc(k2, n2, h2v, payload) in
  out(c, (epk0, enc0, dem)).

let Recipient(sk0 : dh_sk, sk1 : kem_sk, sk2 : kem_sk) =
  in(c, (epk0 : dh_pk, enc0 : bitstring, dem : bitstring));
  let pkh = h3(DOM_H0, (pk_dh(sk0), kem_pk_of(sk1)), kpk2bs(kem_pk_of(sk2))) in
  let h0 = h4(DOM_H0, pkh, dpk2bs(epk0), aad) in
  let ck0 = h2(DOM_CK0, h0) in
  let ss0 = dh(sk0, epk0) in
  let ck1 = kdf_ck(ck0, h0, ss0) in
  let k0 = kdf_k(ck0, h0, ss0) in
  let n0 = kdf_n(ck0, h0, ss0) in
  let (ct1 : bitstring, enc1 : bitstring) = aead_dec(enc0, k0, n0, h0) in
  let ss1 = kem_dec(ct1, sk1) in
  let h1 = h3(DOM_HI, h0, ct1) in
  let ck2 = kdf_ck(ck1, h1, ss1) in
  let k1 = kdf_k(ck1, h1, ss1) in
  let n1 = kdf_n(ck1, h1, ss1) in
  let ct2 = aead_dec(enc1, k1, n1, h1) in
  let ss2 = kem_dec(ct2, sk2) in
  let h2v = h3(DOM_HI, h1, ct2) in
  let k2 = kdf_k(ck2, h2v, ss2) in
  let n2 = kdf_n(ck2, h2v, ss2) in
  let pt = aead_dec(dem, k2, n2, h2v) in
  0.

process
  new r_sk0 : dh_sk;
  new r_sk1 : kem_sk;
  new r_sk2 : kem_sk;
  out(c, (pk_dh(r_sk0), kem_pk_of(r_sk1), kem_pk_of(r_sk2)));
  (* Both Stage 0 classical (static+ephemeral) AND Stage 1 PQ (static+ephemeral) are compromised; Stage 2 Cat. 5 PQ remains honest *)
  out(c, r_sk0);
  out(c, r_sk1);
  ((!Sender(pk_dh(r_sk0), kem_pk_of(r_sk1), kem_pk_of(r_sk2))) | (!Recipient(r_sk0, r_sk1, r_sk2)))
`

const pvAuthBox2StageTemplate = `%s
free payload : bitstring [private].
free aad : bitstring.

event SenderSent(sig_pk, bitstring, bitstring).
event RecipientAccepted(sig_pk, bitstring, bitstring).

query attacker(payload).
query vk : sig_pk, pkh : bitstring, m : bitstring;
  event(RecipientAccepted(vk, pkh, m)) ==> event(SenderSent(vk, pkh, m)).

let Sender(s_sk : sig_sk, pk0 : dh_pk, pk1 : kem_pk) =
  new e0 : dh_sk;
%s  let epk0 = pk_dh(e0) in
  let pkh = h2(DOM_H0, (pk0, pk1)) in
  let h0 = h4(DOM_H0, pkh, (epk0, spk(s_sk)), aad) in
  let ck0 = h2(DOM_CK0, h0) in
  let ss0 = dh(e0, pk0) in
  let ck1 = kdf_ck(ck0, h0, ss0) in
  let k0 = kdf_k(ck0, h0, ss0) in
  let n0 = kdf_n(ck0, h0, ss0) in
  new r1 : kem_rand;
  let ct1 = kem_ct(pk1, r1) in
  let ss1 = kem_ss(pk1, r1) in
  let enc0 = aead_enc(k0, n0, h0, ct1) in
  let h1 = h3(DOM_HI, h0, ct1) in
  let k1 = kdf_k(ck1, h1, ss1) in
  let n1 = kdf_n(ck1, h1, ss1) in
  event SenderSent(spk(s_sk), pkh, payload);
  let sig = sign(h4(DOM_SIG, h1, pkh, (spk(s_sk), payload)), s_sk) in
  let dem = aead_enc(k1, n1, h1, (sig, payload)) in
  out(c, (epk0, enc0, dem)).

let Recipient(s_vk : sig_pk, sk0 : dh_sk, sk1 : kem_sk) =
  in(c, (epk0 : dh_pk, enc0 : bitstring, dem : bitstring));
  let pkh = h2(DOM_H0, (pk_dh(sk0), kem_pk_of(sk1))) in
  let h0 = h4(DOM_H0, pkh, (epk0, s_vk), aad) in
  let ck0 = h2(DOM_CK0, h0) in
  let ss0 = dh(sk0, epk0) in
  let ck1 = kdf_ck(ck0, h0, ss0) in
  let k0 = kdf_k(ck0, h0, ss0) in
  let n0 = kdf_n(ck0, h0, ss0) in
  let ct1 = aead_dec(enc0, k0, n0, h0) in
  let ss1 = kem_dec(ct1, sk1) in
  let h1 = h3(DOM_HI, h0, ct1) in
  let k1 = kdf_k(ck1, h1, ss1) in
  let n1 = kdf_n(ck1, h1, ss1) in
  let (sig : bitstring, pt : bitstring) = aead_dec(dem, k1, n1, h1) in
  if verify(sig, h4(DOM_SIG, h1, pkh, (s_vk, pt)), s_vk) = true then
  event RecipientAccepted(s_vk, pkh, pt).

process
  new s_sk : sig_sk;
  new r_sk0 : dh_sk;
  new r_sk1 : kem_sk;
  out(c, (spk(s_sk), pk_dh(r_sk0), kem_pk_of(r_sk1)));
%s  ((!Sender(s_sk, pk_dh(r_sk0), kem_pk_of(r_sk1))) | (!Recipient(spk(s_sk), r_sk0, r_sk1)))
`

const pvAuthBox3StageTemplate = `%s
free payload : bitstring [private].
free aad : bitstring.

event SenderSent(sig_pk, bitstring, bitstring).
event RecipientAccepted(sig_pk, bitstring, bitstring).

query attacker(payload).
query vk : sig_pk, pkh : bitstring, m : bitstring;
  event(RecipientAccepted(vk, pkh, m)) ==> event(SenderSent(vk, pkh, m)).

let Sender(s_sk : sig_sk, pk0 : dh_pk, pk1 : kem_pk, pk2 : kem_pk) =
  new e0 : dh_sk;
  out(c, e0);
  let epk0 = pk_dh(e0) in
  let pkh = h3(DOM_H0, (pk0, pk1), kpk2bs(pk2)) in
  let h0 = h4(DOM_H0, pkh, (epk0, spk(s_sk)), aad) in
  let ck0 = h2(DOM_CK0, h0) in
  let ss0 = dh(e0, pk0) in
  let ck1 = kdf_ck(ck0, h0, ss0) in
  let k0 = kdf_k(ck0, h0, ss0) in
  let n0 = kdf_n(ck0, h0, ss0) in
  new r1 : kem_rand;
  out(c, r1);
  let ct1 = kem_ct(pk1, r1) in
  let ss1 = kem_ss(pk1, r1) in
  let h1 = h3(DOM_HI, h0, ct1) in
  let ck2 = kdf_ck(ck1, h1, ss1) in
  let k1 = kdf_k(ck1, h1, ss1) in
  let n1 = kdf_n(ck1, h1, ss1) in
  new r2 : kem_rand;
  let ct2 = kem_ct(pk2, r2) in
  let ss2 = kem_ss(pk2, r2) in
  let enc1 = aead_enc(k1, n1, h1, ct2) in
  let enc0 = aead_enc(k0, n0, h0, (ct1, enc1)) in
  let h2v = h3(DOM_HI, h1, ct2) in
  let k2 = kdf_k(ck2, h2v, ss2) in
  let n2 = kdf_n(ck2, h2v, ss2) in
  event SenderSent(spk(s_sk), pkh, payload);
  let sig = sign(h4(DOM_SIG, h2v, pkh, (spk(s_sk), payload)), s_sk) in
  let dem = aead_enc(k2, n2, h2v, (sig, payload)) in
  out(c, (epk0, enc0, dem)).

let Recipient(s_vk : sig_pk, sk0 : dh_sk, sk1 : kem_sk, sk2 : kem_sk) =
  in(c, (epk0 : dh_pk, enc0 : bitstring, dem : bitstring));
  let pkh = h3(DOM_H0, (pk_dh(sk0), kem_pk_of(sk1)), kpk2bs(kem_pk_of(sk2))) in
  let h0 = h4(DOM_H0, pkh, (epk0, s_vk), aad) in
  let ck0 = h2(DOM_CK0, h0) in
  let ss0 = dh(sk0, epk0) in
  let ck1 = kdf_ck(ck0, h0, ss0) in
  let k0 = kdf_k(ck0, h0, ss0) in
  let n0 = kdf_n(ck0, h0, ss0) in
  let (ct1 : bitstring, enc1 : bitstring) = aead_dec(enc0, k0, n0, h0) in
  let ss1 = kem_dec(ct1, sk1) in
  let h1 = h3(DOM_HI, h0, ct1) in
  let ck2 = kdf_ck(ck1, h1, ss1) in
  let k1 = kdf_k(ck1, h1, ss1) in
  let n1 = kdf_n(ck1, h1, ss1) in
  let ct2 = aead_dec(enc1, k1, n1, h1) in
  let ss2 = kem_dec(ct2, sk2) in
  let h2v = h3(DOM_HI, h1, ct2) in
  let k2 = kdf_k(ck2, h2v, ss2) in
  let n2 = kdf_n(ck2, h2v, ss2) in
  let (sig : bitstring, pt : bitstring) = aead_dec(dem, k2, n2, h2v) in
  if verify(sig, h4(DOM_SIG, h2v, pkh, (s_vk, pt)), s_vk) = true then
  event RecipientAccepted(s_vk, pkh, pt).

process
  new s_sk : sig_sk;
  new r_sk0 : dh_sk;
  new r_sk1 : kem_sk;
  new r_sk2 : kem_sk;
  out(c, (spk(s_sk), pk_dh(r_sk0), kem_pk_of(r_sk1), kem_pk_of(r_sk2)));
  out(c, r_sk0);
  out(c, r_sk1);
  ((!Sender(s_sk, pk_dh(r_sk0), kem_pk_of(r_sk1), kem_pk_of(r_sk2))) | (!Recipient(spk(s_sk), r_sk0, r_sk1, r_sk2)))
`

const pvPSK2StageTemplate = `%s
free done_ch : channel [private].
free payload : bitstring [private].
free psk : bitstring [private].
free pskID : bitstring.
free aad : bitstring.

event PSKSenderSent(bitstring, bitstring).
event PSKRecipientStage0Passed(bitstring).
event PSKRecipientAccepted(bitstring, bitstring).

query attacker(payload).
query event(PSKRecipientStage0Passed(pskID)) ==> event(PSKSenderSent(pskID, payload)).
query m : bitstring; event(PSKRecipientAccepted(pskID, m)) ==> event(PSKSenderSent(pskID, m)).

let Sender(pk0 : dh_pk, pk1 : kem_pk) =
  new e0 : dh_sk;
%s  let epk0 = pk_dh(e0) in
  let pkh = h2(DOM_H0, (pk0, pk1)) in
  let h0 = h4(DOM_H0, pkh, (epk0, pskID), aad) in
  let ck0 = h4(DOM_PSK, h0, psk, pskID) in
  let ss0 = dh(e0, pk0) in
  let ck1 = kdf_ck(ck0, h0, ss0) in
  let k0 = kdf_k(ck0, h0, ss0) in
  let n0 = kdf_n(ck0, h0, ss0) in
  new r1 : kem_rand;
  let ct1 = kem_ct(pk1, r1) in
  let ss1 = kem_ss(pk1, r1) in
  let enc0 = aead_enc(k0, n0, h0, ct1) in
  let h1 = h3(DOM_HI, h0, ct1) in
  let ck2 = kdf_ck(ck1, h1, ss1) in
  let kf = kdf_k(ck2, h1, (psk, pskID)) in
  let nf = kdf_n(ck2, h1, (psk, pskID)) in
  event PSKSenderSent(pskID, payload);
  let dem = aead_enc(kf, nf, h1, payload) in
  out(c, (epk0, enc0, dem)).

let Recipient(sk0 : dh_sk, sk1 : kem_sk) =
  in(c, (epk0 : dh_pk, enc0 : bitstring, dem : bitstring));
  let pkh = h2(DOM_H0, (pk_dh(sk0), kem_pk_of(sk1))) in
  let h0 = h4(DOM_H0, pkh, (epk0, pskID), aad) in
  let ck0 = h4(DOM_PSK, h0, psk, pskID) in
  let ss0 = dh(sk0, epk0) in
  let ck1 = kdf_ck(ck0, h0, ss0) in
  let k0 = kdf_k(ck0, h0, ss0) in
  let n0 = kdf_n(ck0, h0, ss0) in
  let ct1 = aead_dec(enc0, k0, n0, h0) in
  event PSKRecipientStage0Passed(pskID);
  let ss1 = kem_dec(ct1, sk1) in
  let h1 = h3(DOM_HI, h0, ct1) in
  let ck2 = kdf_ck(ck1, h1, ss1) in
  let kf = kdf_k(ck2, h1, (psk, pskID)) in
  let nf = kdf_n(ck2, h1, (psk, pskID)) in
  let pt = aead_dec(dem, kf, nf, h1) in
  event PSKRecipientAccepted(pskID, pt);
  out(done_ch, DOM_PSK).

process
  new r_sk0 : dh_sk;
  new r_sk1 : kem_sk;
  out(c, (pk_dh(r_sk0), kem_pk_of(r_sk1)));
%s  ((!Sender(pk_dh(r_sk0), kem_pk_of(r_sk1))) | Recipient(r_sk0, r_sk1) | (in(done_ch, done : bitstring); phase 1; out(c, psk)))
`

func emitSealBox2Stage(name string, leakStage0, leakStage1 bool) ProVerifArtifact {
	var leakStatic, leakEph0, leakEph1 string
	if leakStage0 {
		leakStatic += "  out(c, r_sk0);\n"
		leakEph0 = "  out(c, e0);\n"
	}
	if leakStage1 {
		leakStatic += "  out(c, r_sk1);\n"
		leakEph1 = "  out(c, r1);\n"
	}
	body := fmt.Sprintf(pvSealBox2StageTemplate, pvHeader, leakEph0, leakEph1, leakStatic)
	return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 1}
}

func emitSealBox3Stage(name string) ProVerifArtifact {
	body := fmt.Sprintf(pvSealBox3StageTemplate, pvHeader)
	return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 1}
}

func emitAuthBox2Stage(name string, leakStage0 bool) ProVerifArtifact {
	var leakStatic, leakEph0 string
	if leakStage0 {
		leakStatic = "  out(c, r_sk0);\n"
		leakEph0 = "  out(c, e0);\n"
	}
	body := fmt.Sprintf(pvAuthBox2StageTemplate, pvHeader, leakEph0, leakStatic)
	return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 2}
}

func emitAuthBox3Stage(name string) ProVerifArtifact {
	body := fmt.Sprintf(pvAuthBox3StageTemplate, pvHeader)
	return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 2}
}

func emitPSK2Stage(name string, leakStage0 bool) ProVerifArtifact {
	var leakStatic, leakEph0 string
	if leakStage0 {
		leakStatic = "  out(c, r_sk0);\n"
		leakEph0 = "  out(c, e0);\n"
	}
	body := fmt.Sprintf(pvPSK2StageTemplate, pvHeader, leakEph0, leakStatic)
	return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 3}
}
