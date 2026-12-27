package emit

import (
	"fmt"
	"strings"
)

const pvHybridKEMTemplate = `%s
free payload : bitstring [private].
free aad : bitstring.

(* Domain constants encoded from spec/protocol/hybrid_kem.yml *)
__CONST_DECL__

event HybridKEMSent(bitstring, dh_pk, kem_pk, bitstring).
event HybridKEMAccepted(bitstring, dh_pk, kem_pk, bitstring).

query attacker(payload).
query sid : bitstring, pk0 : dh_pk, pk1 : kem_pk;
  event(HybridKEMAccepted(sid, pk0, pk1, payload)) ==> event(HybridKEMSent(sid, pk0, pk1, payload)).

let Sender(pk0 : dh_pk, pk1 : kem_pk) =
  new e0 : dh_sk;
%s  new r1 : kem_rand;
%s  let epk0 = pk_dh(e0) in
  let ct1 = kem_ct(pk1, r1) in
  let ss0 = %s in
  let ss1 = %s in
  let ss = h4(__DOM_HYBRID_KEM__, __SUITE_HYBRID__, (ss1, ss0), (ct1, epk0, pk0, pk1)) in
  let k = derive_k(ss) in
  let n = n_of((__SUITE_HYBRID__, epk0, ct1)) in
  event HybridKEMSent(__SUITE_HYBRID__, pk0, pk1, payload);
  out(c, (epk0, ct1, aead_enc(k, n, (__SUITE_HYBRID__, aad), payload))).

let Recipient(sk0 : dh_sk, sk1 : kem_sk) =
  in(c, (epk0 : dh_pk, ct1 : bitstring, body : bitstring));
  let pk0 = pk_dh(sk0) in
  let pk1 = kem_pk_of(sk1) in
  let ss0 = %s in
  let ss1 = %s in
  let ss = h4(__DOM_HYBRID_KEM__, __SUITE_HYBRID__, (ss1, ss0), (ct1, epk0, pk0, pk1)) in
  let k = derive_k(ss) in
  let n = n_of((__SUITE_HYBRID__, epk0, ct1)) in
  let pt = aead_dec(body, k, n, (__SUITE_HYBRID__, aad)) in
  event HybridKEMAccepted(__SUITE_HYBRID__, pk0, pk1, pt).

process
  new r_sk0 : dh_sk;
  new r_sk1 : kem_sk;
  out(c, (pk_dh(r_sk0), kem_pk_of(r_sk1)));
%s  ((!Sender(pk_dh(r_sk0), kem_pk_of(r_sk1))) | (!Recipient(r_sk0, r_sk1)))
`

const pvHybridKEMDowngradeTemplate = `%s
free payload_xwing : bitstring [private].
free payload_p256 : bitstring [private].
free payload_p384 : bitstring [private].
free aad : bitstring.

(* Domain constants encoded from spec/protocol/hybrid_kem.yml;
   ROLE_* are fixed logical suite roles so any YAML label collision falsifies correspondence. *)
__CONST_DECL__

event SentSuite(bitstring, bitstring).
event AcceptedSuite(bitstring, bitstring).

query attacker(payload_xwing).
query attacker(payload_p256).
query attacker(payload_p384).
query role : bitstring;
  event(AcceptedSuite(role, payload_xwing)) ==> event(SentSuite(role, payload_xwing)).
query role : bitstring;
  event(AcceptedSuite(role, payload_p256)) ==> event(SentSuite(role, payload_p256)).
query role : bitstring;
  event(AcceptedSuite(role, payload_p384)) ==> event(SentSuite(role, payload_p384)).

let Sender(role : bitstring, suiteDom : bitstring, msg : bitstring, pk0 : dh_pk, pk1 : kem_pk) =
  new e0 : dh_sk;
  new r1 : kem_rand;
  let epk0 = pk_dh(e0) in
  let ct1 = kem_ct(pk1, r1) in
  let ss0 = dh(e0, pk0) in
  let ss1 = kem_ss(pk1, r1) in
  let ss = h4(__DOM_HYBRID_KEM__, suiteDom, (ss1, ss0), (ct1, epk0, pk0, pk1)) in
  let k = derive_k(ss) in
  let n = n_of((suiteDom, epk0, ct1)) in
  event SentSuite(role, msg);
  out(c, (epk0, ct1, aead_enc(k, n, (suiteDom, aad), msg))).

let Recipient(role : bitstring, suiteDom : bitstring, sk0 : dh_sk, sk1 : kem_sk) =
  in(c, (epk0 : dh_pk, ct1 : bitstring, body : bitstring));
  let pk0 = pk_dh(sk0) in
  let pk1 = kem_pk_of(sk1) in
  let ss0 = dh(sk0, epk0) in
  let ss1 = kem_dec(ct1, sk1) in
  let ss = h4(__DOM_HYBRID_KEM__, suiteDom, (ss1, ss0), (ct1, epk0, pk0, pk1)) in
  let k = derive_k(ss) in
  let n = n_of((suiteDom, epk0, ct1)) in
  let pt = aead_dec(body, k, n, (suiteDom, aad)) in
  event AcceptedSuite(role, pt).

process
  new r_sk0 : dh_sk;
  new r_sk1 : kem_sk;
  out(c, (pk_dh(r_sk0), kem_pk_of(r_sk1)));
  (
    (!Sender(ROLE_XWING, __SUITE_XWING__, payload_xwing, pk_dh(r_sk0), kem_pk_of(r_sk1))) |
    (!Sender(ROLE_MLKEM_P256, __SUITE_MLKEM_P256__, payload_p256, pk_dh(r_sk0), kem_pk_of(r_sk1))) |
    (!Sender(ROLE_MLKEM_P384, __SUITE_MLKEM_P384__, payload_p384, pk_dh(r_sk0), kem_pk_of(r_sk1))) |
    (!Recipient(ROLE_XWING, __SUITE_XWING__, r_sk0, r_sk1)) |
    (!Recipient(ROLE_MLKEM_P256, __SUITE_MLKEM_P256__, r_sk0, r_sk1)) |
    (!Recipient(ROLE_MLKEM_P384, __SUITE_MLKEM_P384__, r_sk0, r_sk1))
  )
`

const pvHybridSignTemplate = `%s
(* Domain constants encoded from spec/protocol/hybrid_sign.yml *)
__CONST_DECL__

(* Domain-separated master seed expansion matching mldsaed25519/mldsaed448 NewPrivateKey *)
fun skgen_pq(bitstring, bitstring, bitstring) : sig_sk.
fun skgen_cl(bitstring, bitstring, bitstring) : sig_sk.

event HybridSigSigned(bitstring, sig_pk, sig_pk, bitstring).
event HybridSigVerified(bitstring, sig_pk, sig_pk, bitstring).

query alg : bitstring, vkpq : sig_pk, vkcl : sig_pk, m : bitstring;
  event(HybridSigVerified(alg, vkpq, vkcl, m)) ==> event(HybridSigSigned(alg, vkpq, vkcl, m)).

let Signer(sk_pq : sig_sk, sk_cl : sig_sk) =
  in(c, msg : bitstring);
  let mrep = h3(__DOM_COMPOSITE__, __ALG_COMPOSITE__, msg) in
  event HybridSigSigned(__ALG_COMPOSITE__, spk(sk_pq), spk(sk_cl), msg);
  out(c, (sign(mrep, sk_pq), sign(mrep, sk_cl))).

let Verifier(vk_pq : sig_pk, vk_cl : sig_pk) =
  in(c, (msg : bitstring, sig_pq : bitstring, sig_cl : bitstring));
  let mrep = h3(__DOM_COMPOSITE__, __ALG_COMPOSITE__, msg) in
  if verify(sig_pq, mrep, vk_pq) = true then
  if verify(sig_cl, mrep, vk_cl) = true then
  event HybridSigVerified(__ALG_COMPOSITE__, vk_pq, vk_cl, msg).

process
  new root_seed : bitstring;
  let sk_pq = skgen_pq(__DOM_SKGEN__, __ALG_COMPOSITE__, root_seed) in
  let sk_cl = skgen_cl(__DOM_SKGEN__, __ALG_COMPOSITE__, root_seed) in
  out(c, (spk(sk_pq), spk(sk_cl)));
%s  ((!Signer(sk_pq, sk_cl)) | (!Verifier(spk(sk_pq), spk(sk_cl))))
`

const pvHybridSignCrossAlgTemplate = `%s
(* Domain constants encoded from spec/protocol/hybrid_sign.yml;
   ROLE_* are fixed logical algorithm roles so colliding mldsa65_ed25519 and mldsa87_ed448 falsifies correspondence. *)
__CONST_DECL__

event SignedAlg(bitstring, bitstring).
event VerifiedAlg(bitstring, bitstring).

query role : bitstring, m : bitstring;
  event(VerifiedAlg(role, m)) ==> event(SignedAlg(role, m)).

let Signer(role : bitstring, algDom : bitstring, sk_pq : sig_sk, sk_cl : sig_sk) =
  in(c, msg : bitstring);
  let mrep = h3(__DOM_COMPOSITE__, algDom, msg) in
  event SignedAlg(role, msg);
  out(c, (sign(mrep, sk_pq), sign(mrep, sk_cl))).

let Verifier(role : bitstring, algDom : bitstring, vk_pq : sig_pk, vk_cl : sig_pk) =
  in(c, (msg : bitstring, sig_pq : bitstring, sig_cl : bitstring));
  let mrep = h3(__DOM_COMPOSITE__, algDom, msg) in
  if verify(sig_pq, mrep, vk_pq) = true then
  if verify(sig_cl, mrep, vk_cl) = true then
  event VerifiedAlg(role, msg).

process
  new sk_pq : sig_sk;
  new sk_cl : sig_sk;
  out(c, (spk(sk_pq), spk(sk_cl)));
  (
    (!Signer(ROLE_MLDSA65_ED25519, __ALG_MLDSA65_ED25519__, sk_pq, sk_cl)) |
    (!Signer(ROLE_MLDSA87_ED448, __ALG_MLDSA87_ED448__, sk_pq, sk_cl)) |
    (!Verifier(ROLE_MLDSA65_ED25519, __ALG_MLDSA65_ED25519__, spk(sk_pq), spk(sk_cl))) |
    (!Verifier(ROLE_MLDSA87_ED448, __ALG_MLDSA87_ED448__, spk(sk_pq), spk(sk_cl)))
  )
`

const pvAEADCMT4BindingTemplate = `%s
(* Domain constants encoded from spec/protocol/aead_commit.yml;
   ROLE_* are fixed logical mode tags so any domain collision falsifies CrossSuiteCTXCollision or CrossSuiteKDFCollision. *)
__CONST_DECL__
free aad_honest : bitstring.
free msg_honest : bitstring.

(* Explicitly non-committing raw AEAD: raw_aead_dec is total and succeeds under arbitrary
   (k, n, aad) tuples, providing zero commitment on its own. Collision unreachability below
   holds strictly because of the AEGIS-256-CMT4 commitment tag cmt = h4(...). *)
fun raw_aead_enc(key, nonce, bitstring, bitstring) : bitstring.
fun raw_aead_dec(bitstring, key, nonce, bitstring) : bitstring.
equation forall k : key, n : nonce, ad : bitstring, m : bitstring;
  raw_aead_dec(raw_aead_enc(k, n, ad, m), k, n, ad) = m.

event CMT4ValidOpened(bitstring).
event KeyCollision(bitstring).
event NonceCollision(bitstring).
event AADCollision(bitstring).
event PTCollision(bitstring).
event CrossSuiteCTXCollision(bitstring).
event CrossSuiteKDFCollision(bitstring).

query ct : bitstring; event(KeyCollision(ct)).
query ct : bitstring; event(NonceCollision(ct)).
query ct : bitstring; event(AADCollision(ct)).
query ct : bitstring; event(PTCollision(ct)).
query x : bitstring; event(CrossSuiteCTXCollision(x)).
query x : bitstring; event(CrossSuiteKDFCollision(x)).

let HonestCMT4 =
  new k : key;
  new n : nonce;
  let ct_raw = raw_aead_enc(k, n, aad_honest, msg_honest) in
  let cmt = h4(__DOM_AEGIS_CMT__, key2bs(k), non2bs(n), (aad_honest, msg_honest)) in
  out(c, (ct_raw, cmt, k, n, aad_honest)).

let CheckCMT4 =
  in(c, (ct_raw : bitstring, cmt : bitstring, k1 : key, n1 : nonce, aad1 : bitstring, k2 : key, n2 : nonce, aad2 : bitstring));
  let m1 = raw_aead_dec(ct_raw, k1, n1, aad1) in
  if cmt = h4(__DOM_AEGIS_CMT__, key2bs(k1), non2bs(n1), (aad1, m1)) then
  let m2 = raw_aead_dec(ct_raw, k2, n2, aad2) in
  if cmt = h4(__DOM_AEGIS_CMT__, key2bs(k2), non2bs(n2), (aad2, m2)) then
  event CMT4ValidOpened((ct_raw, cmt));
  (
    (if k1 <> k2 then event KeyCollision((ct_raw, cmt))) |
    (if n1 <> n2 then event NonceCollision((ct_raw, cmt))) |
    (if aad1 <> aad2 then event AADCollision((ct_raw, cmt))) |
    (if m1 <> m2 then event PTCollision((ct_raw, cmt)))
  ).

let CheckCTXSep(r1 : bitstring, d1 : bitstring, r2 : bitstring, d2 : bitstring) =
  in(c, (k1 : key, n1 : nonce, ad1 : bitstring, t1 : bitstring, k2 : key, n2 : nonce, ad2 : bitstring, t2 : bitstring));
  if r1 <> r2 then
  if h4(d1, key2bs(k1), non2bs(n1), (ad1, t1)) = h4(d2, key2bs(k2), non2bs(n2), (ad2, t2)) then
  event CrossSuiteCTXCollision((r1, r2)).

let CheckKDFSep(r1 : bitstring, d1 : bitstring, r2 : bitstring, d2 : bitstring) =
  in(c, (hdr1 : bitstring, k1 : key, salt1 : bitstring, hdr2 : bitstring, k2 : key, salt2 : bitstring));
  if r1 <> r2 then
  if h4(d1, hdr1, key2bs(k1), salt1) = h4(d2, hdr2, key2bs(k2), salt2) then
  event CrossSuiteKDFCollision((r1, r2)).

process
  (
    HonestCMT4 | (!CheckCMT4) |
    CheckCTXSep(ROLE_AEGIS_CMT, __DOM_AEGIS_CMT__, ROLE_CTX_XCHACHA, __DOM_CTX_XCHACHA__) |
    CheckCTXSep(ROLE_AEGIS_CMT, __DOM_AEGIS_CMT__, ROLE_CTX_AESGCM, __DOM_CTX_AESGCM__) |
    CheckCTXSep(ROLE_AEGIS_CMT, __DOM_AEGIS_CMT__, ROLE_CTX_GCMSIV, __DOM_CTX_GCMSIV__) |
    CheckCTXSep(ROLE_AEGIS_CMT, __DOM_AEGIS_CMT__, ROLE_STREAM_CTX, __DOM_STREAM_CTX__) |
    CheckCTXSep(ROLE_CTX_XCHACHA, __DOM_CTX_XCHACHA__, ROLE_CTX_AESGCM, __DOM_CTX_AESGCM__) |
    CheckCTXSep(ROLE_CTX_XCHACHA, __DOM_CTX_XCHACHA__, ROLE_CTX_GCMSIV, __DOM_CTX_GCMSIV__) |
    CheckCTXSep(ROLE_CTX_XCHACHA, __DOM_CTX_XCHACHA__, ROLE_STREAM_CTX, __DOM_STREAM_CTX__) |
    CheckCTXSep(ROLE_CTX_AESGCM, __DOM_CTX_AESGCM__, ROLE_CTX_GCMSIV, __DOM_CTX_GCMSIV__) |
    CheckCTXSep(ROLE_CTX_AESGCM, __DOM_CTX_AESGCM__, ROLE_STREAM_CTX, __DOM_STREAM_CTX__) |
    CheckCTXSep(ROLE_CTX_GCMSIV, __DOM_CTX_GCMSIV__, ROLE_STREAM_CTX, __DOM_STREAM_CTX__) |
    CheckKDFSep(ROLE_SB_XCHACHA, __DOM_SB_XCHACHA__, ROLE_SB_AESGCM, __DOM_SB_AESGCM__) |
    CheckKDFSep(ROLE_SB_XCHACHA, __DOM_SB_XCHACHA__, ROLE_SB_GCMSIV, __DOM_SB_GCMSIV__) |
    CheckKDFSep(ROLE_SB_XCHACHA, __DOM_SB_XCHACHA__, ROLE_STREAM_INIT, __DOM_STREAM_INIT__) |
    CheckKDFSep(ROLE_SB_XCHACHA, __DOM_SB_XCHACHA__, ROLE_STREAM_REKEY, __DOM_STREAM_REKEY__) |
    CheckKDFSep(ROLE_SB_AESGCM, __DOM_SB_AESGCM__, ROLE_SB_GCMSIV, __DOM_SB_GCMSIV__) |
    CheckKDFSep(ROLE_SB_AESGCM, __DOM_SB_AESGCM__, ROLE_STREAM_INIT, __DOM_STREAM_INIT__) |
    CheckKDFSep(ROLE_SB_AESGCM, __DOM_SB_AESGCM__, ROLE_STREAM_REKEY, __DOM_STREAM_REKEY__) |
    CheckKDFSep(ROLE_SB_GCMSIV, __DOM_SB_GCMSIV__, ROLE_STREAM_INIT, __DOM_STREAM_INIT__) |
    CheckKDFSep(ROLE_SB_GCMSIV, __DOM_SB_GCMSIV__, ROLE_STREAM_REKEY, __DOM_STREAM_REKEY__) |
    CheckKDFSep(ROLE_STREAM_INIT, __DOM_STREAM_INIT__, ROLE_STREAM_REKEY, __DOM_STREAM_REKEY__)
  )
`

const pvAEADCMT4BoxModesTemplate = `%s
free m_seal : bitstring [private].
free m_auth : bitstring [private].
free m_auth_kci : bitstring.
free aad_seal : bitstring.
free aad_auth : bitstring.

(* Domain constants encoded from spec/protocol/aead_commit.yml and spec/protocol/cascade_ies.yml;
   TAG_KIND_SEALBOX (0x03) and TAG_KIND_AUTHBOX (0x05) model GPQC Header9 Kind separation,
   while authbox_ctx and authbox_sig bind the inside-bound signature per docs/wire-spec.md. *)
__CONST_DECL__

event SealBoxCommitted(key, nonce, bitstring, bitstring).
event SealBoxOpened(key, nonce, bitstring, bitstring).
event AuthBoxCommitted(sig_pk, key, nonce, bitstring, bitstring).
event AuthBoxOpened(sig_pk, key, nonce, bitstring, bitstring).
event AuthBoxKCICommitted(sig_pk, key, nonce, bitstring, bitstring).
event AuthBoxAccepted(sig_pk, key, nonce, bitstring, bitstring).

query attacker(m_seal).
query attacker(m_auth).
query k : key, n : nonce, ad : bitstring, m : bitstring;
  event(SealBoxOpened(k, n, ad, m)) ==> event(SealBoxCommitted(k, n, ad, m)).
query vk : sig_pk, k : key, n : nonce, ad : bitstring, m : bitstring;
  event(AuthBoxOpened(vk, k, n, ad, m)) ==> event(AuthBoxCommitted(vk, k, n, ad, m)).
query vk : sig_pk, k : key, n : nonce, ad : bitstring, m : bitstring;
  event(AuthBoxAccepted(vk, k, n, ad, m)) ==> event(AuthBoxKCICommitted(vk, k, n, ad, m)).

let SealSender(k : key, n : nonce) =
  let cmt = h4(__DOM_AEGIS_CMT__, key2bs(k), non2bs(n), (TAG_KIND_SEALBOX, aad_seal)) in
  event SealBoxCommitted(k, n, aad_seal, m_seal);
  out(c, aead_enc(k, n, cmt, m_seal)).

let SealRecipient(k : key, n : nonce) =
  in(c, ct : bitstring);
  let cmt = h4(__DOM_AEGIS_CMT__, key2bs(k), non2bs(n), (TAG_KIND_SEALBOX, aad_seal)) in
  let pt = aead_dec(ct, k, n, cmt) in
  event SealBoxOpened(k, n, aad_seal, pt).

let AuthSender(s_sk : sig_sk, k : key, n : nonce) =
  let cmt = h4(__DOM_AEGIS_CMT__, key2bs(k), non2bs(n), (TAG_KIND_AUTHBOX, spk(s_sk), aad_auth)) in
  let sig = sign(h4(__DOM_AUTHBOX_CTX__, __DOM_SIG__, cmt, m_auth), s_sk) in
  event AuthBoxCommitted(spk(s_sk), k, n, aad_auth, m_auth);
  out(c, aead_enc(k, n, cmt, (sig, m_auth))).

let AuthRecipient(s_vk : sig_pk, k : key, n : nonce) =
  in(c, ct : bitstring);
  let cmt = h4(__DOM_AEGIS_CMT__, key2bs(k), non2bs(n), (TAG_KIND_AUTHBOX, s_vk, aad_auth)) in
  let (sig : bitstring, pt : bitstring) = aead_dec(ct, k, n, cmt) in
  if verify(sig, h4(__DOM_AUTHBOX_CTX__, __DOM_SIG__, cmt, pt), s_vk) = true then
  event AuthBoxOpened(s_vk, k, n, aad_auth, pt).

let AuthKCISender(s_sk : sig_sk, k : key, n : nonce) =
  let cmt = h4(__DOM_AEGIS_CMT__, key2bs(k), non2bs(n), (TAG_KIND_AUTHBOX, spk(s_sk), aad_auth)) in
  let sig = sign(h4(__DOM_AUTHBOX_CTX__, __DOM_SIG__, cmt, m_auth_kci), s_sk) in
  event AuthBoxKCICommitted(spk(s_sk), k, n, aad_auth, m_auth_kci);
  out(c, aead_enc(k, n, cmt, (sig, m_auth_kci))).

let AuthKCIRecipient(s_vk : sig_pk, k : key, n : nonce) =
  in(c, ct : bitstring);
  let cmt = h4(__DOM_AEGIS_CMT__, key2bs(k), non2bs(n), (TAG_KIND_AUTHBOX, s_vk, aad_auth)) in
  let (sig : bitstring, pt : bitstring) = aead_dec(ct, k, n, cmt) in
  if verify(sig, h4(__DOM_AUTHBOX_CTX__, __DOM_SIG__, cmt, pt), s_vk) = true then
  event AuthBoxAccepted(s_vk, k, n, aad_auth, pt).

process
  new s_sk : sig_sk;
  new k_shared : key;
  new k_leaked : key;
  new n_shared : nonce;
  out(c, (spk(s_sk), n_shared));
  (* Symmetric key compromise test: leaking k_leaked must not allow forging AuthBoxAccepted without s_sk *)
  out(c, k_leaked);
  (
    (!SealSender(k_shared, n_shared)) |
    (!SealRecipient(k_shared, n_shared)) |
    (!AuthSender(s_sk, k_shared, n_shared)) |
    (!AuthRecipient(spk(s_sk), k_shared, n_shared)) |
    (!AuthKCISender(s_sk, k_leaked, n_shared)) |
    (!AuthKCIRecipient(spk(s_sk), k_leaked, n_shared))
  )
`

func emitHybridKEM(doms ProtocolDomainSet, classicalBroken bool) func(string) (ProVerifArtifact, error) {
	return func(name string) (ProVerifArtifact, error) {
		if doms.HybridKEMPrefix == "" {
			return ProVerifArtifact{}, fmt.Errorf("proverif hybrid_kem: missing domain_prefix")
		}
		prefixDom := ProVerifDomainConst(doms.HybridKEMPrefix)
		suiteKey := "xwing_label"
		if classicalBroken {
			suiteKey = "mlkem_ecdh_p256"
		}
		suiteDom, err := reqDomainConst(doms.HybridKEM, "hybrid_kem", suiteKey)
		if err != nil {
			return ProVerifArtifact{}, err
		}
		var body string
		if classicalBroken {
			hdr := fmt.Sprintf(pvExtraHeader, pvDHCRQCDecl)
			body = fmt.Sprintf(pvHybridKEMTemplate, hdr, "  out(c, e0);\n", "", "dh_pub(epk0, pk0)", "kem_ss(pk1, r1)", "dh_pub(epk0, pk0)", "kem_dec(ct1, sk1)", "  out(c, r_sk0);\n")
		} else {
			hdr := fmt.Sprintf(pvExtraHeader, pvDHStandardDecl)
			body = fmt.Sprintf(pvHybridKEMTemplate, hdr, "", "  out(c, r1);\n", "dh(e0, pk0)", "kem1_break(ct1)", "dh(sk0, epk0)", "kem1_break(ct1)", "  out(c, r_sk1);\n")
		}
		body = strings.NewReplacer(
			"__CONST_DECL__", pvConstDecl(prefixDom, suiteDom),
			"__DOM_HYBRID_KEM__", prefixDom,
			"__SUITE_HYBRID__", suiteDom,
		).Replace(body)
		return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 2}, nil
	}
}

func emitHybridKEMDowngrade(doms ProtocolDomainSet) func(string) (ProVerifArtifact, error) {
	return func(name string) (ProVerifArtifact, error) {
		if doms.HybridKEMPrefix == "" {
			return ProVerifArtifact{}, fmt.Errorf("proverif hybrid_kem: missing domain_prefix")
		}
		prefixDom := ProVerifDomainConst(doms.HybridKEMPrefix)
		xwingDom, err := reqDomainConst(doms.HybridKEM, "hybrid_kem", "xwing_label")
		if err != nil {
			return ProVerifArtifact{}, err
		}
		p256Dom, err := reqDomainConst(doms.HybridKEM, "hybrid_kem", "mlkem_ecdh_p256")
		if err != nil {
			return ProVerifArtifact{}, err
		}
		p384Dom, err := reqDomainConst(doms.HybridKEM, "hybrid_kem", "mlkem_ecdh_p384")
		if err != nil {
			return ProVerifArtifact{}, err
		}
		hdr := fmt.Sprintf(pvExtraHeader, pvDHStandardDecl)
		body := strings.NewReplacer(
			"__CONST_DECL__", pvConstDecl("ROLE_XWING", "ROLE_MLKEM_P256", "ROLE_MLKEM_P384", prefixDom, xwingDom, p256Dom, p384Dom),
			"__DOM_HYBRID_KEM__", prefixDom,
			"__SUITE_XWING__", xwingDom,
			"__SUITE_MLKEM_P256__", p256Dom,
			"__SUITE_MLKEM_P384__", p384Dom,
		).Replace(fmt.Sprintf(pvHybridKEMDowngradeTemplate, hdr))
		return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 6}, nil
	}
}

func emitHybridSign(doms ProtocolDomainSet, classicalBroken bool) func(string) (ProVerifArtifact, error) {
	return func(name string) (ProVerifArtifact, error) {
		prefixDom, err := reqDomainConst(doms.HybridSign, "hybrid_sign", "prefix")
		if err != nil {
			return ProVerifArtifact{}, err
		}
		skgenDom, err := reqDomainConst(doms.HybridSign, "hybrid_sign", "skgen")
		if err != nil {
			return ProVerifArtifact{}, err
		}
		algKey := "mldsa87_ed448"
		leak := "  out(c, sk_pq);\n"
		if classicalBroken {
			algKey = "mldsa65_ed25519"
			leak = "  out(c, sk_cl);\n"
		}
		algDom, err := reqDomainConst(doms.HybridSign, "hybrid_sign", algKey)
		if err != nil {
			return ProVerifArtifact{}, err
		}
		body := fmt.Sprintf(pvHybridSignTemplate, fmt.Sprintf(pvExtraHeader, ""), leak)
		body = strings.NewReplacer(
			"__CONST_DECL__", pvConstDecl(prefixDom, algDom, skgenDom),
			"__DOM_COMPOSITE__", prefixDom,
			"__ALG_COMPOSITE__", algDom,
			"__DOM_SKGEN__", skgenDom,
		).Replace(body)
		return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 1}, nil
	}
}

func emitHybridSignCrossAlg(doms ProtocolDomainSet) func(string) (ProVerifArtifact, error) {
	return func(name string) (ProVerifArtifact, error) {
		prefixDom, err := reqDomainConst(doms.HybridSign, "hybrid_sign", "prefix")
		if err != nil {
			return ProVerifArtifact{}, err
		}
		alg25519, err := reqDomainConst(doms.HybridSign, "hybrid_sign", "mldsa65_ed25519")
		if err != nil {
			return ProVerifArtifact{}, err
		}
		alg448, err := reqDomainConst(doms.HybridSign, "hybrid_sign", "mldsa87_ed448")
		if err != nil {
			return ProVerifArtifact{}, err
		}
		hdr := fmt.Sprintf(pvExtraHeader, "")
		body := strings.NewReplacer(
			"__CONST_DECL__", pvConstDecl("ROLE_MLDSA65_ED25519", "ROLE_MLDSA87_ED448", prefixDom, alg25519, alg448),
			"__DOM_COMPOSITE__", prefixDom,
			"__ALG_MLDSA65_ED25519__", alg25519,
			"__ALG_MLDSA87_ED448__", alg448,
		).Replace(fmt.Sprintf(pvHybridSignCrossAlgTemplate, hdr))
		return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 1}, nil
	}
}

func emitAEADCMT4Binding(doms ProtocolDomainSet) func(string) (ProVerifArtifact, error) {
	return func(name string) (ProVerifArtifact, error) {
		type keyBind struct {
			role        string
			yamlKey     string
			placeholder string
		}
		bindings := []keyBind{
			{"ROLE_AEGIS_CMT", "aegis256_cmt_ad", "__DOM_AEGIS_CMT__"},
			{"ROLE_SB_XCHACHA", "sb_xchacha", "__DOM_SB_XCHACHA__"},
			{"ROLE_SB_AESGCM", "sb_aesgcm", "__DOM_SB_AESGCM__"},
			{"ROLE_SB_GCMSIV", "sb_gcmsiv", "__DOM_SB_GCMSIV__"},
			{"ROLE_CTX_XCHACHA", "ctx_xchacha", "__DOM_CTX_XCHACHA__"},
			{"ROLE_CTX_AESGCM", "ctx_aesgcm", "__DOM_CTX_AESGCM__"},
			{"ROLE_CTX_GCMSIV", "ctx_gcmsiv", "__DOM_CTX_GCMSIV__"},
			{"ROLE_STREAM_INIT", "stream_init", "__DOM_STREAM_INIT__"},
			{"ROLE_STREAM_CTX", "stream_ctx", "__DOM_STREAM_CTX__"},
			{"ROLE_STREAM_REKEY", "stream_rekey", "__DOM_STREAM_REKEY__"},
		}
		consts := make([]string, 0, len(bindings)*2)
		replPairs := make([]string, 0, 2+len(bindings)*2)
		for _, kb := range bindings {
			consts = append(consts, kb.role)
		}
		for _, kb := range bindings {
			c, err := reqDomainConst(doms.AEADCommit, "aead_commit", kb.yamlKey)
			if err != nil {
				return ProVerifArtifact{}, err
			}
			consts = append(consts, c)
			replPairs = append(replPairs, kb.placeholder, c)
		}
		replPairs = append(replPairs, "__CONST_DECL__", pvConstDecl(consts...))
		hdr := fmt.Sprintf(pvExtraHeader, "")
		body := strings.NewReplacer(replPairs...).Replace(fmt.Sprintf(pvAEADCMT4BindingTemplate, hdr))
		return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 6}, nil
	}
}

func emitAEADCMT4BoxModes(doms ProtocolDomainSet) func(string) (ProVerifArtifact, error) {
	return func(name string) (ProVerifArtifact, error) {
		aegisDom, err := reqDomainConst(doms.AEADCommit, "aead_commit", "aegis256_cmt_ad")
		if err != nil {
			return ProVerifArtifact{}, err
		}
		authboxCtxDom, err := reqDomainConst(doms.IES, "cascade_ies", "authbox_ctx")
		if err != nil {
			return ProVerifArtifact{}, err
		}
		authboxSigDom, err := reqDomainConst(doms.IES, "cascade_ies", "authbox_sig")
		if err != nil {
			return ProVerifArtifact{}, err
		}
		hdr := fmt.Sprintf(pvExtraHeader, "")
		body := strings.NewReplacer(
			"__CONST_DECL__", pvConstDecl(aegisDom, "TAG_KIND_SEALBOX", "TAG_KIND_AUTHBOX", authboxCtxDom, authboxSigDom),
			"__DOM_AEGIS_CMT__", aegisDom,
			"__DOM_AUTHBOX_CTX__", authboxCtxDom,
			"__DOM_SIG__", authboxSigDom,
		).Replace(fmt.Sprintf(pvAEADCMT4BoxModesTemplate, hdr))
		return ProVerifArtifact{Filename: name + ".pv", Content: []byte(body), ExpectedTrues: 5}, nil
	}
}

func extraProVerifScenarioBuilders(doms ProtocolDomainSet) map[string]func(string) (ProVerifArtifact, error) {
	pskIDs := []string{"PSK_ID_HONEST", "PSK_ID_LEAKED"}
	return map[string]func(string) (ProVerifArtifact, error){
		"hpke_base": emitHPKEBase(doms),
		"hpke_auth": emitHPKEModel(doms, hpkeModelSpec{
			dhDecl: pvDHStandardDecl, tmpl: pvHPKEAuthTemplate, suiteKey: "suite_std", trues: 2,
		}),
		"hpke_psk": emitHPKEModel(doms, hpkeModelSpec{
			tmpl: pvHPKEPSKTemplate, suiteKey: "suite_std", extraConsts: pskIDs, trues: 4,
		}),
		"hpke_auth_psk": emitHPKEModel(doms, hpkeModelSpec{
			dhDecl: pvDHCRQCDecl, tmpl: pvHPKEAuthPSKTemplate, suiteKey: "suite_private", extraConsts: pskIDs, trues: 4,
		}),
		"authbox_stream_chunks":         emitAuthBoxStreamChunks(doms),
		"authbox_stream_rekey_fs":       emitAuthBoxStreamRekeyFS(doms),
		"authbox_stream_rekey_pcs":      emitAuthBoxStreamRekeyPCS(doms),
		"hybrid_kem_classical_broken":   emitHybridKEM(doms, true),
		"hybrid_kem_pq_broken":          emitHybridKEM(doms, false),
		"hybrid_kem_downgrade_resist":   emitHybridKEMDowngrade(doms),
		"hybrid_sign_classical_broken":  emitHybridSign(doms, true),
		"hybrid_sign_pq_broken":         emitHybridSign(doms, false),
		"hybrid_sign_cross_alg_resist":  emitHybridSignCrossAlg(doms),
		"aead_cmt4_key_context_binding": emitAEADCMT4Binding(doms),
		"aead_cmt4_sealbox_authbox":     emitAEADCMT4BoxModes(doms),
	}
}
