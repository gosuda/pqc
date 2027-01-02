package emit

import (
	"fmt"
	"strings"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/ir"
)

func aeadEmitters() []scenarioEmitter {
	return []scenarioEmitter{
		{
			spec: ir.ScenarioSpec{
				Name:             "aead_cmt4_key_context_binding",
				Family:           "aead_commit",
				ExtraFamilies:    []string{"sealbox", "authbox", "cascade_pqs"},
				Topology:         "cmt4_binding",
				DHEncoding:       ir.DHNone,
				AcceptanceEvents: []string{"CMT4ValidOpened"},
				NegativeEvents: []string{
					"KeyCollision", "NonceCollision", "AADCollision", "PTCollision",
					"CrossSuiteCTXCollision", "CrossSuiteKDFCollision",
				},
				ExpectedTrues: 6,
			},
			emit: emitAEADCMT4Binding,
		},
		{
			spec: ir.ScenarioSpec{
				Name:             "aead_cmt4_sealbox_authbox",
				Family:           "aead_commit",
				ExtraFamilies:    []string{"authbox"},
				Topology:         "cmt4_box_modes",
				DHEncoding:       ir.DHNone,
				AcceptanceEvents: []string{"SealBoxOpened", "AuthBoxOpened", "AuthBoxAccepted"},
				ExpectedTrues:    5,
			},
			emit: emitAEADCMT4BoxModes,
		},
	}
}

const pvAEADCMT4BindingTemplate = `%s
(* SSA-extracted CMT-4 commitment model:
   1. internal/ctxaead.ComputeTag = SHA-512/256(dom, k, n, aad, origTag) proves
      non-trivial CMT-4 over deterministic non-committing raw_aead_dec.
   2. CheckCTXSep verifies pairwise SHA-512/256 separation of all 7 CTX-AEAD domains
      (3 boxaead .v3, stream_ctx, 2 standalone .v2, and Cascade handshake CTX).
   3. CheckAEGISADSep verifies SHA3-512 domain separation of aead/aegis256.SealCMT
      (hashADForCMT) from other SHA3-512 domains without conflating it with CTX-AEAD;
      256-bit AEGIS tag commitment is recorded in verify/deviations.json. *)
__CONST_DECL__
free aad_honest : bitstring.
free msg_honest : bitstring.

(* Deterministic non-committing inner AEAD: raw_aead_dec is total and succeeds under
   arbitrary (k, n, aad) tuples with zero built-in commitment. *)
fun raw_aead_enc(key, nonce, bitstring, bitstring) : bitstring.
fun raw_aead_tag(key, nonce, bitstring, bitstring) : bitstring.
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
  let orig_tag = raw_aead_tag(k, n, aad_honest, msg_honest) in
  let ctx_tag = sha512_256(__DOM_CTX_XAES__, k, n, aad_honest, orig_tag) in
  out(c, (ct_raw, orig_tag, ctx_tag, k, n, aad_honest)).

let CheckCMT4 =
  in(c, (ct_raw : bitstring, orig_tag : bitstring, ctx_tag : bitstring, k1 : key, n1 : nonce, aad1 : bitstring, k2 : key, n2 : nonce, aad2 : bitstring));
  if ctx_tag = sha512_256(__DOM_CTX_XAES__, k1, n1, aad1, orig_tag) then
  if ctx_tag = sha512_256(__DOM_CTX_XAES__, k2, n2, aad2, orig_tag) then
  let m1 = raw_aead_dec(ct_raw, k1, n1, aad1) in
  let m2 = raw_aead_dec(ct_raw, k2, n2, aad2) in
  event CMT4ValidOpened((ct_raw, orig_tag, ctx_tag));
  (
    (if k1 <> k2 then event KeyCollision((ct_raw, orig_tag, ctx_tag))) |
    (if n1 <> n2 then event NonceCollision((ct_raw, orig_tag, ctx_tag))) |
    (if aad1 <> aad2 then event AADCollision((ct_raw, orig_tag, ctx_tag))) |
    (if m1 <> m2 then event PTCollision((ct_raw, orig_tag, ctx_tag)))
  ).

let CheckCTXSep(r1 : bitstring, d1 : bitstring, r2 : bitstring, d2 : bitstring) =
  in(c, (k1 : key, n1 : nonce, ad1 : bitstring, t1 : bitstring, k2 : key, n2 : nonce, ad2 : bitstring, t2 : bitstring));
  if r1 <> r2 then
  if sha512_256(d1, k1, n1, ad1, t1) = sha512_256(d2, k2, n2, ad2, t2) then
  event CrossSuiteCTXCollision((r1, r2)).

let CheckAEGISADSep(r1 : bitstring, d1 : bitstring, r2 : bitstring, d2 : bitstring) =
  in(c, (ad1 : bitstring, ad2 : bitstring));
  if r1 <> r2 then
  if sha3_512((d1, ad1)) = sha3_512((d2, ad2)) then
  event CrossSuiteKDFCollision((r1, r2)).

let CheckKDFSep(r1 : bitstring, d1 : bitstring, r2 : bitstring, d2 : bitstring) =
  in(c, (hdr1 : bitstring, k1 : key, salt1 : bitstring, hdr2 : bitstring, k2 : key, salt2 : bitstring));
  if r1 <> r2 then
  if h4(d1, hdr1, key2bs(k1), salt1) = h4(d2, hdr2, key2bs(k2), salt2) then
  event CrossSuiteKDFCollision((r1, r2)).

process
  (
    HonestCMT4 | (!CheckCMT4) |
__CTX_SEP_PAIRS__
    CheckAEGISADSep(ROLE_AEGIS_CMT, __DOM_AEGIS_CMT__, ROLE_AUTHBOX_SIG, __DOM_AUTHBOX_SIG__) |
    CheckKDFSep(ROLE_STREAM_INIT, __DOM_STREAM_INIT__, ROLE_STREAM_REKEY, __DOM_STREAM_REKEY__)
  )
`

const pvAEADCMT4BoxModesTemplate = `%s
(* SSA-extracted box AEAD commitment + inside-bound AuthBox signature model:
   - CTX-wrapped SealBox and AuthBox roles use deterministic non-committing inner
     raw_aead_dec (with non-context-committing raw_aead_tag(k, m)) wrapped by
     ctxaead.ComputeTag = SHA-512/256(dom, k, n, aad, origTag).
   - AEGIS-256-CMT (SealAEGISSender / SealAEGISRecipient) is modeled strictly
     separately using hashADForCMT = SHA3-512(aegis256_cmt_ad || ad) with zero
     outer CTX tag (256-bit AEGIS tag commitment is recorded in verify/deviations.json).
   - AuthBox computes computeSingleBind = SHA3-512(authbox_sig, hFinal, pkHash, vk, SHA3-512(m))
     and signs under DomainAuthBoxCtx. *)
__CONST_DECL__
free m_seal : bitstring [private].
free m_auth : bitstring [private].
free m_auth_kci : bitstring.
free aad_seal : bitstring.
free aad_auth : bitstring.
free hFinal_auth : bitstring.
free hFinal_kci : bitstring.
free pkHash_auth : bitstring.

(* Non-committing inner AEAD for CTX-wrapped suites: raw_aead_dec is total and
   raw_aead_tag(k, m) does not bind nonce, aad, or suite domain. *)
fun raw_aead_enc(key, nonce, bitstring, bitstring) : bitstring.
fun raw_aead_tag(key, bitstring) : bitstring.
fun raw_aead_dec(bitstring, key, nonce, bitstring) : bitstring.
equation forall k : key, n : nonce, ad : bitstring, m : bitstring;
  raw_aead_dec(raw_aead_enc(k, n, ad, m), k, n, ad) = m.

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

(* Branch 1: CTX-wrapped SealBox (internal/boxaead.sealCTX / openCTX) *)
let SealCTXSender(k : key, n : nonce) =
  let box_aad = (TAG_KIND_SEALBOX, aad_seal) in
  let ct_raw = raw_aead_enc(k, n, box_aad, m_seal) in
  let orig_tag = raw_aead_tag(k, m_seal) in
  let ctx_tag = sha512_256(__DOM_CTX_XAES__, k, n, box_aad, orig_tag) in
  event SealBoxCommitted(k, n, aad_seal, m_seal);
  out(c, (ct_raw, orig_tag, ctx_tag)).

let SealCTXRecipient(k : key, n : nonce) =
  in(c, (ct_raw : bitstring, orig_tag : bitstring, ctx_tag : bitstring));
  let box_aad = (TAG_KIND_SEALBOX, aad_seal) in
  if ctx_tag = sha512_256(__DOM_CTX_XAES__, k, n, box_aad, orig_tag) then
  let pt = raw_aead_dec(ct_raw, k, n, box_aad) in
  if orig_tag = raw_aead_tag(k, pt) then
  event SealBoxOpened(k, n, aad_seal, pt).

(* Branch 2: AEGIS-256-CMT SealBox (aead/aegis256.SealCMT / OpenCMT; no CTX wrapper) *)
let SealAEGISSender(k : key, n : nonce) =
  let aegis_ad = sha3_512((__DOM_AEGIS_CMT__, TAG_KIND_SEALBOX, aad_seal)) in
  let ct = aead_enc(k, n, aegis_ad, m_seal) in
  event SealBoxCommitted(k, n, aad_seal, m_seal);
  out(c, ct).

let SealAEGISRecipient(k : key, n : nonce) =
  in(c, ct : bitstring);
  let aegis_ad = sha3_512((__DOM_AEGIS_CMT__, TAG_KIND_SEALBOX, aad_seal)) in
  let pt = aead_dec(ct, k, n, aegis_ad) in
  event SealBoxOpened(k, n, aad_seal, pt).

(* Branch 3: CTX-wrapped AuthBox (computeSingleBind + sealCTX / openCTX) *)
let AuthCTXSender(s_sk : sig_sk, k : key, n : nonce) =
  let bind = sha3_512((__DOM_SIG__, hFinal_auth, pkHash_auth, spk(s_sk), sha3_512(m_auth))) in
  let sig = sign((__DOM_AUTHBOX_CTX__, bind), s_sk) in
  let box_aad = (TAG_KIND_AUTHBOX, hFinal_auth, spk(s_sk), aad_auth) in
  let ct_raw = raw_aead_enc(k, n, box_aad, (sig, m_auth)) in
  let orig_tag = raw_aead_tag(k, (sig, m_auth)) in
  let ctx_tag = sha512_256(__DOM_CTX_XAES__, k, n, box_aad, orig_tag) in
  event AuthBoxCommitted(spk(s_sk), k, n, aad_auth, m_auth);
  out(c, (ct_raw, orig_tag, ctx_tag)).

let AuthCTXRecipient(s_vk : sig_pk, k : key, n : nonce) =
  in(c, (ct_raw : bitstring, orig_tag : bitstring, ctx_tag : bitstring));
  let box_aad = (TAG_KIND_AUTHBOX, hFinal_auth, s_vk, aad_auth) in
  if ctx_tag = sha512_256(__DOM_CTX_XAES__, k, n, box_aad, orig_tag) then
  let (sig : bitstring, pt : bitstring) = raw_aead_dec(ct_raw, k, n, box_aad) in
  if orig_tag = raw_aead_tag(k, (sig, pt)) then
  let bind = sha3_512((__DOM_SIG__, hFinal_auth, pkHash_auth, s_vk, sha3_512(pt))) in
  if verify(sig, (__DOM_AUTHBOX_CTX__, bind), s_vk) = true then
  event AuthBoxOpened(s_vk, k, n, aad_auth, pt).

let AuthCTXKCISender(s_sk : sig_sk, k : key, n : nonce) =
  let bind = sha3_512((__DOM_SIG__, hFinal_kci, pkHash_auth, spk(s_sk), sha3_512(m_auth_kci))) in
  let sig = sign((__DOM_AUTHBOX_CTX__, bind), s_sk) in
  let box_aad = (TAG_KIND_AUTHBOX, hFinal_kci, spk(s_sk), aad_auth) in
  let ct_raw = raw_aead_enc(k, n, box_aad, (sig, m_auth_kci)) in
  let orig_tag = raw_aead_tag(k, (sig, m_auth_kci)) in
  let ctx_tag = sha512_256(__DOM_CTX_XAES__, k, n, box_aad, orig_tag) in
  event AuthBoxKCICommitted(spk(s_sk), k, n, aad_auth, m_auth_kci);
  out(c, (ct_raw, orig_tag, ctx_tag)).

let AuthCTXKCIRecipient(s_vk : sig_pk, k : key, n : nonce) =
  in(c, (ct_raw : bitstring, orig_tag : bitstring, ctx_tag : bitstring));
  let box_aad = (TAG_KIND_AUTHBOX, hFinal_kci, s_vk, aad_auth) in
  if ctx_tag = sha512_256(__DOM_CTX_XAES__, k, n, box_aad, orig_tag) then
  let (sig : bitstring, pt : bitstring) = raw_aead_dec(ct_raw, k, n, box_aad) in
  if orig_tag = raw_aead_tag(k, (sig, pt)) then
  let bind = sha3_512((__DOM_SIG__, hFinal_kci, pkHash_auth, s_vk, sha3_512(pt))) in
  if verify(sig, (__DOM_AUTHBOX_CTX__, bind), s_vk) = true then
  event AuthBoxAccepted(s_vk, k, n, aad_auth, pt).

process
  new s_sk : sig_sk;
  new k_ctx : key;
  new k_aegis : key;
  new k_leaked : key;
  new n_shared : nonce;
  out(c, (spk(s_sk), n_shared));
  (* Symmetric key compromise test: leaking k_leaked must not allow forging AuthBoxAccepted without s_sk *)
  out(c, k_leaked);
  (
    (!SealCTXSender(k_ctx, n_shared)) |
    (!SealCTXRecipient(k_ctx, n_shared)) |
    (!SealAEGISSender(k_aegis, n_shared)) |
    (!SealAEGISRecipient(k_aegis, n_shared)) |
    (!AuthCTXSender(s_sk, k_ctx, n_shared)) |
    (!AuthCTXRecipient(spk(s_sk), k_ctx, n_shared)) |
    (!AuthCTXKCISender(s_sk, k_leaked, n_shared)) |
    (!AuthCTXKCIRecipient(spk(s_sk), k_leaked, n_shared))
  )
`

type ctxSepDomain struct {
	role    string
	constID string
}

type aeadBindingInputs struct {
	aeadFam *ir.FamilyIR
	sealFam *ir.FamilyIR
	authFam *ir.FamilyIR
	pqsFam  *ir.FamilyIR
	dc      map[string]string
	sc      map[string]string
	authSig string
	pqsCTX  string
}

func loadAEADBindingInputs(prog *ir.ProgramIR) (aeadBindingInputs, error) {
	aeadFam, err := requireFamily(prog, "aead_commit")
	if err != nil {
		return aeadBindingInputs{}, err
	}
	if err := verifyAEADCommitContract(aeadFam); err != nil {
		return aeadBindingInputs{}, err
	}
	sealFam, err := requireFamily(prog, "sealbox")
	if err != nil {
		return aeadBindingInputs{}, err
	}
	authFam, err := requireFamily(prog, "authbox")
	if err != nil {
		return aeadBindingInputs{}, err
	}
	pqsFam, err := requireFamily(prog, "cascade_pqs")
	if err != nil {
		return aeadBindingInputs{}, err
	}
	return loadAEADBindingDomains(aeadFam, sealFam, authFam, pqsFam)
}

func loadAEADBindingDomains(aeadFam, sealFam, authFam, pqsFam *ir.FamilyIR) (aeadBindingInputs, error) {
	dc, err := requireDomains(aeadFam,
		"aegis256_cmt_ad", "standalone_ctx_xaes", "standalone_ctx_gcmsiv",
		"ctx_xaes", "ctx_gcmsiv", "ctx_xchacha",
	)
	if err != nil {
		return aeadBindingInputs{}, err
	}
	sc, err := requireDomains(sealFam, "aead_commit.stream_init", "aead_commit.stream_rekey", "aead_commit.stream_ctx")
	if err != nil {
		return aeadBindingInputs{}, err
	}
	authSig, err := authFam.RequireDomain("authbox_sig")
	if err != nil {
		return aeadBindingInputs{}, err
	}
	pqsCTX, err := pqsFam.RequireDomain("ctx_handshake")
	if err != nil {
		return aeadBindingInputs{}, err
	}
	return aeadBindingInputs{
		aeadFam: aeadFam, sealFam: sealFam, authFam: authFam, pqsFam: pqsFam,
		dc: dc, sc: sc, authSig: authSig, pqsCTX: pqsCTX,
	}, nil
}

func renderCTXSepPairs(doms []ctxSepDomain) string {
	var b strings.Builder
	for i := range len(doms) {
		for j := i + 1; j < len(doms); j++ {
			fmt.Fprintf(&b, "    CheckCTXSep(%s, %s, %s, %s) |\n",
				doms[i].role, doms[i].constID, doms[j].role, doms[j].constID)
		}
	}
	return b.String()
}

func emitAEADCMT4Binding(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	in, err := loadAEADBindingInputs(prog)
	if err != nil {
		return "", err
	}
	sepDoms := []ctxSepDomain{
		{"ROLE_CTX_XCHACHA", in.dc["ctx_xchacha"]},
		{"ROLE_CTX_XAES", in.dc["ctx_xaes"]},
		{"ROLE_CTX_GCMSIV", in.dc["ctx_gcmsiv"]},
		{"ROLE_STREAM_CTX", in.sc["aead_commit.stream_ctx"]},
		{"ROLE_STANDALONE_XAES", in.dc["standalone_ctx_xaes"]},
		{"ROLE_STANDALONE_GCMSIV", in.dc["standalone_ctx_gcmsiv"]},
		{"ROLE_PQS_HS_CTX", in.pqsCTX},
	}
	consts := make([]string, 0, len(sepDoms)*2+8)
	for _, sd := range sepDoms {
		consts = append(consts, sd.role)
	}
	consts = append(consts, "ROLE_AEGIS_CMT", "ROLE_AUTHBOX_SIG", "ROLE_STREAM_INIT", "ROLE_STREAM_REKEY")
	for _, sd := range sepDoms {
		consts = append(consts, sd.constID)
	}
	consts = append(consts,
		in.dc["aegis256_cmt_ad"], in.authSig,
		in.sc["aead_commit.stream_init"], in.sc["aead_commit.stream_rekey"],
	)

	hdr := pvExtraHeader(
		"CMT-4 key/context binding, 7-domain CTX separation, and AEGIS-256-CMT AD separation",
		"", in.aeadFam.GoFiles, in.sealFam.GoFiles, in.authFam.GoFiles, in.pqsFam.GoFiles,
	)
	body := strings.NewReplacer(
		"__CONST_DECL__", ir.ConstDecl(consts...),
		"__DOM_AEGIS_CMT__", in.dc["aegis256_cmt_ad"],
		"__DOM_AUTHBOX_SIG__", in.authSig,
		"__DOM_CTX_XAES__", in.dc["ctx_xaes"],
		"__DOM_STREAM_INIT__", in.sc["aead_commit.stream_init"],
		"__DOM_STREAM_REKEY__", in.sc["aead_commit.stream_rekey"],
		"__CTX_SEP_PAIRS__", renderCTXSepPairs(sepDoms),
	).Replace(fmt.Sprintf(pvAEADCMT4BindingTemplate, hdr))
	return body, nil
}

func emitAEADCMT4BoxModes(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	aeadFam, err := requireFamily(prog, "aead_commit")
	if err != nil {
		return "", err
	}
	if err := verifyAEADCommitContract(aeadFam); err != nil {
		return "", err
	}
	sealFam, err := requireFamily(prog, "sealbox")
	if err != nil {
		return "", err
	}
	authFam, err := requireFamily(prog, "authbox")
	if err != nil {
		return "", err
	}
	if err := verifyAuthBoxContract(sealFam, authFam); err != nil {
		return "", err
	}
	dc, err := requireDomains(aeadFam, "aegis256_cmt_ad", "ctx_xaes")
	if err != nil {
		return "", err
	}
	ac, err := requireDomains(authFam, "authbox_ctx", "authbox_sig")
	if err != nil {
		return "", err
	}
	hdr := pvExtraHeader("CMT-4 SealBox and AuthBox mode isolation (CTX vs AEGIS-256-CMT separated)", "", aeadFam.GoFiles, authFam.GoFiles)
	body := strings.NewReplacer(
		"__CONST_DECL__", ir.ConstDecl(dc["aegis256_cmt_ad"], dc["ctx_xaes"], "TAG_KIND_SEALBOX", "TAG_KIND_AUTHBOX", ac["authbox_ctx"], ac["authbox_sig"]),
		"__DOM_AEGIS_CMT__", dc["aegis256_cmt_ad"],
		"__DOM_CTX_XAES__", dc["ctx_xaes"],
		"__DOM_AUTHBOX_CTX__", ac["authbox_ctx"],
		"__DOM_SIG__", ac["authbox_sig"],
	).Replace(fmt.Sprintf(pvAEADCMT4BoxModesTemplate, hdr))
	return body, nil
}
