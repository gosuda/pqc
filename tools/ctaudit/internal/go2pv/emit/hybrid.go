package emit

import (
	"fmt"
	"slices"
	"strings"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/ir"
)

func hybridEmitters() []scenarioEmitter {
	return slices.Concat(hybridKEMEmitters(), hybridSignEmitters())
}

func hybridKEMEmitters() []scenarioEmitter {
	return []scenarioEmitter{
		{
			spec: ir.ScenarioSpec{
				Name:             "hybrid_kem_classical_broken",
				Family:           "mlkemecdh",
				Topology:         "kem_2role",
				DHEncoding:       ir.DHPub,
				AcceptanceEvents: []string{"HybridKEMAccepted"},
				ExpectedTrues:    2,
			},
			emit: emitHybridKEMClassicalBroken,
		},
		{
			spec: ir.ScenarioSpec{
				Name:             "hybrid_kem_pq_broken",
				Family:           "xwing",
				Topology:         "kem_2role",
				DHEncoding:       ir.DHEquational,
				PQ1Broken:        true,
				AcceptanceEvents: []string{"HybridKEMAccepted"},
				ExpectedTrues:    2,
			},
			emit: emitHybridKEMPQBroken,
		},
		{
			spec: ir.ScenarioSpec{
				Name:             "hybrid_kem_downgrade_resist",
				Family:           "xwing",
				ExtraFamilies:    []string{"mlkemecdh"},
				Topology:         "kem_downgrade_6role",
				DHEncoding:       ir.DHEquational,
				AcceptanceEvents: []string{"AcceptedSuite"},
				ExpectedTrues:    6,
			},
			emit: emitHybridKEMDowngrade,
		},
	}
}

func hybridSignEmitters() []scenarioEmitter {
	return []scenarioEmitter{
		{
			spec: ir.ScenarioSpec{
				Name:             "hybrid_sign_classical_broken",
				Family:           "mldsaed25519",
				Topology:         "sig_2role",
				DHEncoding:       ir.DHNone,
				AcceptanceEvents: []string{"HybridSigVerified"},
				ExpectedTrues:    1,
			},
			emit: emitHybridSignClassicalBroken,
		},
		{
			spec: ir.ScenarioSpec{
				Name:             "hybrid_sign_pq_broken",
				Family:           "mldsaed448",
				Topology:         "sig_2role",
				DHEncoding:       ir.DHNone,
				AcceptanceEvents: []string{"HybridSigVerified"},
				ExpectedTrues:    1,
			},
			emit: emitHybridSignPQBroken,
		},
		{
			spec: ir.ScenarioSpec{
				Name:             "hybrid_sign_cross_alg_resist",
				Family:           "mldsaed25519",
				ExtraFamilies:    []string{"mldsaed448"},
				Topology:         "sig_4role",
				DHEncoding:       ir.DHNone,
				AcceptanceEvents: []string{"VerifiedAlg"},
				ExpectedTrues:    1,
			},
			emit: emitHybridSignCrossAlg,
		},
	}
}

const pvHybridKEMClassicalBrokenTemplate = `%s
(* SSA-extracted 5-tuple SHA3-256 combiner: sha3_256((__COMBINER_TUPLE__, label)).
   No ctPQ, pkPQ, or synthetic domain_prefix is added; harness nonce excludes ct1. *)
free payload : bitstring [private].
free aad : bitstring.

__CONST_DECL__

event HybridKEMSent(bitstring, dh_pk, kem_pk, bitstring).
event HybridKEMAccepted(bitstring, dh_pk, kem_pk, bitstring).

query attacker(payload).
query sid : bitstring, pk0 : dh_pk, pk1 : kem_pk;
  event(HybridKEMAccepted(sid, pk0, pk1, payload)) ==> event(HybridKEMSent(sid, pk0, pk1, payload)).

let Sender(pk0 : dh_pk, pk1 : kem_pk) =
  new e0 : dh_sk;
  out(c, e0);
  new r1 : kem_rand;
  let epk0 = pk_dh(e0) in
  let ct1 = kem_ct(pk1, r1) in
  let ss0 = dh_pub(epk0, pk0) in
  let ss1 = kem_ss(pk1, r1) in
  let ss = sha3_256((__COMBINER_TUPLE__, __SUITE_HYBRID__)) in
  let k = derive_k(ss) in
  let n = n_of((__SUITE_HYBRID__, epk0)) in
  event HybridKEMSent(__SUITE_HYBRID__, pk0, pk1, payload);
  out(c, (epk0, ct1, aead_enc(k, n, (__SUITE_HYBRID__, aad), payload))).

let Recipient(sk0 : dh_sk, sk1 : kem_sk) =
  in(c, (epk0 : dh_pk, ct1 : bitstring, body : bitstring));
  let pk0 = pk_dh(sk0) in
  let pk1 = kem_pk_of(sk1) in
  let ss0 = dh_pub(epk0, pk0) in
  let ss1 = kem_dec(ct1, sk1) in
  let ss = sha3_256((__COMBINER_TUPLE__, __SUITE_HYBRID__)) in
  let k = derive_k(ss) in
  let n = n_of((__SUITE_HYBRID__, epk0)) in
  let pt = aead_dec(body, k, n, (__SUITE_HYBRID__, aad)) in
  event HybridKEMAccepted(__SUITE_HYBRID__, pk0, pk1, pt).

process
  new r_sk0 : dh_sk;
  new r_sk1 : kem_sk;
  out(c, (pk_dh(r_sk0), kem_pk_of(r_sk1)));
  out(c, r_sk0);
  ((!Sender(pk_dh(r_sk0), kem_pk_of(r_sk1))) | (!Recipient(r_sk0, r_sk1)))
`

const pvHybridKEMPQBrokenTemplate = `%s
(* SSA-extracted X-Wing 5-tuple SHA3-256 combiner: sha3_256((__COMBINER_TUPLE__, label)).
   Broken PQ KEM is modeled as attacker-chosen ss1 (no injective kem1_break oracle and no
   unbacked pk1 binding claim; ML-KEM FO implicit H(ekPQ) binding is in verify/deviations.json). *)
free payload : bitstring [private].
free aad : bitstring.

__CONST_DECL__

event HybridKEMSent(bitstring, dh_pk, bitstring).
event HybridKEMAccepted(bitstring, dh_pk, bitstring).

query attacker(payload).
query sid : bitstring, pk0 : dh_pk;
  event(HybridKEMAccepted(sid, pk0, payload)) ==> event(HybridKEMSent(sid, pk0, payload)).

let Sender(pk0 : dh_pk) =
  in(c, ss1 : bitstring);
  new e0 : dh_sk;
  let epk0 = pk_dh(e0) in
  let ss0 = dh(e0, pk0) in
  let ss = sha3_256((__COMBINER_TUPLE__, __SUITE_HYBRID__)) in
  let k = derive_k(ss) in
  let n = n_of((__SUITE_HYBRID__, epk0)) in
  event HybridKEMSent(__SUITE_HYBRID__, pk0, payload);
  out(c, (epk0, ss1, aead_enc(k, n, (__SUITE_HYBRID__, aad), payload))).

let Recipient(sk0 : dh_sk) =
  in(c, (epk0 : dh_pk, ss1 : bitstring, body : bitstring));
  let pk0 = pk_dh(sk0) in
  let ss0 = dh(sk0, epk0) in
  let ss = sha3_256((__COMBINER_TUPLE__, __SUITE_HYBRID__)) in
  let k = derive_k(ss) in
  let n = n_of((__SUITE_HYBRID__, epk0)) in
  let pt = aead_dec(body, k, n, (__SUITE_HYBRID__, aad)) in
  event HybridKEMAccepted(__SUITE_HYBRID__, pk0, pt).

process
  new r_sk0 : dh_sk;
  out(c, pk_dh(r_sk0));
  ((!Sender(pk_dh(r_sk0))) | (!Recipient(r_sk0)))
`

const pvHybridKEMDowngradeTemplate = `%s
(* SSA-extracted 5-tuple SHA3-256 combiner across X-Wing, MLKEM768-P256, and MLKEM1024-P384.
   ROLE_* are fixed logical suite roles so any label collision falsifies correspondence. *)
free payload_xwing : bitstring [private].
free payload_p256 : bitstring [private].
free payload_p384 : bitstring [private].
free aad : bitstring.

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
  let ss = sha3_256((__COMBINER_TUPLE__, suiteDom)) in
  let k = derive_k(ss) in
  let n = n_of((suiteDom, epk0)) in
  event SentSuite(role, msg);
  out(c, (epk0, ct1, aead_enc(k, n, (suiteDom, aad), msg))).

let Recipient(role : bitstring, suiteDom : bitstring, sk0 : dh_sk, sk1 : kem_sk) =
  in(c, (epk0 : dh_pk, ct1 : bitstring, body : bitstring));
  let pk0 = pk_dh(sk0) in
  let ss0 = dh(sk0, epk0) in
  let ss1 = kem_dec(ct1, sk1) in
  let ss = sha3_256((__COMBINER_TUPLE__, suiteDom)) in
  let k = derive_k(ss) in
  let n = n_of((suiteDom, epk0)) in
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
(* SSA-extracted RFC 10073 composite signature message representation:
   M' = prefix || label || len(ctx) || ctx || __PREHASH__(msg). *)
__CONST_DECL__

fun ctx_len(bitstring) : bitstring.
fun skgen_pq(bitstring, bitstring, bitstring) : sig_sk.
fun skgen_cl(bitstring, bitstring, bitstring) : sig_sk.

event HybridSigSigned(bitstring, sig_pk, sig_pk, bitstring, bitstring).
event HybridSigVerified(bitstring, sig_pk, sig_pk, bitstring, bitstring).

query alg : bitstring, vkpq : sig_pk, vkcl : sig_pk, ctx : bitstring, m : bitstring;
  event(HybridSigVerified(alg, vkpq, vkcl, ctx, m)) ==> event(HybridSigSigned(alg, vkpq, vkcl, ctx, m)).

let Signer(sk_pq : sig_sk, sk_cl : sig_sk) =
  in(c, (ctx : bitstring, msg : bitstring));
  let mrep = (__DOM_COMPOSITE__, __ALG_COMPOSITE__, ctx_len(ctx), ctx, __PREHASH__(msg)) in
  event HybridSigSigned(__ALG_COMPOSITE__, spk(sk_pq), spk(sk_cl), ctx, msg);
  out(c, (sign((__ALG_COMPOSITE__, mrep), sk_pq), sign(mrep, sk_cl))).

let Verifier(vk_pq : sig_pk, vk_cl : sig_pk) =
  in(c, (ctx : bitstring, msg : bitstring, sig_pq : bitstring, sig_cl : bitstring));
  let mrep = (__DOM_COMPOSITE__, __ALG_COMPOSITE__, ctx_len(ctx), ctx, __PREHASH__(msg)) in
  if verify(sig_pq, (__ALG_COMPOSITE__, mrep), vk_pq) = true then
  if verify(sig_cl, mrep, vk_cl) = true then
  event HybridSigVerified(__ALG_COMPOSITE__, vk_pq, vk_cl, ctx, msg).

process
  new root_seed : bitstring;
  let sk_pq = skgen_pq(__DOM_SKGEN__, __ALG_COMPOSITE__, root_seed) in
  let sk_cl = skgen_cl(__DOM_SKGEN__, __ALG_COMPOSITE__, root_seed) in
  out(c, (spk(sk_pq), spk(sk_cl)));
%s  ((!Signer(sk_pq, sk_cl)) | (!Verifier(spk(sk_pq), spk(sk_cl))))
`

const pvHybridSignCrossAlgTemplate = `%s
(* SSA-extracted RFC 10073 cross-algorithm separation with context length/bytes and
   SSA-derived pre-hash functions (__PREHASH_25519__ vs __PREHASH_448__).
   ROLE_* are fixed logical algorithm roles so label collision falsifies correspondence. *)
__CONST_DECL__

fun ctx_len(bitstring) : bitstring.

event SignedAlg(bitstring, bitstring, bitstring).
event VerifiedAlg(bitstring, bitstring, bitstring).

query role : bitstring, ctx : bitstring, m : bitstring;
  event(VerifiedAlg(role, ctx, m)) ==> event(SignedAlg(role, ctx, m)).

let Signer25519(sk_pq : sig_sk, sk_cl : sig_sk) =
  in(c, (ctx : bitstring, msg : bitstring));
  let mrep = (__DOM_COMPOSITE__, __ALG_MLDSA65_ED25519__, ctx_len(ctx), ctx, __PREHASH_25519__(msg)) in
  event SignedAlg(ROLE_MLDSA65_ED25519, ctx, msg);
  out(c, (sign((__ALG_MLDSA65_ED25519__, mrep), sk_pq), sign(mrep, sk_cl))).

let Verifier25519(vk_pq : sig_pk, vk_cl : sig_pk) =
  in(c, (ctx : bitstring, msg : bitstring, sig_pq : bitstring, sig_cl : bitstring));
  let mrep = (__DOM_COMPOSITE__, __ALG_MLDSA65_ED25519__, ctx_len(ctx), ctx, __PREHASH_25519__(msg)) in
  if verify(sig_pq, (__ALG_MLDSA65_ED25519__, mrep), vk_pq) = true then
  if verify(sig_cl, mrep, vk_cl) = true then
  event VerifiedAlg(ROLE_MLDSA65_ED25519, ctx, msg).

let Signer448(sk_pq : sig_sk, sk_cl : sig_sk) =
  in(c, (ctx : bitstring, msg : bitstring));
  let mrep = (__DOM_COMPOSITE__, __ALG_MLDSA87_ED448__, ctx_len(ctx), ctx, __PREHASH_448__(msg)) in
  event SignedAlg(ROLE_MLDSA87_ED448, ctx, msg);
  out(c, (sign((__ALG_MLDSA87_ED448__, mrep), sk_pq), sign(mrep, sk_cl))).

let Verifier448(vk_pq : sig_pk, vk_cl : sig_pk) =
  in(c, (ctx : bitstring, msg : bitstring, sig_pq : bitstring, sig_cl : bitstring));
  let mrep = (__DOM_COMPOSITE__, __ALG_MLDSA87_ED448__, ctx_len(ctx), ctx, __PREHASH_448__(msg)) in
  if verify(sig_pq, (__ALG_MLDSA87_ED448__, mrep), vk_pq) = true then
  if verify(sig_cl, mrep, vk_cl) = true then
  event VerifiedAlg(ROLE_MLDSA87_ED448, ctx, msg).

process
  new sk_pq : sig_sk;
  new sk_cl : sig_sk;
  out(c, (spk(sk_pq), spk(sk_cl)));
  (
    (!Signer25519(sk_pq, sk_cl)) |
    (!Signer448(sk_pq, sk_cl)) |
    (!Verifier25519(spk(sk_pq), spk(sk_cl))) |
    (!Verifier448(spk(sk_pq), spk(sk_cl)))
  )
`

func emitHybridKEMClassicalBroken(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	fam, err := requireFamily(prog, "mlkemecdh")
	if err != nil {
		return "", err
	}
	tupleExpr, err := verifyHybridKEMContract(
		fam, "mlkemecdh_combine", []string{"SSPQ", "SST", "CTT", "PKT"},
		fam.Domains["mlkem_ecdh_p256"], fam.Domains["mlkem_ecdh_p384"],
	)
	if err != nil {
		return "", err
	}
	suiteDom, err := fam.RequireDomain("mlkem_ecdh_p256")
	if err != nil {
		return "", err
	}
	hdr := pvExtraHeader("Hybrid KEM MLKEM768-P256 classical-broken model", pvDHCRQCDecl, fam.GoFiles)
	body := strings.NewReplacer(
		"__CONST_DECL__", ir.ConstDecl(suiteDom),
		"__COMBINER_TUPLE__", tupleExpr,
		"__SUITE_HYBRID__", suiteDom,
	).Replace(fmt.Sprintf(pvHybridKEMClassicalBrokenTemplate, hdr))
	return body, nil
}

func emitHybridKEMPQBroken(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	fam, err := requireFamily(prog, "xwing")
	if err != nil {
		return "", err
	}
	tupleExpr, err := verifyHybridKEMContract(
		fam, "xwing_combine", []string{"SSPQ", "SSX", "CTX", "PKX"},
		fam.Domains["xwing_label"],
	)
	if err != nil {
		return "", err
	}
	suiteDom, err := fam.RequireDomain("xwing_label")
	if err != nil {
		return "", err
	}
	hdr := pvExtraHeader("Hybrid KEM X-Wing PQ-broken model", pvDHStandardDecl, fam.GoFiles)
	body := strings.NewReplacer(
		"__CONST_DECL__", ir.ConstDecl(suiteDom),
		"__COMBINER_TUPLE__", tupleExpr,
		"__SUITE_HYBRID__", suiteDom,
	).Replace(fmt.Sprintf(pvHybridKEMPQBrokenTemplate, hdr))
	return body, nil
}

func emitHybridKEMDowngrade(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	xwFam, err := requireFamily(prog, "xwing")
	if err != nil {
		return "", err
	}
	mlFam, err := requireFamily(prog, "mlkemecdh")
	if err != nil {
		return "", err
	}
	xwTuple, err := verifyHybridKEMContract(xwFam, "xwing_combine", []string{"SSPQ", "SSX", "CTX", "PKX"}, xwFam.Domains["xwing_label"])
	if err != nil {
		return "", err
	}
	mlTuple, err := verifyHybridKEMContract(mlFam, "mlkemecdh_combine", []string{"SSPQ", "SST", "CTT", "PKT"}, mlFam.Domains["mlkem_ecdh_p256"], mlFam.Domains["mlkem_ecdh_p384"])
	if err != nil {
		return "", err
	}
	if xwTuple != mlTuple {
		return "", fmt.Errorf("combiner tuple mismatch between xwing (%s) and mlkemecdh (%s)", xwTuple, mlTuple)
	}
	return renderHybridKEMDowngrade(xwFam, mlFam, xwTuple)
}

func renderHybridKEMDowngrade(xwFam, mlFam *ir.FamilyIR, tupleExpr string) (string, error) {
	xwingDom, err := xwFam.RequireDomain("xwing_label")
	if err != nil {
		return "", err
	}
	p256Dom, err := mlFam.RequireDomain("mlkem_ecdh_p256")
	if err != nil {
		return "", err
	}
	p384Dom, err := mlFam.RequireDomain("mlkem_ecdh_p384")
	if err != nil {
		return "", err
	}
	hdr := pvExtraHeader("Hybrid KEM cross-suite downgrade resistance", pvDHStandardDecl, xwFam.GoFiles, mlFam.GoFiles)
	return strings.NewReplacer(
		"__CONST_DECL__", ir.ConstDecl("ROLE_XWING", "ROLE_MLKEM_P256", "ROLE_MLKEM_P384", xwingDom, p256Dom, p384Dom),
		"__COMBINER_TUPLE__", tupleExpr,
		"__SUITE_XWING__", xwingDom,
		"__SUITE_MLKEM_P256__", p256Dom,
		"__SUITE_MLKEM_P384__", p384Dom,
	).Replace(fmt.Sprintf(pvHybridKEMDowngradeTemplate, hdr)), nil
}

func emitHybridSignClassicalBroken(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	return emitHybridSignSingle(prog, "mldsaed25519", "mldsa65_ed25519")
}

func emitHybridSignPQBroken(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	return emitHybridSignSingle(prog, "mldsaed448", "mldsa87_ed448")
}

func emitHybridSignSingle(prog *ir.ProgramIR, famName, algKey string) (string, error) {
	fam, err := requireFamily(prog, famName)
	if err != nil {
		return "", err
	}
	prehash, err := verifyHybridSignContract(fam, famName)
	if err != nil {
		return "", err
	}
	dc, err := requireDomains(fam, "prefix", algKey, "skgen")
	if err != nil {
		return "", err
	}
	leak := "  out(c, sk_cl);\n"
	summary := "Hybrid composite signature ML-DSA-65+Ed25519 classical-broken model"
	if famName == "mldsaed448" {
		leak = "  out(c, sk_pq);\n"
		summary = "Hybrid composite signature ML-DSA-87+Ed448 PQ-broken model"
	}
	hdr := pvExtraHeader(summary, "", fam.GoFiles)
	body := strings.NewReplacer(
		"__CONST_DECL__", ir.ConstDecl(dc["prefix"], dc[algKey], dc["skgen"]),
		"__DOM_COMPOSITE__", dc["prefix"],
		"__ALG_COMPOSITE__", dc[algKey],
		"__DOM_SKGEN__", dc["skgen"],
		"__PREHASH__", prehash,
	).Replace(fmt.Sprintf(pvHybridSignTemplate, hdr, leak))
	return body, nil
}

func emitHybridSignCrossAlg(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	f25519, err := requireFamily(prog, "mldsaed25519")
	if err != nil {
		return "", err
	}
	f448, err := requireFamily(prog, "mldsaed448")
	if err != nil {
		return "", err
	}
	pre25519, err := verifyHybridSignContract(f25519, "mldsaed25519")
	if err != nil {
		return "", err
	}
	pre448, err := verifyHybridSignContract(f448, "mldsaed448")
	if err != nil {
		return "", err
	}
	return renderHybridSignCrossAlg(f25519, f448, pre25519, pre448)
}

func renderHybridSignCrossAlg(f25519, f448 *ir.FamilyIR, pre25519, pre448 string) (string, error) {
	prefixDom, err := f25519.RequireDomain("prefix")
	if err != nil {
		return "", err
	}
	alg25519, err := f25519.RequireDomain("mldsa65_ed25519")
	if err != nil {
		return "", err
	}
	alg448, err := f448.RequireDomain("mldsa87_ed448")
	if err != nil {
		return "", err
	}
	hdr := pvExtraHeader("Hybrid composite signature cross-algorithm separation", "", f25519.GoFiles, f448.GoFiles)
	return strings.NewReplacer(
		"__CONST_DECL__", ir.ConstDecl("ROLE_MLDSA65_ED25519", "ROLE_MLDSA87_ED448", prefixDom, alg25519, alg448),
		"__DOM_COMPOSITE__", prefixDom,
		"__ALG_MLDSA65_ED25519__", alg25519,
		"__ALG_MLDSA87_ED448__", alg448,
		"__PREHASH_25519__", pre25519,
		"__PREHASH_448__", pre448,
	).Replace(fmt.Sprintf(pvHybridSignCrossAlgTemplate, hdr)), nil
}
