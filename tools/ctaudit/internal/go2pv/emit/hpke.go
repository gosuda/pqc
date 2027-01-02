package emit

import (
	"fmt"
	"strings"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/ir"
)

func hpkeEmitters() []scenarioEmitter {
	return []scenarioEmitter{
		{
			spec: ir.ScenarioSpec{
				Name:             "hpke_base",
				Family:           "hpke",
				Topology:         "hpke_base_4role",
				DHEncoding:       ir.DHNone,
				AcceptanceEvents: []string{"HPKEBaseAccepted"},
				ExpectedTrues:    4,
			},
			emit: emitHPKEBase,
		},
		{
			spec: ir.ScenarioSpec{
				Name:             "hpke_psk",
				Family:           "hpke",
				Topology:         "hpke_psk_4role",
				DHEncoding:       ir.DHNone,
				AcceptanceEvents: []string{"HPKEPSKAccepted"},
				ExpectedTrues:    4,
			},
			emit: emitHPKEPSK,
		},
	}
}

const pvHPKEBaseTemplate = `%s
(* SSA-extracted RFC 9180bis HPKE KeySchedule:
   - Standard suites: newContextTwoStage (LabeledExtract + LabeledExpand)
   - One-stage XOF suites: newContextOneStage (LabeledDerive)
   ROLE_HPKE_STD and ROLE_HPKE_PRIV are fixed logical roles so colliding suite_std
   and suite_private falsifies correspondence. Go stdlib crypto/hpke delegation is
   recorded in verify/deviations.json. *)
free payload_std : bitstring [private].
free payload_priv : bitstring [private].
free info : bitstring.
free aad : bitstring.

fun labeled_extract(bitstring, bitstring, bitstring, bitstring, bitstring) : bitstring.
fun labeled_expand_k(bitstring, bitstring, bitstring, bitstring, bitstring) : key.
fun labeled_expand_n(bitstring, bitstring, bitstring, bitstring, bitstring) : nonce.
fun labeled_derive_k(bitstring, bitstring, bitstring, bitstring, bitstring) : key.
fun labeled_derive_n(bitstring, bitstring, bitstring, bitstring, bitstring) : nonce.

__CONST_DECL__

event HPKEBaseSent(bitstring, kem_pk, bitstring, bitstring, bitstring).
event HPKEBaseAccepted(bitstring, kem_pk, bitstring, bitstring, bitstring).

query attacker(payload_std).
query attacker(payload_priv).
query role : bitstring, pk : kem_pk, inf : bitstring, ad : bitstring;
  event(HPKEBaseAccepted(role, pk, inf, ad, payload_std)) ==> event(HPKEBaseSent(role, pk, inf, ad, payload_std)).
query role : bitstring, pk : kem_pk, inf : bitstring, ad : bitstring;
  event(HPKEBaseAccepted(role, pk, inf, ad, payload_priv)) ==> event(HPKEBaseSent(role, pk, inf, ad, payload_priv)).

let SenderTwoStage(role : bitstring, suiteDom : bitstring, pkR : kem_pk, msg : bitstring) =
  new r : kem_rand;
  let ct = kem_ct(pkR, r) in
  let ss = kem_ss(pkR, r) in
  let psk_id_hash = labeled_extract(__DOM_HPKE_VER__, suiteDom, EMPTY_SALT, LBL_PSK_ID_HASH, EMPTY_PSK) in
  let info_hash = labeled_extract(__DOM_HPKE_VER__, suiteDom, EMPTY_SALT, LBL_INFO_HASH, info) in
  let ks_ctx = (MODE_BASE, psk_id_hash, info_hash) in
  let hpke_secret = labeled_extract(__DOM_HPKE_VER__, suiteDom, ss, LBL_SECRET, EMPTY_PSK) in
  let k = labeled_expand_k(__DOM_HPKE_VER__, suiteDom, hpke_secret, LBL_KEY, ks_ctx) in
  let n = labeled_expand_n(__DOM_HPKE_VER__, suiteDom, hpke_secret, LBL_BASE_NONCE, ks_ctx) in
  event HPKEBaseSent(role, pkR, info, aad, msg);
  out(c, (ct, aead_enc(k, n, aad, msg))).

let RecipientTwoStage(role : bitstring, suiteDom : bitstring, skR : kem_sk) =
  in(c, (ct : bitstring, body : bitstring));
  let pkR = kem_pk_of(skR) in
  let ss = kem_dec(ct, skR) in
  let psk_id_hash = labeled_extract(__DOM_HPKE_VER__, suiteDom, EMPTY_SALT, LBL_PSK_ID_HASH, EMPTY_PSK) in
  let info_hash = labeled_extract(__DOM_HPKE_VER__, suiteDom, EMPTY_SALT, LBL_INFO_HASH, info) in
  let ks_ctx = (MODE_BASE, psk_id_hash, info_hash) in
  let hpke_secret = labeled_extract(__DOM_HPKE_VER__, suiteDom, ss, LBL_SECRET, EMPTY_PSK) in
  let k = labeled_expand_k(__DOM_HPKE_VER__, suiteDom, hpke_secret, LBL_KEY, ks_ctx) in
  let n = labeled_expand_n(__DOM_HPKE_VER__, suiteDom, hpke_secret, LBL_BASE_NONCE, ks_ctx) in
  let pt = aead_dec(body, k, n, aad) in
  event HPKEBaseAccepted(role, pkR, info, aad, pt).

let SenderOneStage(role : bitstring, suiteDom : bitstring, pkR : kem_pk, msg : bitstring) =
  new r : kem_rand;
  let ct = kem_ct(pkR, r) in
  let ss = kem_ss(pkR, r) in
  let secrets = (EMPTY_PSK, ss) in
  let ks_ctx = (MODE_BASE, EMPTY_PSK, info) in
  let k = labeled_derive_k(__DOM_HPKE_VER__, suiteDom, secrets, LBL_SECRET, ks_ctx) in
  let n = labeled_derive_n(__DOM_HPKE_VER__, suiteDom, secrets, LBL_SECRET, ks_ctx) in
  event HPKEBaseSent(role, pkR, info, aad, msg);
  out(c, (ct, aead_enc(k, n, aad, msg))).

let RecipientOneStage(role : bitstring, suiteDom : bitstring, skR : kem_sk) =
  in(c, (ct : bitstring, body : bitstring));
  let pkR = kem_pk_of(skR) in
  let ss = kem_dec(ct, skR) in
  let secrets = (EMPTY_PSK, ss) in
  let ks_ctx = (MODE_BASE, EMPTY_PSK, info) in
  let k = labeled_derive_k(__DOM_HPKE_VER__, suiteDom, secrets, LBL_SECRET, ks_ctx) in
  let n = labeled_derive_n(__DOM_HPKE_VER__, suiteDom, secrets, LBL_SECRET, ks_ctx) in
  let pt = aead_dec(body, k, n, aad) in
  event HPKEBaseAccepted(role, pkR, info, aad, pt).

process
  new skR : kem_sk;
  out(c, kem_pk_of(skR));
  (
    (!SenderTwoStage(ROLE_HPKE_STD, __DOM_HPKE_STD__, kem_pk_of(skR), payload_std)) |
    (!SenderTwoStage(ROLE_HPKE_PRIV, __DOM_HPKE_PRIV__, kem_pk_of(skR), payload_priv)) |
    (!SenderOneStage(ROLE_HPKE_PRIV, __DOM_HPKE_PRIV__, kem_pk_of(skR), payload_priv)) |
    (!RecipientTwoStage(ROLE_HPKE_STD, __DOM_HPKE_STD__, skR)) |
    (!RecipientTwoStage(ROLE_HPKE_PRIV, __DOM_HPKE_PRIV__, skR)) |
    (!RecipientOneStage(ROLE_HPKE_PRIV, __DOM_HPKE_PRIV__, skR))
  )
`

const pvHPKEPSKTemplate = `%s
(* SSA-extracted RFC 9180bis HPKE ModePSK KeySchedule covering BOTH:
   - newContextTwoStage (LabeledExtract + LabeledExpand under suite_std / suite_private)
   - newContextOneStage (LabeledDerive SHAKE/TurboSHAKE under suite_private)
   under both single-component compromise cases (skR leaked with secret PSK; PSK leaked
   with honest skR). *)
free payload_psk_only : bitstring [private].
free payload_kem_only : bitstring [private].
free info : bitstring.
free aad : bitstring.

fun labeled_extract(bitstring, bitstring, bitstring, bitstring, bitstring) : bitstring.
fun labeled_expand_k(bitstring, bitstring, bitstring, bitstring, bitstring) : key.
fun labeled_expand_n(bitstring, bitstring, bitstring, bitstring, bitstring) : nonce.
fun labeled_derive_k(bitstring, bitstring, bitstring, bitstring, bitstring) : key.
fun labeled_derive_n(bitstring, bitstring, bitstring, bitstring, bitstring) : nonce.

__CONST_DECL__

event HPKEPSKSent(kem_pk, bitstring, bitstring, bitstring).
event HPKEPSKAccepted(kem_pk, bitstring, bitstring, bitstring).

query attacker(payload_psk_only).
query attacker(payload_kem_only).
query pkr : kem_pk, inf : bitstring, m : bitstring;
  event(HPKEPSKAccepted(pkr, PSK_ID_HONEST, inf, m)) ==> event(HPKEPSKSent(pkr, PSK_ID_HONEST, inf, m)).
query pkr : kem_pk, inf : bitstring;
  event(HPKEPSKAccepted(pkr, PSK_ID_LEAKED, inf, payload_kem_only)) ==> event(HPKEPSKSent(pkr, PSK_ID_LEAKED, inf, payload_kem_only)).

let SenderTwoStage(suiteDom : bitstring, pkR : kem_pk, psk_val : bitstring, pid : bitstring, msg : bitstring) =
  new r : kem_rand;
  let ct = kem_ct(pkR, r) in
  let ss = kem_ss(pkR, r) in
  let psk_id_hash = labeled_extract(__DOM_HPKE_VER__, suiteDom, EMPTY_SALT, LBL_PSK_ID_HASH, pid) in
  let info_hash = labeled_extract(__DOM_HPKE_VER__, suiteDom, EMPTY_SALT, LBL_INFO_HASH, info) in
  let ks_ctx = (MODE_PSK, psk_id_hash, info_hash) in
  let hpke_secret = labeled_extract(__DOM_HPKE_VER__, suiteDom, ss, LBL_SECRET, psk_val) in
  let k = labeled_expand_k(__DOM_HPKE_VER__, suiteDom, hpke_secret, LBL_KEY, ks_ctx) in
  let n = labeled_expand_n(__DOM_HPKE_VER__, suiteDom, hpke_secret, LBL_BASE_NONCE, ks_ctx) in
  event HPKEPSKSent(pkR, pid, info, msg);
  out(c, (ct, aead_enc(k, n, aad, msg))).

let RecipientTwoStage(suiteDom : bitstring, skR : kem_sk, psk_val : bitstring, pid : bitstring) =
  in(c, (ct : bitstring, body : bitstring));
  let pkR = kem_pk_of(skR) in
  let ss = kem_dec(ct, skR) in
  let psk_id_hash = labeled_extract(__DOM_HPKE_VER__, suiteDom, EMPTY_SALT, LBL_PSK_ID_HASH, pid) in
  let info_hash = labeled_extract(__DOM_HPKE_VER__, suiteDom, EMPTY_SALT, LBL_INFO_HASH, info) in
  let ks_ctx = (MODE_PSK, psk_id_hash, info_hash) in
  let hpke_secret = labeled_extract(__DOM_HPKE_VER__, suiteDom, ss, LBL_SECRET, psk_val) in
  let k = labeled_expand_k(__DOM_HPKE_VER__, suiteDom, hpke_secret, LBL_KEY, ks_ctx) in
  let n = labeled_expand_n(__DOM_HPKE_VER__, suiteDom, hpke_secret, LBL_BASE_NONCE, ks_ctx) in
  let pt = aead_dec(body, k, n, aad) in
  event HPKEPSKAccepted(pkR, pid, info, pt).

let SenderOneStage(suiteDom : bitstring, pkR : kem_pk, psk_val : bitstring, pid : bitstring, msg : bitstring) =
  new r : kem_rand;
  let ct = kem_ct(pkR, r) in
  let ss = kem_ss(pkR, r) in
  let secrets = (psk_val, ss) in
  let ks_ctx = (MODE_PSK, pid, info) in
  let k = labeled_derive_k(__DOM_HPKE_VER__, suiteDom, secrets, LBL_SECRET, ks_ctx) in
  let n = labeled_derive_n(__DOM_HPKE_VER__, suiteDom, secrets, LBL_SECRET, ks_ctx) in
  event HPKEPSKSent(pkR, pid, info, msg);
  out(c, (ct, aead_enc(k, n, aad, msg))).

let RecipientOneStage(suiteDom : bitstring, skR : kem_sk, psk_val : bitstring, pid : bitstring) =
  in(c, (ct : bitstring, body : bitstring));
  let pkR = kem_pk_of(skR) in
  let ss = kem_dec(ct, skR) in
  let secrets = (psk_val, ss) in
  let ks_ctx = (MODE_PSK, pid, info) in
  let k = labeled_derive_k(__DOM_HPKE_VER__, suiteDom, secrets, LBL_SECRET, ks_ctx) in
  let n = labeled_derive_n(__DOM_HPKE_VER__, suiteDom, secrets, LBL_SECRET, ks_ctx) in
  let pt = aead_dec(body, k, n, aad) in
  event HPKEPSKAccepted(pkR, pid, info, pt).

process
  new skR_kci : kem_sk;
  new skR_honest : kem_sk;
  new psk_honest : bitstring;
  new psk_leaked : bitstring;
  out(c, (kem_pk_of(skR_kci), kem_pk_of(skR_honest)));
  (* Single-component compromise A: recipient static skR_kci leaked while psk_honest remains secret *)
  out(c, skR_kci);
  (* Single-component compromise B: psk_leaked compromised while recipient skR_honest remains secret *)
  out(c, psk_leaked);
  (
    (!SenderTwoStage(__DOM_HPKE_STD__, kem_pk_of(skR_kci), psk_honest, PSK_ID_HONEST, payload_psk_only)) |
    (!RecipientTwoStage(__DOM_HPKE_STD__, skR_kci, psk_honest, PSK_ID_HONEST)) |
    (!SenderOneStage(__DOM_HPKE_PRIV__, kem_pk_of(skR_kci), psk_honest, PSK_ID_HONEST, payload_psk_only)) |
    (!RecipientOneStage(__DOM_HPKE_PRIV__, skR_kci, psk_honest, PSK_ID_HONEST)) |
    (!SenderTwoStage(__DOM_HPKE_STD__, kem_pk_of(skR_honest), psk_leaked, PSK_ID_LEAKED, payload_kem_only)) |
    (!RecipientTwoStage(__DOM_HPKE_STD__, skR_honest, psk_leaked, PSK_ID_LEAKED)) |
    (!SenderOneStage(__DOM_HPKE_PRIV__, kem_pk_of(skR_honest), psk_leaked, PSK_ID_LEAKED, payload_kem_only)) |
    (!RecipientOneStage(__DOM_HPKE_PRIV__, skR_honest, psk_leaked, PSK_ID_LEAKED))
  )
`

func emitHPKEBase(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	fam, err := requireFamily(prog, "hpke")
	if err != nil {
		return "", err
	}
	if err := verifyHPKEContract(fam); err != nil {
		return "", err
	}
	dc, err := requireDomains(fam, "version", "suite_std", "suite_private")
	if err != nil {
		return "", err
	}
	hdr := pvExtraHeader("HPKE ModeBase RFC 9180bis two-stage and one-stage key schedules", "", fam.GoFiles)
	body := strings.NewReplacer(
		"__CONST_DECL__", ir.ConstDecl(
			"ROLE_HPKE_STD", "ROLE_HPKE_PRIV", "MODE_BASE", "EMPTY_SALT", "EMPTY_PSK",
			"LBL_PSK_ID_HASH", "LBL_INFO_HASH", "LBL_SECRET", "LBL_KEY", "LBL_BASE_NONCE",
			dc["version"], dc["suite_std"], dc["suite_private"],
		),
		"__DOM_HPKE_VER__", dc["version"],
		"__DOM_HPKE_STD__", dc["suite_std"],
		"__DOM_HPKE_PRIV__", dc["suite_private"],
	).Replace(fmt.Sprintf(pvHPKEBaseTemplate, hdr))
	return body, nil
}

func emitHPKEPSK(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	fam, err := requireFamily(prog, "hpke")
	if err != nil {
		return "", err
	}
	if err := verifyHPKEContract(fam); err != nil {
		return "", err
	}
	dc, err := requireDomains(fam, "version", "suite_std", "suite_private")
	if err != nil {
		return "", err
	}
	hdr := pvExtraHeader("HPKE ModePSK RFC 9180bis two-stage and one-stage key schedules with single-component compromise", "", fam.GoFiles)
	body := strings.NewReplacer(
		"__CONST_DECL__", ir.ConstDecl(
			"MODE_PSK", "EMPTY_SALT", "PSK_ID_HONEST", "PSK_ID_LEAKED",
			"LBL_PSK_ID_HASH", "LBL_INFO_HASH", "LBL_SECRET", "LBL_KEY", "LBL_BASE_NONCE",
			dc["version"], dc["suite_std"], dc["suite_private"],
		),
		"__DOM_HPKE_VER__", dc["version"],
		"__DOM_HPKE_STD__", dc["suite_std"],
		"__DOM_HPKE_PRIV__", dc["suite_private"],
	).Replace(fmt.Sprintf(pvHPKEPSKTemplate, hdr))
	return body, nil
}
