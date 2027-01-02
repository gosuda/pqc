package emit

import (
	"fmt"
	"slices"
	"strings"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/ir"
)

func iesEmitters() []scenarioEmitter {
	return slices.Concat(iesSealEmitters(), iesAuthPSKEmitters())
}

func iesSealEmitters() []scenarioEmitter {
	return []scenarioEmitter{
		{
			spec: ir.ScenarioSpec{
				Name: "sealbox_2stage_normal", Family: "sealbox", Topology: "ies_2role",
				DHEncoding: ir.DHEquational, AcceptanceEvents: []string{"SealBoxAccepted"}, ExpectedTrues: 1,
			},
			emit: func(p *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) { return emitSealBox2Stage(p, false, false) },
		},
		{
			spec: ir.ScenarioSpec{
				Name: "sealbox_2stage_crqc_stage0", Family: "sealbox", Topology: "ies_2role",
				DHEncoding: ir.DHEquational, AcceptanceEvents: []string{"SealBoxAccepted"}, ExpectedTrues: 1,
			},
			emit: func(p *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) { return emitSealBox2Stage(p, true, false) },
		},
		{
			spec: ir.ScenarioSpec{
				Name: "sealbox_2stage_pq1_broken", Family: "sealbox", Topology: "ies_2role",
				DHEncoding: ir.DHEquational, PQ1Broken: true, AcceptanceEvents: []string{"SealBoxAccepted"}, ExpectedTrues: 1,
			},
			emit: func(p *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) { return emitSealBox2Stage(p, false, true) },
		},
		{
			spec: ir.ScenarioSpec{
				Name: "sealbox_3stage_crqc_and_pq1", Family: "sealbox", Topology: "ies_2role",
				DHEncoding: ir.DHEquational, PQ1Broken: true, AcceptanceEvents: []string{"SealBoxAccepted"}, ExpectedTrues: 1,
			},
			emit: emitSealBox3Stage,
		},
	}
}

func iesAuthPSKEmitters() []scenarioEmitter {
	return []scenarioEmitter{
		{
			spec: ir.ScenarioSpec{
				Name: "authbox_2stage_normal", Family: "authbox", ExtraFamilies: []string{"sealbox"}, Topology: "ies_2role",
				DHEncoding: ir.DHEquational, AcceptanceEvents: []string{"RecipientAccepted"},
				RequiredGuards: []string{"decideAfterAEAD", "decideAfterVerify"}, ExpectedTrues: 2,
			},
			emit: func(p *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) { return emitAuthBox2Stage(p, false) },
		},
		{
			spec: ir.ScenarioSpec{
				Name: "authbox_2stage_crqc_stage0", Family: "authbox", ExtraFamilies: []string{"sealbox"}, Topology: "ies_2role",
				DHEncoding: ir.DHEquational, AcceptanceEvents: []string{"RecipientAccepted"},
				RequiredGuards: []string{"decideAfterAEAD", "decideAfterVerify"}, ExpectedTrues: 2,
			},
			emit: func(p *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) { return emitAuthBox2Stage(p, true) },
		},
		{
			spec: ir.ScenarioSpec{
				Name: "authbox_3stage_crqc_and_pq1", Family: "authbox", ExtraFamilies: []string{"sealbox"}, Topology: "ies_2role",
				DHEncoding: ir.DHEquational, PQ1Broken: true, AcceptanceEvents: []string{"RecipientAccepted"},
				RequiredGuards: []string{"decideAfterAEAD", "decideAfterVerify"}, ExpectedTrues: 2,
			},
			emit: emitAuthBox3Stage,
		},
		{
			spec: ir.ScenarioSpec{
				Name: "psk_2stage_normal", Family: "sealbox", Topology: "ies_2role",
				DHEncoding: ir.DHEquational, AllowPhase: true, Phase1Leak: "psk",
				AcceptanceEvents: []string{"PSKRecipientAccepted"}, ExpectedTrues: 3,
			},
			emit: func(p *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) { return emitPSK2Stage(p, false) },
		},
		{
			spec: ir.ScenarioSpec{
				Name: "psk_2stage_crqc_stage0", Family: "sealbox", Topology: "ies_2role",
				DHEncoding: ir.DHEquational, AllowPhase: true, Phase1Leak: "psk",
				AcceptanceEvents: []string{"PSKRecipientAccepted"}, ExpectedTrues: 3,
			},
			emit: func(p *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) { return emitPSK2Stage(p, true) },
		},
		{
			spec: ir.ScenarioSpec{
				Name: "sealbox_stream", Family: "sealbox", Topology: "sealbox_stream_4role",
				DHEncoding: ir.DHEquational, AllowPhase: true, Phase1Leak: "keyMaterial1",
				AcceptanceEvents: []string{"SealStreamOpened", "SealStreamPSKOpened", "SealStreamPSKDone"},
				ExpectedTrues:    4,
			},
			emit: emitSealBoxStream,
		},
	}
}

const pvIESDecls = `fun kdf_ck(bitstring, bitstring, bitstring, bitstring) : bitstring.
fun kdf_k(bitstring, bitstring, bitstring, bitstring) : key.
fun kdf_n(bitstring, bitstring, bitstring, bitstring) : nonce.
fun kdf_psk_final_k(bitstring, bitstring, bitstring, bitstring) : key.
fun kdf_psk_final_n(bitstring, bitstring, bitstring, bitstring) : nonce.
`

const pvSealBox2StageTemplate = `%s
(* SSA-extracted SealBox 2-stage serial cascaded KEM envelope with real Go domain constants. *)
%s
__CONST_DECL__
free payload : bitstring [private].
free aad : bitstring.

event SealBoxAccepted(bitstring).

query attacker(payload).

let Sender(pk0 : dh_pk, pk1 : kem_pk) =
  new e0 : dh_sk;
%s  let epk0 = pk_dh(e0) in
  let pkh = h3(__DOM_PKHASH__, SUITE_ID, (pk0, pk1)) in
  let h0 = h4(__DOM_H0__, (HDR2, pkh), dpk2bs(epk0), aad) in
  let ck0 = h3(__DOM_CK0__, SUITE_ID, h0) in
  let ss0 = dh(e0, pk0) in
  let ck1 = kdf_ck(__DOM_STEP__, ck0, h0, ss0) in
  let k0 = kdf_k(__DOM_STEP__, ck0, h0, ss0) in
  let n0 = kdf_n(__DOM_STEP__, ck0, h0, ss0) in
  new r1 : kem_rand;
%s  let ct1 = kem_ct(pk1, r1) in
  let ss1 = kem_ss(pk1, r1) in
  let enc0 = aead_enc(k0, n0, h0, ct1) in
  let h1 = h3(__DOM_HI__, h0, ct1) in
  let k1 = kdf_k(__DOM_STEP__, ck1, h1, ss1) in
  let n1 = kdf_n(__DOM_STEP__, ck1, h1, ss1) in
  let dem = aead_enc(k1, n1, h1, payload) in
  out(c, (epk0, enc0, dem)).

let Recipient(sk0 : dh_sk, sk1 : kem_sk) =
  in(c, (epk0 : dh_pk, enc0 : bitstring, dem : bitstring));
  let pkh = h3(__DOM_PKHASH__, SUITE_ID, (pk_dh(sk0), kem_pk_of(sk1))) in
  let h0 = h4(__DOM_H0__, (HDR2, pkh), dpk2bs(epk0), aad) in
  let ck0 = h3(__DOM_CK0__, SUITE_ID, h0) in
  let ss0 = dh(sk0, epk0) in
  let ck1 = kdf_ck(__DOM_STEP__, ck0, h0, ss0) in
  let k0 = kdf_k(__DOM_STEP__, ck0, h0, ss0) in
  let n0 = kdf_n(__DOM_STEP__, ck0, h0, ss0) in
  let ct1 = aead_dec(enc0, k0, n0, h0) in
  let ss1 = kem_dec(ct1, sk1) in
  let h1 = h3(__DOM_HI__, h0, ct1) in
  let k1 = kdf_k(__DOM_STEP__, ck1, h1, ss1) in
  let n1 = kdf_n(__DOM_STEP__, ck1, h1, ss1) in
  let pt = aead_dec(dem, k1, n1, h1) in
  event SealBoxAccepted(pt).

process
  new r_sk0 : dh_sk;
  new r_sk1 : kem_sk;
  out(c, (pk_dh(r_sk0), kem_pk_of(r_sk1)));
%s  ((!Sender(pk_dh(r_sk0), kem_pk_of(r_sk1))) | (!Recipient(r_sk0, r_sk1)))
`

const pvSealBox3StageTemplate = `%s
(* SSA-extracted SealBox 3-stage serial cascaded KEM envelope (suites 0x34/0x35). *)
%s
__CONST_DECL__
free payload : bitstring [private].
free aad : bitstring.

event SealBoxAccepted(bitstring).

query attacker(payload).

let Sender(pk0 : dh_pk, pk1 : kem_pk, pk2 : kem_pk) =
  new e0 : dh_sk;
  out(c, e0);
  let epk0 = pk_dh(e0) in
  let pkh = h3(__DOM_PKHASH__, SUITE_ID, (pk0, pk1, pk2)) in
  let h0 = h4(__DOM_H0__, (HDR2, pkh), dpk2bs(epk0), aad) in
  let ck0 = h3(__DOM_CK0__, SUITE_ID, h0) in
  let ss0 = dh(e0, pk0) in
  let ck1 = kdf_ck(__DOM_STEP__, ck0, h0, ss0) in
  let k0 = kdf_k(__DOM_STEP__, ck0, h0, ss0) in
  let n0 = kdf_n(__DOM_STEP__, ck0, h0, ss0) in
  new r1 : kem_rand;
  out(c, r1);
  let ct1 = kem_ct(pk1, r1) in
  let ss1 = kem_ss(pk1, r1) in
  let h1 = h3(__DOM_HI__, h0, ct1) in
  let ck2 = kdf_ck(__DOM_STEP__, ck1, h1, ss1) in
  let k1 = kdf_k(__DOM_STEP__, ck1, h1, ss1) in
  let n1 = kdf_n(__DOM_STEP__, ck1, h1, ss1) in
  new r2 : kem_rand;
  let ct2 = kem_ct(pk2, r2) in
  let ss2 = kem_ss(pk2, r2) in
  let enc1 = aead_enc(k1, n1, h1, ct2) in
  let enc0 = aead_enc(k0, n0, h0, (ct1, enc1)) in
  let h2v = h3(__DOM_HI__, h1, ct2) in
  let k2 = kdf_k(__DOM_STEP__, ck2, h2v, ss2) in
  let n2 = kdf_n(__DOM_STEP__, ck2, h2v, ss2) in
  let dem = aead_enc(k2, n2, h2v, payload) in
  out(c, (epk0, enc0, dem)).

let Recipient(sk0 : dh_sk, sk1 : kem_sk, sk2 : kem_sk) =
  in(c, (epk0 : dh_pk, enc0 : bitstring, dem : bitstring));
  let pkh = h3(__DOM_PKHASH__, SUITE_ID, (pk_dh(sk0), kem_pk_of(sk1), kem_pk_of(sk2))) in
  let h0 = h4(__DOM_H0__, (HDR2, pkh), dpk2bs(epk0), aad) in
  let ck0 = h3(__DOM_CK0__, SUITE_ID, h0) in
  let ss0 = dh(sk0, epk0) in
  let ck1 = kdf_ck(__DOM_STEP__, ck0, h0, ss0) in
  let k0 = kdf_k(__DOM_STEP__, ck0, h0, ss0) in
  let n0 = kdf_n(__DOM_STEP__, ck0, h0, ss0) in
  let (ct1 : bitstring, enc1 : bitstring) = aead_dec(enc0, k0, n0, h0) in
  let ss1 = kem_dec(ct1, sk1) in
  let h1 = h3(__DOM_HI__, h0, ct1) in
  let ck2 = kdf_ck(__DOM_STEP__, ck1, h1, ss1) in
  let k1 = kdf_k(__DOM_STEP__, ck1, h1, ss1) in
  let n1 = kdf_n(__DOM_STEP__, ck1, h1, ss1) in
  let ct2 = aead_dec(enc1, k1, n1, h1) in
  let ss2 = kem_dec(ct2, sk2) in
  let h2v = h3(__DOM_HI__, h1, ct2) in
  let k2 = kdf_k(__DOM_STEP__, ck2, h2v, ss2) in
  let n2 = kdf_n(__DOM_STEP__, ck2, h2v, ss2) in
  let pt = aead_dec(dem, k2, n2, h2v) in
  event SealBoxAccepted(pt).

process
  new r_sk0 : dh_sk;
  new r_sk1 : kem_sk;
  new r_sk2 : kem_sk;
  out(c, (pk_dh(r_sk0), kem_pk_of(r_sk1), kem_pk_of(r_sk2)));
  out(c, r_sk0);
  out(c, r_sk1);
  ((!Sender(pk_dh(r_sk0), kem_pk_of(r_sk1), kem_pk_of(r_sk2))) | (!Recipient(r_sk0, r_sk1, r_sk2)))
`

const pvAuthBox2StageTemplate = `%s
(* SSA-extracted AuthBox 2-stage signcryption with computeSingleBind (sha3_512(m))
   and DomainAuthBoxCtx context separation; AEAD-first guard enforced before Verify. *)
%s
__CONST_DECL__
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
  let pkh = h3(__DOM_PKHASH__, SUITE_ID, (pk0, pk1)) in
  let h0 = h4(__DOM_H0__, (HDR2, pkh), (epk0, spk(s_sk)), aad) in
  let ck0 = h3(__DOM_CK0__, SUITE_ID, h0) in
  let ss0 = dh(e0, pk0) in
  let ck1 = kdf_ck(__DOM_STEP__, ck0, h0, ss0) in
  let k0 = kdf_k(__DOM_STEP__, ck0, h0, ss0) in
  let n0 = kdf_n(__DOM_STEP__, ck0, h0, ss0) in
  new r1 : kem_rand;
  let ct1 = kem_ct(pk1, r1) in
  let ss1 = kem_ss(pk1, r1) in
  let enc0 = aead_enc(k0, n0, h0, ct1) in
  let h1 = h3(__DOM_HI__, h0, ct1) in
  let k1 = kdf_k(__DOM_STEP__, ck1, h1, ss1) in
  let n1 = kdf_n(__DOM_STEP__, ck1, h1, ss1) in
  let bind = sha3_512((__DOM_AUTHBOX_SIG__, h1, pkh, spk(s_sk), sha3_512(payload))) in
  event SenderSent(spk(s_sk), pkh, payload);
  let sig = sign((__DOM_AUTHBOX_CTX__, bind), s_sk) in
  let dem = aead_enc(k1, n1, h1, (sig, payload)) in
  out(c, (epk0, enc0, dem)).

let Recipient(s_vk : sig_pk, sk0 : dh_sk, sk1 : kem_sk) =
  in(c, (epk0 : dh_pk, enc0 : bitstring, dem : bitstring));
  let pkh = h3(__DOM_PKHASH__, SUITE_ID, (pk_dh(sk0), kem_pk_of(sk1))) in
  let h0 = h4(__DOM_H0__, (HDR2, pkh), (epk0, s_vk), aad) in
  let ck0 = h3(__DOM_CK0__, SUITE_ID, h0) in
  let ss0 = dh(sk0, epk0) in
  let ck1 = kdf_ck(__DOM_STEP__, ck0, h0, ss0) in
  let k0 = kdf_k(__DOM_STEP__, ck0, h0, ss0) in
  let n0 = kdf_n(__DOM_STEP__, ck0, h0, ss0) in
  let ct1 = aead_dec(enc0, k0, n0, h0) in
  let ss1 = kem_dec(ct1, sk1) in
  let h1 = h3(__DOM_HI__, h0, ct1) in
  let k1 = kdf_k(__DOM_STEP__, ck1, h1, ss1) in
  let n1 = kdf_n(__DOM_STEP__, ck1, h1, ss1) in
  let (sig : bitstring, pt : bitstring) = aead_dec(dem, k1, n1, h1) in
  let bind = sha3_512((__DOM_AUTHBOX_SIG__, h1, pkh, s_vk, sha3_512(pt))) in
  if verify(sig, (__DOM_AUTHBOX_CTX__, bind), s_vk) = true then
  event RecipientAccepted(s_vk, pkh, pt).

process
  new s_sk : sig_sk;
  new r_sk0 : dh_sk;
  new r_sk1 : kem_sk;
  out(c, (spk(s_sk), pk_dh(r_sk0), kem_pk_of(r_sk1)));
%s  ((!Sender(s_sk, pk_dh(r_sk0), kem_pk_of(r_sk1))) | (!Recipient(spk(s_sk), r_sk0, r_sk1)))
`

const pvAuthBox3StageTemplate = `%s
(* SSA-extracted AuthBox 3-stage signcryption (suites 0x44/0x45) with computeSingleBind
   and DomainAuthBoxCtx; signature constructor abstracts ML-DSA/SLH-DSA. *)
%s
__CONST_DECL__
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
  let pkh = h3(__DOM_PKHASH__, SUITE_ID, (pk0, pk1, pk2)) in
  let h0 = h4(__DOM_H0__, (HDR2, pkh), (epk0, spk(s_sk)), aad) in
  let ck0 = h3(__DOM_CK0__, SUITE_ID, h0) in
  let ss0 = dh(e0, pk0) in
  let ck1 = kdf_ck(__DOM_STEP__, ck0, h0, ss0) in
  let k0 = kdf_k(__DOM_STEP__, ck0, h0, ss0) in
  let n0 = kdf_n(__DOM_STEP__, ck0, h0, ss0) in
  new r1 : kem_rand;
  out(c, r1);
  let ct1 = kem_ct(pk1, r1) in
  let ss1 = kem_ss(pk1, r1) in
  let h1 = h3(__DOM_HI__, h0, ct1) in
  let ck2 = kdf_ck(__DOM_STEP__, ck1, h1, ss1) in
  let k1 = kdf_k(__DOM_STEP__, ck1, h1, ss1) in
  let n1 = kdf_n(__DOM_STEP__, ck1, h1, ss1) in
  new r2 : kem_rand;
  let ct2 = kem_ct(pk2, r2) in
  let ss2 = kem_ss(pk2, r2) in
  let enc1 = aead_enc(k1, n1, h1, ct2) in
  let enc0 = aead_enc(k0, n0, h0, (ct1, enc1)) in
  let h2v = h3(__DOM_HI__, h1, ct2) in
  let k2 = kdf_k(__DOM_STEP__, ck2, h2v, ss2) in
  let n2 = kdf_n(__DOM_STEP__, ck2, h2v, ss2) in
  let bind = sha3_512((__DOM_AUTHBOX_SIG__, h2v, pkh, spk(s_sk), sha3_512(payload))) in
  event SenderSent(spk(s_sk), pkh, payload);
  let sig = sign((__DOM_AUTHBOX_CTX__, bind), s_sk) in
  let dem = aead_enc(k2, n2, h2v, (sig, payload)) in
  out(c, (epk0, enc0, dem)).

let Recipient(s_vk : sig_pk, sk0 : dh_sk, sk1 : kem_sk, sk2 : kem_sk) =
  in(c, (epk0 : dh_pk, enc0 : bitstring, dem : bitstring));
  let pkh = h3(__DOM_PKHASH__, SUITE_ID, (pk_dh(sk0), kem_pk_of(sk1), kem_pk_of(sk2))) in
  let h0 = h4(__DOM_H0__, (HDR2, pkh), (epk0, s_vk), aad) in
  let ck0 = h3(__DOM_CK0__, SUITE_ID, h0) in
  let ss0 = dh(sk0, epk0) in
  let ck1 = kdf_ck(__DOM_STEP__, ck0, h0, ss0) in
  let k0 = kdf_k(__DOM_STEP__, ck0, h0, ss0) in
  let n0 = kdf_n(__DOM_STEP__, ck0, h0, ss0) in
  let (ct1 : bitstring, enc1 : bitstring) = aead_dec(enc0, k0, n0, h0) in
  let ss1 = kem_dec(ct1, sk1) in
  let h1 = h3(__DOM_HI__, h0, ct1) in
  let ck2 = kdf_ck(__DOM_STEP__, ck1, h1, ss1) in
  let k1 = kdf_k(__DOM_STEP__, ck1, h1, ss1) in
  let n1 = kdf_n(__DOM_STEP__, ck1, h1, ss1) in
  let ct2 = aead_dec(enc1, k1, n1, h1) in
  let ss2 = kem_dec(ct2, sk2) in
  let h2v = h3(__DOM_HI__, h1, ct2) in
  let k2 = kdf_k(__DOM_STEP__, ck2, h2v, ss2) in
  let n2 = kdf_n(__DOM_STEP__, ck2, h2v, ss2) in
  let (sig : bitstring, pt : bitstring) = aead_dec(dem, k2, n2, h2v) in
  let bind = sha3_512((__DOM_AUTHBOX_SIG__, h2v, pkh, s_vk, sha3_512(pt))) in
  if verify(sig, (__DOM_AUTHBOX_CTX__, bind), s_vk) = true then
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
(* SSA-extracted SealBox PSK 2-stage envelope: InitPSK (DomainCK0PSK) + AdvanceStage + MixPSKFinal. *)
%s
__CONST_DECL__
free payload : bitstring [private].
free psk : bitstring [private].
free aad : bitstring.

event PSKSenderSent(bitstring, bitstring).
event PSKRecipientStage0Passed(bitstring).
event PSKRecipientAccepted(bitstring, bitstring).

query attacker(payload).
query pkh : bitstring; event(PSKRecipientStage0Passed(pkh)) ==> event(PSKSenderSent(pkh, payload)).
query pkh : bitstring, m : bitstring; event(PSKRecipientAccepted(pkh, m)) ==> event(PSKSenderSent(pkh, m)).

let Sender(pk0 : dh_pk, pk1 : kem_pk) =
  new e0 : dh_sk;
%s  let epk0 = pk_dh(e0) in
  let pkh = h3(__DOM_PKHASH__, SUITE_ID, (pk0, pk1)) in
  let h0 = h4(__DOM_H0__, (HDR2, pkh), dpk2bs(epk0), aad) in
  let ck0 = h4(__DOM_CK0_PSK__, SUITE_ID, h0, psk) in
  let ss0 = dh(e0, pk0) in
  let ck1 = kdf_ck(__DOM_STEP__, ck0, h0, ss0) in
  let k0 = kdf_k(__DOM_STEP__, ck0, h0, ss0) in
  let n0 = kdf_n(__DOM_STEP__, ck0, h0, ss0) in
  new r1 : kem_rand;
  let ct1 = kem_ct(pk1, r1) in
  let ss1 = kem_ss(pk1, r1) in
  let enc0 = aead_enc(k0, n0, h0, ct1) in
  let h1 = h3(__DOM_HI__, h0, ct1) in
  let ck2 = kdf_ck(__DOM_STEP__, ck1, h1, ss1) in
  let kf = kdf_psk_final_k(__DOM_PSK_FINAL__, ck2, h1, psk) in
  let nf = kdf_psk_final_n(__DOM_PSK_FINAL__, ck2, h1, psk) in
  event PSKSenderSent(pkh, payload);
  let dem = aead_enc(kf, nf, h1, payload) in
  out(c, (epk0, enc0, dem)).

let Recipient(sk0 : dh_sk, sk1 : kem_sk) =
  in(c, (epk0 : dh_pk, enc0 : bitstring, dem : bitstring));
  let pkh = h3(__DOM_PKHASH__, SUITE_ID, (pk_dh(sk0), kem_pk_of(sk1))) in
  let h0 = h4(__DOM_H0__, (HDR2, pkh), dpk2bs(epk0), aad) in
  let ck0 = h4(__DOM_CK0_PSK__, SUITE_ID, h0, psk) in
  let ss0 = dh(sk0, epk0) in
  let ck1 = kdf_ck(__DOM_STEP__, ck0, h0, ss0) in
  let k0 = kdf_k(__DOM_STEP__, ck0, h0, ss0) in
  let n0 = kdf_n(__DOM_STEP__, ck0, h0, ss0) in
  let ct1 = aead_dec(enc0, k0, n0, h0) in
  event PSKRecipientStage0Passed(pkh);
  let ss1 = kem_dec(ct1, sk1) in
  let h1 = h3(__DOM_HI__, h0, ct1) in
  let ck2 = kdf_ck(__DOM_STEP__, ck1, h1, ss1) in
  let kf = kdf_psk_final_k(__DOM_PSK_FINAL__, ck2, h1, psk) in
  let nf = kdf_psk_final_n(__DOM_PSK_FINAL__, ck2, h1, psk) in
  let pt = aead_dec(dem, kf, nf, h1) in
  event PSKRecipientAccepted(pkh, pt).

process
  new r_sk0 : dh_sk;
  new r_sk1 : kem_sk;
  out(c, (pk_dh(r_sk0), kem_pk_of(r_sk1)));
%s  ((!Sender(pk_dh(r_sk0), kem_pk_of(r_sk1))) | (!Recipient(r_sk0, r_sk1)) | (phase 1; out(c, psk)))
`

func iesCoreDomains(sealFam *ir.FamilyIR) (map[string]string, error) {
	return requireDomains(sealFam, "pkhash", "h0", "ck0", "hi", "step")
}

func emitSealBox2Stage(prog *ir.ProgramIR, leakStage0, leakStage1 bool) (string, error) {
	sealFam, err := requireFamily(prog, "sealbox")
	if err != nil {
		return "", err
	}
	if err := verifyIESContract(sealFam, false, false); err != nil {
		return "", err
	}
	dc, err := iesCoreDomains(sealFam)
	if err != nil {
		return "", err
	}
	var leakStatic, leakEph0, leakEph1 string
	if leakStage0 {
		leakStatic += "  out(c, r_sk0);\n"
		leakEph0 = "  out(c, e0);\n"
	}
	if leakStage1 {
		leakStatic += "  out(c, r_sk1);\n"
		leakEph1 = "  out(c, r1);\n"
	}
	hdr := pvExtraHeader("SealBox 2-stage serial cascaded KEM envelope", pvDHStandardDecl, sealFam.GoFiles)
	body := fmt.Sprintf(pvSealBox2StageTemplate, hdr, pvIESDecls, leakEph0, leakEph1, leakStatic)
	return replaceIESCore(body, dc, "SUITE_ID", "HDR2"), nil
}

func emitSealBox3Stage(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	sealFam, err := requireFamily(prog, "sealbox")
	if err != nil {
		return "", err
	}
	if err := verifyIESContract(sealFam, false, false); err != nil {
		return "", err
	}
	dc, err := iesCoreDomains(sealFam)
	if err != nil {
		return "", err
	}
	hdr := pvExtraHeader("SealBox 3-stage serial cascaded KEM envelope", pvDHStandardDecl, sealFam.GoFiles)
	body := fmt.Sprintf(pvSealBox3StageTemplate, hdr, pvIESDecls)
	return replaceIESCore(body, dc, "SUITE_ID", "HDR2"), nil
}

func emitAuthBox2Stage(prog *ir.ProgramIR, leakStage0 bool) (string, error) {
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
	dc, err := iesCoreDomains(sealFam)
	if err != nil {
		return "", err
	}
	ac, err := requireDomains(authFam, "authbox_sig", "authbox_ctx")
	if err != nil {
		return "", err
	}
	var leakStatic, leakEph0 string
	if leakStage0 {
		leakStatic = "  out(c, r_sk0);\n"
		leakEph0 = "  out(c, e0);\n"
	}
	hdr := pvExtraHeader("AuthBox 2-stage inside-bound signcryption", pvDHStandardDecl, sealFam.GoFiles, authFam.GoFiles)
	body := fmt.Sprintf(pvAuthBox2StageTemplate, hdr, pvIESDecls, leakEph0, leakStatic)
	return replaceAuthBoxIES(body, dc, ac), nil
}

func emitAuthBox3Stage(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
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
	dc, err := iesCoreDomains(sealFam)
	if err != nil {
		return "", err
	}
	ac, err := requireDomains(authFam, "authbox_sig", "authbox_ctx")
	if err != nil {
		return "", err
	}
	hdr := pvExtraHeader("AuthBox 3-stage inside-bound signcryption", pvDHStandardDecl, sealFam.GoFiles, authFam.GoFiles)
	body := fmt.Sprintf(pvAuthBox3StageTemplate, hdr, pvIESDecls)
	return replaceAuthBoxIES(body, dc, ac), nil
}

func emitPSK2Stage(prog *ir.ProgramIR, leakStage0 bool) (string, error) {
	sealFam, err := requireFamily(prog, "sealbox")
	if err != nil {
		return "", err
	}
	if err := verifyIESContract(sealFam, true, false); err != nil {
		return "", err
	}
	dc, err := requireDomains(sealFam, "pkhash", "h0", "ck0_psk", "hi", "step", "psk_final")
	if err != nil {
		return "", err
	}
	var leakStatic, leakEph0 string
	if leakStage0 {
		leakStatic = "  out(c, r_sk0);\n"
		leakEph0 = "  out(c, e0);\n"
	}
	hdr := pvExtraHeader("SealBox PSK 2-stage envelope", pvDHStandardDecl, sealFam.GoFiles)
	body := fmt.Sprintf(pvPSK2StageTemplate, hdr, pvIESDecls, leakEph0, leakStatic)
	return strings.NewReplacer(
		"__CONST_DECL__", ir.ConstDecl(
			dc["pkhash"], dc["h0"], dc["ck0_psk"], dc["hi"], dc["step"], dc["psk_final"],
			"SUITE_ID", "HDR2",
		),
		"__DOM_PKHASH__", dc["pkhash"],
		"__DOM_H0__", dc["h0"],
		"__DOM_CK0_PSK__", dc["ck0_psk"],
		"__DOM_HI__", dc["hi"],
		"__DOM_STEP__", dc["step"],
		"__DOM_PSK_FINAL__", dc["psk_final"],
	).Replace(body), nil
}

func replaceIESCore(body string, dc map[string]string, extras ...string) string {
	consts := append([]string{dc["pkhash"], dc["h0"], dc["ck0"], dc["hi"], dc["step"]}, extras...)
	return strings.NewReplacer(
		"__CONST_DECL__", ir.ConstDecl(consts...),
		"__DOM_PKHASH__", dc["pkhash"],
		"__DOM_H0__", dc["h0"],
		"__DOM_CK0__", dc["ck0"],
		"__DOM_HI__", dc["hi"],
		"__DOM_STEP__", dc["step"],
	).Replace(body)
}

func replaceAuthBoxIES(body string, dc, ac map[string]string) string {
	consts := []string{
		dc["pkhash"], dc["h0"], dc["ck0"], dc["hi"], dc["step"],
		ac["authbox_sig"], ac["authbox_ctx"], "SUITE_ID", "HDR2",
	}
	return strings.NewReplacer(
		"__CONST_DECL__", ir.ConstDecl(consts...),
		"__DOM_PKHASH__", dc["pkhash"],
		"__DOM_H0__", dc["h0"],
		"__DOM_CK0__", dc["ck0"],
		"__DOM_HI__", dc["hi"],
		"__DOM_STEP__", dc["step"],
		"__DOM_AUTHBOX_SIG__", ac["authbox_sig"],
		"__DOM_AUTHBOX_CTX__", ac["authbox_ctx"],
	).Replace(body)
}
