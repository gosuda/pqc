package emit

import (
	"fmt"
	"strings"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/ir"
)

const pvSealBoxStreamTemplate = `%s
(* SSA-extracted SealBox OAE2 STREAM model (ModeStream + ModeStreamPSK):
   - SenderAnon / RecipientAnon: anonymous ModeStream confidentiality (pt_anon).
   - SenderPSK / RecipientPSK: ModeStreamPSK with SealHeader -> DeriveStreamRoot ->
     InitStreamState -> Data -> Rekey (rotateKeyMaterial) -> Final -> EOF check,
     proving phase-1 post-rekey forward secrecy (pt_psk_e0), injective ordering
     (SealStreamPSKOpened ==> SealStreamPSKSent), and truncation resistance (SealStreamPSKDone). *)
type stream_material.

fun kdf_ck(bitstring, bitstring, bitstring, bitstring) : bitstring.
fun kdf_k(bitstring, bitstring, bitstring, bitstring) : key.
fun kdf_n(bitstring, bitstring, bitstring, bitstring) : nonce.
fun kdf_psk_final_ck(bitstring, bitstring, bitstring, bitstring) : bitstring.
fun derive_stream_root(bitstring, bitstring, bitstring) : bitstring.
fun streamInit(bitstring, bitstring, bitstring) : stream_material.
fun streamRekey(bitstring, key, bitstring, bitstring, bitstring) : stream_material.
fun streamKeyOf(stream_material) : key.
fun streamNoncePrefixOf(stream_material) : bitstring.
fun frameNonce(bitstring, bitstring, bitstring) : nonce.
fun payloadLength(bitstring) : bitstring.

__CONST_DECL__
free leak_ch : channel [private].
free psk : bitstring [private].
free pt_anon : bitstring [private].
free pt_psk_e0 : bitstring [private].
free pt_psk_e1 : bitstring [private].
free userAAD : bitstring.

event SealStreamOpened(bitstring, bitstring).
event SealStreamPSKSent(bitstring, bitstring, bitstring, bitstring).
event SealStreamPSKOpened(bitstring, bitstring, bitstring, bitstring).
event SealStreamPSKFinalSent(bitstring, bitstring, bitstring, bitstring).
event SealStreamPSKDone(bitstring, bitstring, bitstring, bitstring).

query attacker(pt_anon).
query attacker(pt_psk_e0).
query pkh : bitstring, ep : bitstring, sq : bitstring, m : bitstring;
  inj-event(SealStreamPSKOpened(pkh, ep, sq, m)) ==> inj-event(SealStreamPSKSent(pkh, ep, sq, m)).
query pkh : bitstring, ep : bitstring, sq : bitstring, m : bitstring;
  event(SealStreamPSKDone(pkh, ep, sq, m)) ==> event(SealStreamPSKFinalSent(pkh, ep, sq, m)).

let SenderAnon(pk0 : dh_pk, pk1 : kem_pk) =
  new e0 : dh_sk;
  let epk0 = pk_dh(e0) in
  let pkh = h3(__DOM_PKHASH__, SUITE_ID, (pk0, pk1)) in
  let h0 = h4(__DOM_H0__, (HDR_STREAM, pkh, CHUNK_SIZE), dpk2bs(epk0), userAAD) in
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
  let ck2 = kdf_ck(__DOM_STEP__, ck1, h1, ss1) in
  let streamHeader = (HDR_STREAM, epk0, enc0, CHUNK_SIZE) in
  let streamKey = derive_stream_root(__DOM_STREAM__, ck2, h1) in
  let keyMaterial0 = streamInit(__AEAD_INIT__, streamHeader, streamKey) in
  let key0 = streamKeyOf(keyMaterial0) in
  let noncePrefix0 = streamNoncePrefixOf(keyMaterial0) in
  let lengthFinal = payloadLength(pt_anon) in
  let nonceFinal = frameNonce(noncePrefix0, SEQ0, FT_FINAL) in
  let aadFinal = (EPOCH0, SEQ0, FT_FINAL, lengthFinal, streamHeader, userAAD) in
  let ctFinal = aead_enc(key0, nonceFinal, (__AEAD_CTX__, aadFinal), pt_anon) in
  out(c, (epk0, enc0, lengthFinal, ctFinal, EMPTY_TAIL)).

let RecipientAnon(sk0 : dh_sk, sk1 : kem_sk) =
  in(c, (epk0 : dh_pk, enc0 : bitstring, lengthFinal : bitstring, ctFinal : bitstring, tail : bitstring));
  let pkh = h3(__DOM_PKHASH__, SUITE_ID, (pk_dh(sk0), kem_pk_of(sk1))) in
  let h0 = h4(__DOM_H0__, (HDR_STREAM, pkh, CHUNK_SIZE), dpk2bs(epk0), userAAD) in
  let ck0 = h3(__DOM_CK0__, SUITE_ID, h0) in
  let ss0 = dh(sk0, epk0) in
  let ck1 = kdf_ck(__DOM_STEP__, ck0, h0, ss0) in
  let k0 = kdf_k(__DOM_STEP__, ck0, h0, ss0) in
  let n0 = kdf_n(__DOM_STEP__, ck0, h0, ss0) in
  let ct1 = aead_dec(enc0, k0, n0, h0) in
  let ss1 = kem_dec(ct1, sk1) in
  let h1 = h3(__DOM_HI__, h0, ct1) in
  let ck2 = kdf_ck(__DOM_STEP__, ck1, h1, ss1) in
  let streamHeader = (HDR_STREAM, epk0, enc0, CHUNK_SIZE) in
  let streamKey = derive_stream_root(__DOM_STREAM__, ck2, h1) in
  let keyMaterial0 = streamInit(__AEAD_INIT__, streamHeader, streamKey) in
  let key0 = streamKeyOf(keyMaterial0) in
  let noncePrefix0 = streamNoncePrefixOf(keyMaterial0) in
  let nonceFinal = frameNonce(noncePrefix0, SEQ0, FT_FINAL) in
  let aadFinal = (EPOCH0, SEQ0, FT_FINAL, lengthFinal, streamHeader, userAAD) in
  let ptAnon = aead_dec(ctFinal, key0, nonceFinal, (__AEAD_CTX__, aadFinal)) in
  if tail = EMPTY_TAIL then
  event SealStreamOpened(pkh, ptAnon).

let SenderPSK(pk0 : dh_pk, pk1 : kem_pk) =
  new e0 : dh_sk;
  let epk0 = pk_dh(e0) in
  let pkh = h3(__DOM_PKHASH__, SUITE_ID, (pk0, pk1)) in
  let h0 = h4(__DOM_H0__, (HDR_STREAM_PSK, pkh, CHUNK_SIZE), dpk2bs(epk0), userAAD) in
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
  let ckFinal = kdf_psk_final_ck(__DOM_PSK_FINAL__, ck2, h1, psk) in
  let streamHeader = (HDR_STREAM_PSK, epk0, enc0, CHUNK_SIZE) in
  let streamKey = derive_stream_root(__DOM_STREAM__, ckFinal, h1) in
  let keyMaterial0 = streamInit(__AEAD_INIT__, streamHeader, streamKey) in
  let key0 = streamKeyOf(keyMaterial0) in
  let noncePrefix0 = streamNoncePrefixOf(keyMaterial0) in
  out(c, (epk0, enc0));

  let lengthData = payloadLength(pt_psk_e0) in
  let nonceData = frameNonce(noncePrefix0, SEQ0, FT_DATA) in
  let aadData = (EPOCH0, SEQ0, FT_DATA, lengthData, streamHeader, userAAD) in
  let ctData = aead_enc(key0, nonceData, (__AEAD_CTX__, aadData), pt_psk_e0) in
  event SealStreamPSKSent(pkh, EPOCH0, SEQ0, pt_psk_e0);
  out(c, (FT_DATA, lengthData, ctData));

  let nonceRekey = frameNonce(noncePrefix0, SEQ1, FT_REKEY) in
  let aadRekey = (EPOCH0, SEQ1, FT_REKEY, ZERO_LENGTH) in
  let ctRekey = aead_enc(key0, nonceRekey, (__AEAD_CTX__, aadRekey), EMPTY_PAYLOAD) in
  out(c, (FT_REKEY, ZERO_LENGTH, ctRekey));
  let keyMaterial1 = streamRekey(__AEAD_REKEY__, key0, noncePrefix0, EPOCH0, SEQ1) in
  let key1 = streamKeyOf(keyMaterial1) in
  let noncePrefix1 = streamNoncePrefixOf(keyMaterial1) in

  let lengthFinal = payloadLength(pt_psk_e1) in
  let nonceFinal = frameNonce(noncePrefix1, SEQ0, FT_FINAL) in
  let aadFinal = (EPOCH1, SEQ0, FT_FINAL, lengthFinal) in
  let ctFinal = aead_enc(key1, nonceFinal, (__AEAD_CTX__, aadFinal), pt_psk_e1) in
  event SealStreamPSKFinalSent(pkh, EPOCH1, SEQ0, pt_psk_e1);
  out(c, (FT_FINAL, lengthFinal, ctFinal, EMPTY_TAIL));
  out(leak_ch, keyMaterial1).

let RecipientPSK(sk0 : dh_sk, sk1 : kem_sk) =
  in(c, (epk0 : dh_pk, enc0 : bitstring));
  let pkh = h3(__DOM_PKHASH__, SUITE_ID, (pk_dh(sk0), kem_pk_of(sk1))) in
  let h0 = h4(__DOM_H0__, (HDR_STREAM_PSK, pkh, CHUNK_SIZE), dpk2bs(epk0), userAAD) in
  let ck0 = h4(__DOM_CK0_PSK__, SUITE_ID, h0, psk) in
  let ss0 = dh(sk0, epk0) in
  let ck1 = kdf_ck(__DOM_STEP__, ck0, h0, ss0) in
  let k0 = kdf_k(__DOM_STEP__, ck0, h0, ss0) in
  let n0 = kdf_n(__DOM_STEP__, ck0, h0, ss0) in
  let ct1 = aead_dec(enc0, k0, n0, h0) in
  let ss1 = kem_dec(ct1, sk1) in
  let h1 = h3(__DOM_HI__, h0, ct1) in
  let ck2 = kdf_ck(__DOM_STEP__, ck1, h1, ss1) in
  let ckFinal = kdf_psk_final_ck(__DOM_PSK_FINAL__, ck2, h1, psk) in
  let streamHeader = (HDR_STREAM_PSK, epk0, enc0, CHUNK_SIZE) in
  let streamKey = derive_stream_root(__DOM_STREAM__, ckFinal, h1) in
  let keyMaterial0 = streamInit(__AEAD_INIT__, streamHeader, streamKey) in
  let key0 = streamKeyOf(keyMaterial0) in
  let noncePrefix0 = streamNoncePrefixOf(keyMaterial0) in

  in(c, (=FT_DATA, lengthData : bitstring, ctData : bitstring));
  let nonceData = frameNonce(noncePrefix0, SEQ0, FT_DATA) in
  let aadData = (EPOCH0, SEQ0, FT_DATA, lengthData, streamHeader, userAAD) in
  let ptData = aead_dec(ctData, key0, nonceData, (__AEAD_CTX__, aadData)) in
  if lengthData = payloadLength(ptData) then
  event SealStreamPSKOpened(pkh, EPOCH0, SEQ0, ptData);

  in(c, (=FT_REKEY, =ZERO_LENGTH, ctRekey : bitstring));
  let nonceRekey = frameNonce(noncePrefix0, SEQ1, FT_REKEY) in
  let aadRekey = (EPOCH0, SEQ1, FT_REKEY, ZERO_LENGTH) in
  let ptRekey = aead_dec(ctRekey, key0, nonceRekey, (__AEAD_CTX__, aadRekey)) in
  if ptRekey = EMPTY_PAYLOAD then
  let keyMaterial1 = streamRekey(__AEAD_REKEY__, key0, noncePrefix0, EPOCH0, SEQ1) in
  let key1 = streamKeyOf(keyMaterial1) in
  let noncePrefix1 = streamNoncePrefixOf(keyMaterial1) in

  in(c, (=FT_FINAL, lengthFinal : bitstring, ctFinal : bitstring, tail : bitstring));
  let nonceFinal = frameNonce(noncePrefix1, SEQ0, FT_FINAL) in
  let aadFinal = (EPOCH1, SEQ0, FT_FINAL, lengthFinal) in
  let ptFinal = aead_dec(ctFinal, key1, nonceFinal, (__AEAD_CTX__, aadFinal)) in
  if tail = EMPTY_TAIL then
  if lengthFinal = payloadLength(ptFinal) then
  event SealStreamPSKDone(pkh, EPOCH1, SEQ0, ptFinal).

process
  new r_sk0 : dh_sk;
  new r_sk1 : kem_sk;
  out(c, (pk_dh(r_sk0), kem_pk_of(r_sk1)));
  (
    (!SenderAnon(pk_dh(r_sk0), kem_pk_of(r_sk1))) |
    (!RecipientAnon(r_sk0, r_sk1)) |
    SenderPSK(pk_dh(r_sk0), kem_pk_of(r_sk1)) |
    RecipientPSK(r_sk0, r_sk1) |
    (in(leak_ch, km1 : stream_material); (phase 1; out(c, km1)))
  )
`

func emitSealBoxStream(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	sealFam, err := requireFamily(prog, "sealbox")
	if err != nil {
		return "", err
	}
	if err := verifyIESContract(sealFam, true, true); err != nil {
		return "", err
	}
	dc, err := requireDomains(sealFam,
		"pkhash", "h0", "ck0", "ck0_psk", "hi", "step", "psk_final", "stream",
		"aead_commit.stream_init", "aead_commit.stream_rekey", "aead_commit.stream_ctx",
	)
	if err != nil {
		return "", err
	}
	consts := []string{
		dc["pkhash"], dc["h0"], dc["ck0"], dc["ck0_psk"], dc["hi"], dc["step"], dc["psk_final"], dc["stream"],
		dc["aead_commit.stream_init"], dc["aead_commit.stream_rekey"], dc["aead_commit.stream_ctx"],
		"SUITE_ID", "HDR_STREAM", "HDR_STREAM_PSK", "CHUNK_SIZE",
		"EPOCH0", "EPOCH1", "SEQ0", "SEQ1", "FT_DATA", "FT_REKEY", "FT_FINAL",
		"ZERO_LENGTH", "EMPTY_PAYLOAD", "EMPTY_TAIL",
	}
	hdr := pvExtraHeader("SealBox OAE2 STREAM anonymous and PSK modes", pvDHStandardDecl, sealFam.GoFiles)
	return strings.NewReplacer(
		"__CONST_DECL__", ir.ConstDecl(consts...),
		"__DOM_PKHASH__", dc["pkhash"],
		"__DOM_H0__", dc["h0"],
		"__DOM_CK0__", dc["ck0"],
		"__DOM_CK0_PSK__", dc["ck0_psk"],
		"__DOM_HI__", dc["hi"],
		"__DOM_STEP__", dc["step"],
		"__DOM_PSK_FINAL__", dc["psk_final"],
		"__DOM_STREAM__", dc["stream"],
		"__AEAD_INIT__", dc["aead_commit.stream_init"],
		"__AEAD_REKEY__", dc["aead_commit.stream_rekey"],
		"__AEAD_CTX__", dc["aead_commit.stream_ctx"],
	).Replace(fmt.Sprintf(pvSealBoxStreamTemplate, hdr)), nil
}
