package emit

import (
	"fmt"
	"strings"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/ir"
)

func authBoxStreamEmitters() []scenarioEmitter {
	return []scenarioEmitter{
		{
			spec: ir.ScenarioSpec{
				Name: "authbox_stream_chunks", Family: "authbox_stream", ExtraFamilies: []string{"sealbox"}, Topology: "authstream_chunks",
				DHEncoding:       ir.DHNone,
				AcceptanceEvents: []string{"RecipientChunkAccepted", "RecipientFinalAccepted"},
				ExpectedTrues:    5,
			},
			emit: emitAuthBoxStreamChunks,
		},
		{
			spec: ir.ScenarioSpec{
				Name: "authbox_stream_rekey_fs", Family: "authbox_stream", ExtraFamilies: []string{"sealbox"}, Topology: "authstream_rekey_fs",
				DHEncoding: ir.DHNone, AllowPhase: true, Phase1Leak: "km1",
				AcceptanceEvents: []string{"RecipientEpoch1Accepted"},
				ExpectedTrues:    2,
			},
			emit: emitAuthBoxStreamRekeyFS,
		},
		{
			spec: ir.ScenarioSpec{
				Name: "authbox_stream_direct_rekey", Family: "authbox_stream", ExtraFamilies: []string{"sealbox"}, Topology: "authstream_rekey",
				DHEncoding:       ir.DHNone,
				AcceptanceEvents: []string{"DataAccepted", "RekeyAccepted", "FinalAccepted"},
				ExpectedTrues:    4,
			},
			emit: func(p *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) { return emitAuthBoxStreamRekey(p, false) },
		},
		{
			spec: ir.ScenarioSpec{
				Name: "authbox_stream_delegate_rekey", Family: "authbox_stream", ExtraFamilies: []string{"sealbox"}, Topology: "authstream_rekey",
				DHEncoding:       ir.DHNone,
				AcceptanceEvents: []string{"DelegateAccepted", "DataAccepted", "RekeyAccepted", "FinalAccepted"},
				ExpectedTrues:    4,
			},
			emit: func(p *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) { return emitAuthBoxStreamRekey(p, true) },
		},
	}
}

const pvAuthBoxStreamChunksTemplate = `%s
(* SSA-extracted AuthBox delegated OAE2 stream chunks model:
   FT_DELEGATE = SEQ0 (first frame binds streamHeader + userAAD), FT_DATA = SEQ1/SEQ2,
   FT_FINAL = SEQ3; binds hFinal, streamHeader, EPOCH0, SIG_ALG, pkHash, and DOM_STREAM_CTX. *)
type stream_material.

fun streamInit(bitstring, bitstring, bitstring) : stream_material.
fun streamKeyOf(stream_material) : key.
fun streamNoncePrefixOf(stream_material) : bitstring.
fun frameNonce(bitstring, bitstring, bitstring) : nonce.

free m0 : bitstring [private].
free m1 : bitstring [private].
free m2 : bitstring [private].
free userAAD : bitstring.

__CONST_DECL__

event SenderChunk(sig_pk, bitstring, bitstring).
event SenderFinal(sig_pk, bitstring, bitstring, bitstring).
event RecipientAEADOK(bitstring).
event RecipientChunkAccepted(sig_pk, bitstring, bitstring).
event RecipientFinalAccepted(sig_pk, bitstring, bitstring, bitstring).

query attacker(m0).
query attacker(m2).
query vk : sig_pk, s : bitstring, m : bitstring;
  event(RecipientChunkAccepted(vk, s, m)) ==> event(RecipientAEADOK(s)).
query vk : sig_pk, s : bitstring, m : bitstring;
  event(RecipientChunkAccepted(vk, s, m)) ==> event(SenderChunk(vk, s, m)).
query vk : sig_pk, x0 : bitstring, x1 : bitstring, x2 : bitstring;
  event(RecipientFinalAccepted(vk, x0, x1, x2)) ==> event(SenderFinal(vk, x0, x1, x2)).

let Sender(s_sk : sig_sk, pk1 : kem_pk, streamHeader : bitstring, hFinal : bitstring) =
  new r1 : kem_rand;
  let ct1 = kem_ct(pk1, r1) in
  let ss1 = kem_ss(pk1, r1) in
  let pkHash = kpk2bs(pk1) in
  let km0 = streamInit(__DOM_AEAD_STREAM_INIT__, streamHeader, ss1) in
  let k_st = streamKeyOf(km0) in
  let np0 = streamNoncePrefixOf(km0) in
  let ch0 = sha3_512((__DOM_STREAM_INIT__, hFinal, pkHash, spk(s_sk), sha3_512(userAAD))) in

  (* Ephemeral delegation frame: FT_DELEGATE = SEQ0 *)
  new eph_sk : sig_sk;
  let d_dig = sha3_512((__DOM_STREAM_DELEG__, ch0, hFinal, pkHash, spk(s_sk), SIG_ALG, spk(eph_sk))) in
  let sig_d = sign((__DOM_STREAM_DELEG_SIG__, d_dig), s_sk) in
  let aad_del = (EPOCH0, SEQ0, FT_DELEGATE, streamHeader, userAAD) in
  let c_del = aead_enc(k_st, frameNonce(np0, SEQ0, FT_DELEGATE), (__DOM_STREAM_CTX__, aad_del), (SIG_ALG, spk(eph_sk), sig_d)) in
  let ch_d = sha3_512((__DOM_STREAM_CHAIN__, ch0, d_dig, sig_d)) in

  (* Chunk 0: FT_DATA = SEQ1 *)
  let dig0 = sha3_512((__DOM_CHUNK_MSG__, ch_d, CHUNK0, FT_DATA, sha3_512(m0))) in
  let sig0 = sign((__DOM_CHUNK_SIG__, dig0), eph_sk) in
  event SenderChunk(spk(s_sk), SEQ1, m0);
  let c0 = aead_enc(k_st, frameNonce(np0, SEQ1, FT_DATA), (__DOM_STREAM_CTX__, (EPOCH0, SEQ1, FT_DATA)), (sig0, m0)) in
  let ch1 = sha3_512((__DOM_STREAM_CHAIN__, ch_d, sig0)) in

  (* Chunk 1: FT_DATA = SEQ2 *)
  let dig1 = sha3_512((__DOM_CHUNK_MSG__, ch1, CHUNK1, FT_DATA, sha3_512(m1))) in
  let sig1 = sign((__DOM_CHUNK_SIG__, dig1), eph_sk) in
  event SenderChunk(spk(s_sk), SEQ2, m1);
  let c1 = aead_enc(k_st, frameNonce(np0, SEQ2, FT_DATA), (__DOM_STREAM_CTX__, (EPOCH0, SEQ2, FT_DATA)), (sig1, m1)) in
  let ch2 = sha3_512((__DOM_STREAM_CHAIN__, ch1, sig1)) in

  (* Final Chunk 2: FT_FINAL = SEQ3 *)
  let dig2 = sha3_512((__DOM_CHUNK_MSG__, ch2, CHUNK2, FT_FINAL, sha3_512(m2))) in
  let sig2 = sign((__DOM_CHUNK_SIG__, dig2), eph_sk) in
  event SenderChunk(spk(s_sk), SEQ3, m2);
  event SenderFinal(spk(s_sk), m0, m1, m2);
  let c2 = aead_enc(k_st, frameNonce(np0, SEQ3, FT_FINAL), (__DOM_STREAM_CTX__, (EPOCH0, SEQ3, FT_FINAL)), (sig2, m2)) in
  out(c, (ct1, c_del, c0, c1, c2)).

let Recipient(s_vk : sig_pk, sk1 : kem_sk, streamHeader : bitstring, hFinal : bitstring) =
  in(c, (ct1 : bitstring, c_del : bitstring, c0 : bitstring, c1 : bitstring, c2 : bitstring));
  let pk1 = kem_pk_of(sk1) in
  let ss1 = kem_dec(ct1, sk1) in
  let pkHash = kpk2bs(pk1) in
  let km0 = streamInit(__DOM_AEAD_STREAM_INIT__, streamHeader, ss1) in
  let k_st = streamKeyOf(km0) in
  let np0 = streamNoncePrefixOf(km0) in
  let ch0 = sha3_512((__DOM_STREAM_INIT__, hFinal, pkHash, s_vk, sha3_512(userAAD))) in

  (* AEAD-first verification for FrameDelegate (SEQ0) *)
  let aad_del = (EPOCH0, SEQ0, FT_DELEGATE, streamHeader, userAAD) in
  let (=SIG_ALG, eph_vk : sig_pk, sig_d : bitstring) = aead_dec(c_del, k_st, frameNonce(np0, SEQ0, FT_DELEGATE), (__DOM_STREAM_CTX__, aad_del)) in
  let d_dig = sha3_512((__DOM_STREAM_DELEG__, ch0, hFinal, pkHash, s_vk, SIG_ALG, eph_vk)) in
  if verify(sig_d, (__DOM_STREAM_DELEG_SIG__, d_dig), s_vk) = true then
  let ch_d = sha3_512((__DOM_STREAM_CHAIN__, ch0, d_dig, sig_d)) in

  (* AEAD-first verification for Chunk 0 (SEQ1) *)
  let (sig0 : bitstring, pt0 : bitstring) = aead_dec(c0, k_st, frameNonce(np0, SEQ1, FT_DATA), (__DOM_STREAM_CTX__, (EPOCH0, SEQ1, FT_DATA))) in
  event RecipientAEADOK(SEQ1);
  let dig0 = sha3_512((__DOM_CHUNK_MSG__, ch_d, CHUNK0, FT_DATA, sha3_512(pt0))) in
  if verify(sig0, (__DOM_CHUNK_SIG__, dig0), eph_vk) = true then
  event RecipientChunkAccepted(s_vk, SEQ1, pt0);
  let ch1 = sha3_512((__DOM_STREAM_CHAIN__, ch_d, sig0)) in

  (* AEAD-first verification for Chunk 1 (SEQ2) *)
  let (sig1 : bitstring, pt1 : bitstring) = aead_dec(c1, k_st, frameNonce(np0, SEQ2, FT_DATA), (__DOM_STREAM_CTX__, (EPOCH0, SEQ2, FT_DATA))) in
  event RecipientAEADOK(SEQ2);
  let dig1 = sha3_512((__DOM_CHUNK_MSG__, ch1, CHUNK1, FT_DATA, sha3_512(pt1))) in
  if verify(sig1, (__DOM_CHUNK_SIG__, dig1), eph_vk) = true then
  event RecipientChunkAccepted(s_vk, SEQ2, pt1);
  let ch2 = sha3_512((__DOM_STREAM_CHAIN__, ch1, sig1)) in

  (* AEAD-first verification for Final Chunk 2 (SEQ3) *)
  let (sig2 : bitstring, pt2 : bitstring) = aead_dec(c2, k_st, frameNonce(np0, SEQ3, FT_FINAL), (__DOM_STREAM_CTX__, (EPOCH0, SEQ3, FT_FINAL))) in
  event RecipientAEADOK(SEQ3);
  let dig2 = sha3_512((__DOM_CHUNK_MSG__, ch2, CHUNK2, FT_FINAL, sha3_512(pt2))) in
  if verify(sig2, (__DOM_CHUNK_SIG__, dig2), eph_vk) = true then
  event RecipientChunkAccepted(s_vk, SEQ3, pt2);
  event RecipientFinalAccepted(s_vk, pt0, pt1, pt2).

process
  new s_sk : sig_sk;
  new r_sk1 : kem_sk;
  new streamHeader : bitstring;
  new hFinal : bitstring;
  out(c, (spk(s_sk), kem_pk_of(r_sk1), streamHeader, hFinal));
  ((!Sender(s_sk, kem_pk_of(r_sk1), streamHeader, hFinal)) | (!Recipient(spk(s_sk), r_sk1, streamHeader, hFinal)))
`

const pvAuthBoxStreamRekeyFSTemplate = `%s
(* SSA-extracted AuthBox symmetric rekey forward-secrecy model:
   binds streamInit, streamRekey, frameNonce, EPOCH0/EPOCH1, SEQ0/SEQ1, hFinal,
   streamHeader, and DOM_STREAM_CTX; phase 1 compromises post-rekey keyMaterial1. *)
type stream_material.

fun streamInit(bitstring, bitstring, bitstring) : stream_material.
fun streamRekey(bitstring, key, bitstring, bitstring, bitstring) : stream_material.
fun streamKeyOf(stream_material) : key.
fun streamNoncePrefixOf(stream_material) : bitstring.
fun frameNonce(bitstring, bitstring, bitstring) : nonce.

free m_epoch0 : bitstring [private].
free m_epoch1 : bitstring [private].
free userAAD : bitstring.

__CONST_DECL__

event SenderEpoch1Sent(sig_pk, bitstring).
event RecipientEpoch1Accepted(sig_pk, bitstring).

query attacker(m_epoch0).
query vk : sig_pk, m : bitstring;
  event(RecipientEpoch1Accepted(vk, m)) ==> event(SenderEpoch1Sent(vk, m)).

let Sender(s_sk : sig_sk, streamKey : bitstring, streamHeader : bitstring, hFinal : bitstring, pkHash : bitstring) =
  let km0 = streamInit(__DOM_AEAD_INIT__, streamHeader, streamKey) in
  let k0 = streamKeyOf(km0) in
  let np0 = streamNoncePrefixOf(km0) in
  let ch0 = sha3_512((__DOM_AUTH_INIT__, hFinal, pkHash, spk(s_sk), sha3_512(userAAD))) in
  let dig0 = sha3_512((__DOM_CHUNK_MSG__, ch0, CHUNK0, FT_DATA, sha3_512(m_epoch0))) in
  let sig0 = sign((__DOM_CHUNK_SIG__, dig0), s_sk) in
  let c0 = aead_enc(k0, frameNonce(np0, SEQ0, FT_DATA), (__DOM_STREAM_CTX__, (EPOCH0, SEQ0, FT_DATA, streamHeader, userAAD)), (sig0, m_epoch0)) in
  let ch1 = sha3_512((__DOM_CHAIN__, ch0, sig0)) in
  let c_rk = aead_enc(k0, frameNonce(np0, SEQ1, FT_REKEY), (__DOM_STREAM_CTX__, (EPOCH0, SEQ1, FT_REKEY)), EMPTY_PAYLOAD) in
  let km1 = streamRekey(__DOM_REKEY__, k0, np0, EPOCH0, SEQ1) in
  let k1 = streamKeyOf(km1) in
  let np1 = streamNoncePrefixOf(km1) in
  let dig1 = sha3_512((__DOM_CHUNK_MSG__, ch1, CHUNK1, FT_DATA, sha3_512(m_epoch1))) in
  let sig1 = sign((__DOM_CHUNK_SIG__, dig1), s_sk) in
  event SenderEpoch1Sent(spk(s_sk), m_epoch1);
  let c1 = aead_enc(k1, frameNonce(np1, SEQ0, FT_DATA), (__DOM_STREAM_CTX__, (EPOCH1, SEQ0, FT_DATA)), (sig1, m_epoch1)) in
  out(c, (c0, c_rk, c1)).

let Recipient(s_vk : sig_pk, streamKey : bitstring, streamHeader : bitstring, hFinal : bitstring, pkHash : bitstring) =
  in(c, (c0 : bitstring, c_rk : bitstring, c1 : bitstring));
  let km0 = streamInit(__DOM_AEAD_INIT__, streamHeader, streamKey) in
  let k0 = streamKeyOf(km0) in
  let np0 = streamNoncePrefixOf(km0) in
  let ch0 = sha3_512((__DOM_AUTH_INIT__, hFinal, pkHash, s_vk, sha3_512(userAAD))) in
  let (sig0 : bitstring, pt0 : bitstring) = aead_dec(c0, k0, frameNonce(np0, SEQ0, FT_DATA), (__DOM_STREAM_CTX__, (EPOCH0, SEQ0, FT_DATA, streamHeader, userAAD))) in
  let dig0 = sha3_512((__DOM_CHUNK_MSG__, ch0, CHUNK0, FT_DATA, sha3_512(pt0))) in
  if verify(sig0, (__DOM_CHUNK_SIG__, dig0), s_vk) = true then
  let ch1 = sha3_512((__DOM_CHAIN__, ch0, sig0)) in
  let rk_pt = aead_dec(c_rk, k0, frameNonce(np0, SEQ1, FT_REKEY), (__DOM_STREAM_CTX__, (EPOCH0, SEQ1, FT_REKEY))) in
  if rk_pt = EMPTY_PAYLOAD then
  let km1 = streamRekey(__DOM_REKEY__, k0, np0, EPOCH0, SEQ1) in
  let k1 = streamKeyOf(km1) in
  let np1 = streamNoncePrefixOf(km1) in
  let (sig1 : bitstring, pt1 : bitstring) = aead_dec(c1, k1, frameNonce(np1, SEQ0, FT_DATA), (__DOM_STREAM_CTX__, (EPOCH1, SEQ0, FT_DATA))) in
  let dig1 = sha3_512((__DOM_CHUNK_MSG__, ch1, CHUNK1, FT_DATA, sha3_512(pt1))) in
  if verify(sig1, (__DOM_CHUNK_SIG__, dig1), s_vk) = true then
  event RecipientEpoch1Accepted(s_vk, pt1).

process
  new s_sk : sig_sk;
  new streamKey : bitstring;
  new streamHeader : bitstring;
  new hFinal : bitstring;
  new pkHash : bitstring;
  out(c, (spk(s_sk), streamHeader, hFinal, pkHash));
  let km0 = streamInit(__DOM_AEAD_INIT__, streamHeader, streamKey) in
  let km1 = streamRekey(__DOM_REKEY__, streamKeyOf(km0), streamNoncePrefixOf(km0), EPOCH0, SEQ1) in
  (* Phase 1 compromises post-rekey keyMaterial1; pre-rekey chunk m_epoch0 preserves Forward Secrecy *)
  (Sender(s_sk, streamKey, streamHeader, hFinal, pkHash) |
   Recipient(spk(s_sk), streamKey, streamHeader, hFinal, pkHash) |
   (phase 1; out(c, km1)))
`

const pvAuthBoxStreamRekeyTemplate = `%s
(* Bounded AuthBox stream after authenticated setup: Data, symmetric Rekey, Final.
   The roles share an authenticated header, transcript hash, recipient key hash,
   stream root, and sender verification key. No key is compromised. The model
   abstracts serialization and the AEAD, and does not prove concrete CMT-4. *)

set selFun = Term.

free c : channel.
free dataPlaintext, finalPlaintext : bitstring [private].

__CONST_DECL__

type sig_sk.
type sig_pk.
type key.
type nonce.
type stream_material.

fun spk(sig_sk) : sig_pk.
fun sign(bitstring, bitstring, sig_sk) : bitstring.
reduc forall dom : bitstring, msg : bitstring, sk : sig_sk;
  verify(sign(dom, msg, sk), dom, msg, spk(sk)) = true.

fun sha3_512(bitstring) : bitstring.
fun streamInit(bitstring, bitstring, bitstring) : stream_material.
fun streamRekey(bitstring, key, bitstring, bitstring, bitstring) : stream_material.
fun streamKeyOf(stream_material) : key.
fun streamNoncePrefixOf(stream_material) : bitstring.
fun frameNonce(bitstring, bitstring, bitstring) : nonce.
fun signedPayloadLength(bitstring) : bitstring.

fun aead_enc(key, nonce, bitstring, bitstring) : bitstring.
reduc forall k : key, n : nonce, aad : bitstring, msg : bitstring;
  aead_dec(aead_enc(k, n, aad, msg), k, n, aad) = msg.

__DELEGATE_EVENT__event DataSent(sig_pk, bitstring, bitstring).
event DataAccepted(sig_pk, bitstring, bitstring).
event RekeyAccepted(bitstring, bitstring, bitstring, bitstring).
event FinalSent(sig_pk, bitstring, bitstring, bitstring).
event FinalAccepted(sig_pk, bitstring, bitstring, bitstring).

query attacker(dataPlaintext).
query attacker(finalPlaintext).
query senderVK : sig_pk, hFinal : bitstring, dataRecord : bitstring;
  event(DataAccepted(senderVK, hFinal, dataRecord)) ==> event(DataSent(senderVK, hFinal, dataRecord)).
query senderVK : sig_pk, hFinal : bitstring, history : bitstring, pt : bitstring;
  event(FinalAccepted(senderVK, hFinal, history, pt)) ==> event(FinalSent(senderVK, hFinal, history, pt)).

let Sender(senderSK : sig_sk, streamKey : bitstring, streamHeader : bitstring, hFinal : bitstring, pkHash : bitstring, userAAD : bitstring) =
  let senderVK = spk(senderSK) in
  let keyMaterial0 = streamInit(__AEAD_INIT__, streamHeader, streamKey) in
  let key0 = streamKeyOf(keyMaterial0) in
  let noncePrefix0 = streamNoncePrefixOf(keyMaterial0) in
  let chain0 = sha3_512((__AUTH_INIT__, hFinal, pkHash, senderVK, sha3_512(userAAD))) in
__DELEGATE_SEND__
  let digestData = sha3_512((__CHUNK_MSG__, __DATA_CHAIN__, CHUNK0, FT_DATA, sha3_512(dataPlaintext))) in
  let sigData = sign(__CHUNK_SIG__, digestData, __CHUNK_SK__) in
  let lengthData = signedPayloadLength(dataPlaintext) in
  let nonceData = frameNonce(noncePrefix0, __DATA_SEQ__, FT_DATA) in
  let aadData = (EPOCH0, __DATA_SEQ__, FT_DATA, lengthData__DATA_FIRST_AAD__) in
  let ctData = aead_enc(key0, nonceData, (__AEAD_CTX__, aadData), (sigData, dataPlaintext)) in
  let dataRecord = (EPOCH0, __DATA_SEQ__, CHUNK0, __DATA_CHAIN__, dataPlaintext) in
  event DataSent(senderVK, hFinal, dataRecord);
  out(c, (FT_DATA, lengthData, ctData));
  let chainData = sha3_512((__CHAIN__, __DATA_CHAIN__, sigData)) in

  let nonceRekey = frameNonce(noncePrefix0, __REKEY_SEQ__, FT_REKEY) in
  let aadRekey = (EPOCH0, __REKEY_SEQ__, FT_REKEY, ZERO_LENGTH) in
  let ctRekey = aead_enc(key0, nonceRekey, (__AEAD_CTX__, aadRekey), EMPTY_PAYLOAD) in
  out(c, (FT_REKEY, ZERO_LENGTH, ctRekey));
  let keyMaterial1 = streamRekey(__AEAD_REKEY__, key0, noncePrefix0, EPOCH0, __REKEY_SEQ__) in
  let key1 = streamKeyOf(keyMaterial1) in
  let noncePrefix1 = streamNoncePrefixOf(keyMaterial1) in

  let digestFinal = sha3_512((__CHUNK_MSG__, chainData, CHUNK1, FT_FINAL, sha3_512(finalPlaintext))) in
  let sigFinal = sign(__CHUNK_SIG__, digestFinal, __CHUNK_SK__) in
  let lengthFinal = signedPayloadLength(finalPlaintext) in
  let nonceFinal = frameNonce(noncePrefix1, SEQ0, FT_FINAL) in
  let aadFinal = (EPOCH1, SEQ0, FT_FINAL, lengthFinal) in
  let ctFinal = aead_enc(key1, nonceFinal, (__AEAD_CTX__, aadFinal), (sigFinal, finalPlaintext)) in
  let chainFinal = sha3_512((__CHAIN__, chainData, sigFinal)) in
  let history = (dataRecord, ctRekey, EPOCH1, SEQ0, CHUNK1, chainFinal) in
  event FinalSent(senderVK, hFinal, history, finalPlaintext);
  out(c, (FT_FINAL, lengthFinal, ctFinal, EMPTY_TAIL)).

let Recipient(senderVK : sig_pk, streamKey : bitstring, streamHeader : bitstring, hFinal : bitstring, pkHash : bitstring, userAAD : bitstring) =
  let keyMaterial0 = streamInit(__AEAD_INIT__, streamHeader, streamKey) in
  let key0 = streamKeyOf(keyMaterial0) in
  let noncePrefix0 = streamNoncePrefixOf(keyMaterial0) in
  let chain0 = sha3_512((__AUTH_INIT__, hFinal, pkHash, senderVK, sha3_512(userAAD))) in
__DELEGATE_RECEIVE__
  in(c, (=FT_DATA, lengthData : bitstring, ctData : bitstring));
  let nonceData = frameNonce(noncePrefix0, __DATA_SEQ__, FT_DATA) in
  let aadData = (EPOCH0, __DATA_SEQ__, FT_DATA, lengthData__DATA_FIRST_AAD__) in
  let (sigData : bitstring, ptData : bitstring) = aead_dec(ctData, key0, nonceData, (__AEAD_CTX__, aadData)) in
  if lengthData = signedPayloadLength(ptData) then
  let digestData = sha3_512((__CHUNK_MSG__, __DATA_CHAIN__, CHUNK0, FT_DATA, sha3_512(ptData))) in
  if verify(sigData, __CHUNK_SIG__, digestData, __CHUNK_VK__) = true then
  let chainData = sha3_512((__CHAIN__, __DATA_CHAIN__, sigData)) in
  let dataRecord = (EPOCH0, __DATA_SEQ__, CHUNK0, __DATA_CHAIN__, ptData) in
  event DataAccepted(senderVK, hFinal, dataRecord);

  in(c, (=FT_REKEY, =ZERO_LENGTH, ctRekey : bitstring));
  let nonceRekey = frameNonce(noncePrefix0, __REKEY_SEQ__, FT_REKEY) in
  let aadRekey = (EPOCH0, __REKEY_SEQ__, FT_REKEY, ZERO_LENGTH) in
  let ptRekey = aead_dec(ctRekey, key0, nonceRekey, (__AEAD_CTX__, aadRekey)) in
  if ptRekey = EMPTY_PAYLOAD then
  let keyMaterial1 = streamRekey(__AEAD_REKEY__, key0, noncePrefix0, EPOCH0, __REKEY_SEQ__) in
  let key1 = streamKeyOf(keyMaterial1) in
  let noncePrefix1 = streamNoncePrefixOf(keyMaterial1) in
  event RekeyAccepted(hFinal, EPOCH0, __REKEY_SEQ__, EPOCH1);

  in(c, (=FT_FINAL, lengthFinal : bitstring, ctFinal : bitstring, tail : bitstring));
  let nonceFinal = frameNonce(noncePrefix1, SEQ0, FT_FINAL) in
  let aadFinal = (EPOCH1, SEQ0, FT_FINAL, lengthFinal) in
  let (sigFinal : bitstring, ptFinal : bitstring) = aead_dec(ctFinal, key1, nonceFinal, (__AEAD_CTX__, aadFinal)) in
  if tail = EMPTY_TAIL then
  if lengthFinal = signedPayloadLength(ptFinal) then
  let digestFinal = sha3_512((__CHUNK_MSG__, chainData, CHUNK1, FT_FINAL, sha3_512(ptFinal))) in
  if verify(sigFinal, __CHUNK_SIG__, digestFinal, __CHUNK_VK__) = true then
  let chainFinal = sha3_512((__CHAIN__, chainData, sigFinal)) in
  let history = (dataRecord, ctRekey, EPOCH1, SEQ0, CHUNK1, chainFinal) in
  event FinalAccepted(senderVK, hFinal, history, ptFinal).

process
  new senderSK : sig_sk;
  new pkHash : bitstring;
  out(c, (spk(senderSK), pkHash));
  !(
    in(c, userAAD : bitstring);
    new streamKey : bitstring;
    new headerID : bitstring;
    new hFinal : bitstring;
    let streamHeader = (__MODE__, headerID) in
    out(c, (streamHeader, hFinal));
    (Sender(senderSK, streamKey, streamHeader, hFinal, pkHash, userAAD) |
     Recipient(spk(senderSK), streamKey, streamHeader, hFinal, pkHash, userAAD))
  )
`

const pvAuthBoxStreamDelegateSend = `
  new ephSK : sig_sk;
  let ephVK = spk(ephSK) in
  let digestDelegate = sha3_512((__DELEGATE__, chain0, hFinal, pkHash, senderVK, SIG_ALG, ephVK)) in
  let sigDelegate = sign(__DELEGATE_SIG__, digestDelegate, senderSK) in
  let nonceDelegate = frameNonce(noncePrefix0, SEQ0, FT_DELEGATE) in
  let aadDelegate = (EPOCH0, SEQ0, FT_DELEGATE, DELEGATE_LENGTH, streamHeader, userAAD) in
  let ctDelegate = aead_enc(key0, nonceDelegate, (__AEAD_CTX__, aadDelegate), (SIG_ALG, ephVK, sigDelegate)) in
  out(c, (FT_DELEGATE, DELEGATE_LENGTH, ctDelegate));
  let chainDelegate = sha3_512((__CHAIN__, chain0, digestDelegate, sigDelegate)) in
`

const pvAuthBoxStreamDelegateReceive = `
  in(c, (=FT_DELEGATE, =DELEGATE_LENGTH, ctDelegate : bitstring));
  let nonceDelegate = frameNonce(noncePrefix0, SEQ0, FT_DELEGATE) in
  let aadDelegate = (EPOCH0, SEQ0, FT_DELEGATE, DELEGATE_LENGTH, streamHeader, userAAD) in
  let (=SIG_ALG, ephVK : sig_pk, sigDelegate : bitstring) = aead_dec(ctDelegate, key0, nonceDelegate, (__AEAD_CTX__, aadDelegate)) in
  let digestDelegate = sha3_512((__DELEGATE__, chain0, hFinal, pkHash, senderVK, SIG_ALG, ephVK)) in
  if verify(sigDelegate, __DELEGATE_SIG__, digestDelegate, senderVK) = true then
  let chainDelegate = sha3_512((__CHAIN__, chain0, digestDelegate, sigDelegate)) in
  event DelegateAccepted(senderVK, hFinal, ephVK);
`

func authStreamFamilies(prog *ir.ProgramIR) (*ir.FamilyIR, *ir.FamilyIR, error) {
	asFam, err := requireFamily(prog, "authbox_stream")
	if err != nil {
		return nil, nil, err
	}
	sealFam, err := requireFamily(prog, "sealbox")
	if err != nil {
		return nil, nil, err
	}
	if err := verifyAuthBoxStreamContract(asFam, sealFam); err != nil {
		return nil, nil, err
	}
	return asFam, sealFam, nil
}

func emitAuthBoxStreamChunks(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	asFam, sealFam, err := authStreamFamilies(prog)
	if err != nil {
		return "", err
	}
	ac, err := requireDomains(asFam, "init", "delegate", "delegate_sig", "chunk_msg", "chunk_sig", "chain")
	if err != nil {
		return "", err
	}
	sc, err := requireDomains(sealFam, "aead_commit.stream_init", "aead_commit.stream_ctx")
	if err != nil {
		return "", err
	}
	consts := []string{
		sc["aead_commit.stream_init"], sc["aead_commit.stream_ctx"],
		ac["init"], ac["delegate"], ac["delegate_sig"], ac["chunk_msg"], ac["chunk_sig"], ac["chain"],
		"EPOCH0", "SEQ0", "SEQ1", "SEQ2", "SEQ3", "CHUNK0", "CHUNK1", "CHUNK2",
		"FT_DELEGATE", "FT_DATA", "FT_FINAL", "SIG_ALG",
	}
	hdr := pvExtraHeader("AuthBox delegated OAE2 stream chunks verification", "", asFam.GoFiles, sealFam.GoFiles)
	return strings.NewReplacer(
		"__CONST_DECL__", ir.ConstDecl(consts...),
		"__DOM_AEAD_STREAM_INIT__", sc["aead_commit.stream_init"],
		"__DOM_STREAM_CTX__", sc["aead_commit.stream_ctx"],
		"__DOM_STREAM_INIT__", ac["init"],
		"__DOM_STREAM_DELEG__", ac["delegate"],
		"__DOM_STREAM_DELEG_SIG__", ac["delegate_sig"],
		"__DOM_CHUNK_MSG__", ac["chunk_msg"],
		"__DOM_CHUNK_SIG__", ac["chunk_sig"],
		"__DOM_STREAM_CHAIN__", ac["chain"],
	).Replace(fmt.Sprintf(pvAuthBoxStreamChunksTemplate, hdr)), nil
}

func emitAuthBoxStreamRekeyFS(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	asFam, sealFam, err := authStreamFamilies(prog)
	if err != nil {
		return "", err
	}
	ac, err := requireDomains(asFam, "init", "chunk_msg", "chunk_sig", "chain")
	if err != nil {
		return "", err
	}
	sc, err := requireDomains(sealFam, "aead_commit.stream_init", "aead_commit.stream_rekey", "aead_commit.stream_ctx")
	if err != nil {
		return "", err
	}
	consts := []string{
		sc["aead_commit.stream_init"], sc["aead_commit.stream_rekey"], sc["aead_commit.stream_ctx"],
		ac["init"], ac["chunk_msg"], ac["chunk_sig"], ac["chain"],
		"EPOCH0", "EPOCH1", "SEQ0", "SEQ1", "CHUNK0", "CHUNK1", "FT_DATA", "FT_REKEY", "EMPTY_PAYLOAD",
	}
	hdr := pvExtraHeader("AuthBox OAE2 stream symmetric rekey forward secrecy", "", asFam.GoFiles, sealFam.GoFiles)
	return strings.NewReplacer(
		"__CONST_DECL__", ir.ConstDecl(consts...),
		"__DOM_AEAD_INIT__", sc["aead_commit.stream_init"],
		"__DOM_REKEY__", sc["aead_commit.stream_rekey"],
		"__DOM_STREAM_CTX__", sc["aead_commit.stream_ctx"],
		"__DOM_AUTH_INIT__", ac["init"],
		"__DOM_CHUNK_MSG__", ac["chunk_msg"],
		"__DOM_CHUNK_SIG__", ac["chunk_sig"],
		"__DOM_CHAIN__", ac["chain"],
	).Replace(fmt.Sprintf(pvAuthBoxStreamRekeyFSTemplate, hdr)), nil
}

func emitAuthBoxStreamRekey(prog *ir.ProgramIR, delegated bool) (string, error) {
	asFam, sealFam, err := authStreamFamilies(prog)
	if err != nil {
		return "", err
	}
	ac, err := requireDomains(asFam, "init", "delegate", "delegate_sig", "chunk_msg", "chunk_sig", "chain")
	if err != nil {
		return "", err
	}
	sc, err := requireDomains(sealFam, "aead_commit.stream_init", "aead_commit.stream_rekey", "aead_commit.stream_ctx")
	if err != nil {
		return "", err
	}
	consts := []string{
		"EPOCH0", "EPOCH1", "SEQ0", "SEQ1", "CHUNK0", "CHUNK1",
		"FT_DATA", "FT_REKEY", "FT_FINAL", "ZERO_LENGTH", "EMPTY_PAYLOAD", "EMPTY_TAIL",
		ac["init"], ac["chunk_msg"], ac["chunk_sig"], ac["chain"],
		sc["aead_commit.stream_init"], sc["aead_commit.stream_ctx"], sc["aead_commit.stream_rekey"],
	}
	repl, extra := authBoxRekeyModeReplacer(delegated, ac, sc)
	consts = append(consts, extra...)
	hdr := BuildHeader("AuthBox OAE2 stream direct/delegated rekey correspondence", asFam.GoFiles, sealFam.GoFiles)
	body := repl.Replace(repl.Replace(fmt.Sprintf(pvAuthBoxStreamRekeyTemplate, hdr)))
	return strings.ReplaceAll(body, "__CONST_DECL__", ir.ConstDecl(consts...)), nil
}

func authBoxRekeyModeReplacer(delegated bool, ac, sc map[string]string) (*strings.Replacer, []string) {
	pairs := []string{
		"__AUTH_INIT__", ac["init"],
		"__CHUNK_MSG__", ac["chunk_msg"],
		"__CHUNK_SIG__", ac["chunk_sig"],
		"__CHAIN__", ac["chain"],
		"__AEAD_INIT__", sc["aead_commit.stream_init"],
		"__AEAD_CTX__", sc["aead_commit.stream_ctx"],
		"__AEAD_REKEY__", sc["aead_commit.stream_rekey"],
	}
	if !delegated {
		pairs = append(pairs,
			"__MODE__", "MODE_STREAM", "__DATA_SEQ__", "SEQ0", "__REKEY_SEQ__", "SEQ1",
			"__DATA_CHAIN__", "chain0", "__DATA_FIRST_AAD__", ", streamHeader, userAAD",
			"__CHUNK_SK__", "senderSK", "__CHUNK_VK__", "senderVK",
			"__DELEGATE_EVENT__", "", "__DELEGATE_SEND__", "", "__DELEGATE_RECEIVE__", "",
		)
		return strings.NewReplacer(pairs...), []string{"MODE_STREAM"}
	}
	pairs = append(pairs,
		"__MODE__", "MODE_STREAM_DELEGATE", "__DATA_SEQ__", "SEQ1", "__REKEY_SEQ__", "SEQ2",
		"__DATA_CHAIN__", "chainDelegate", "__DATA_FIRST_AAD__", "",
		"__CHUNK_SK__", "ephSK", "__CHUNK_VK__", "ephVK",
		"__DELEGATE_EVENT__", "event DelegateAccepted(sig_pk, bitstring, sig_pk).\n",
		"__DELEGATE_SEND__", pvAuthBoxStreamDelegateSend,
		"__DELEGATE_RECEIVE__", pvAuthBoxStreamDelegateReceive,
		"__DELEGATE__", ac["delegate"], "__DELEGATE_SIG__", ac["delegate_sig"],
	)
	return strings.NewReplacer(pairs...), []string{
		"MODE_STREAM_DELEGATE", "SEQ2", "FT_DELEGATE", "SIG_ALG", "DELEGATE_LENGTH",
		ac["delegate"], ac["delegate_sig"],
	}
}
