package emit

import (
	"fmt"
	"strings"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/ir"
)

const pvV3PCS2EpochTemplate = `%s
(* SSA-extracted CascadePQS v3 passive-adversary 2-epoch PQ KEM ratchet PCS healing model. *)
__CONST_DECL__

free pcs_init_ch : channel [private].
free pcs_resp_ch : channel [private].
free m_epoch1_i2r : bitstring [private].
free m_epoch1_r2i : bitstring [private].
free m_epoch1_seg1 : bitstring [private].

event RespRatchetDone(key, key, key, key, bitstring).
event InitRatchetDone(key, key, key, key, bitstring).

query k1 : key, k2 : key, hp1 : key, hp2 : key, rr : bitstring;
  attacker(m_epoch1_i2r);
  attacker(m_epoch1_r2i);
  attacker(m_epoch1_seg1);
  event(InitRatchetDone(k1, k2, hp1, hp2, rr)) ==> event(RespRatchetDone(k1, k2, hp1, hp2, rr)).

let RatchetInitiator(r_root0 : bitstring) =
  new e_r : dh_sk;
  out(c, e_r);
  new ek_r : kem_sk;
  let init_frame = (RATCHET_ID_1, pk_dh(e_r), kem_pk_of(ek_r)) in
  out(c, init_frame);
  out(pcs_init_ch, init_frame);

  in(pcs_resp_ch, (=RATCHET_ID_1, =EPOCH_1, e_r2_pub : dh_pk, ct_r : bitstring, cf_tag : bitstring));
  let h_r = mix_h(__DOM_RATCHET_H__, RATCHET_ID_1, EPOCH_1, (pk_dh(e_r), kem_pk_of(ek_r), e_r2_pub, ct_r)) in
  let ss_r = kem_dec(ct_r, ek_r) in
  let rk1 = mix_k(r_root0, TAG_R_DH, dh_pub(pk_dh(e_r), e_r2_pub)) in
  let rk_fin = mix_k(rk1, TAG_R_PQ, ss_r) in
  if cf_tag = hkdf_bs(__DOM_RATCHET_CONFIRM__, rk_fin, h_r) then
  let c_i2r_1 = hkdf_bs(__DOM_R_C_I2R__, rk_fin, h_r) in
  let c_r2i_1 = hkdf_bs(__DOM_R_C_R2I__, rk_fin, h_r) in
  let k_hp_i2r_1 = hkdf_tr(__DOM_R_HP_I2R__, rk_fin, h_r) in
  let k_hp_r2i_1 = hkdf_tr(__DOM_R_HP_R2I__, rk_fin, h_r) in
  let r_root_1 = hkdf_bs(__DOM_R_ROOT__, rk_fin, h_r) in
  let seg_k0 = hkdf_tr(__DOM_SEG_K__, c_i2r_1, SEG_0) in
  let seg_iv0 = hkdf_bs(__DOM_SEG_IV__, c_i2r_1, SEG_0) in
  let c_i2r_1_s1 = hkdf_bs(__DOM_SEG_NXT__, c_i2r_1, SEG_0) in
  let seg_k1 = hkdf_tr(__DOM_SEG_K__, c_i2r_1_s1, SEG_1) in
  let seg_iv1 = hkdf_bs(__DOM_SEG_IV__, c_i2r_1_s1, SEG_1) in
  let seg_k_r2i = hkdf_tr(__DOM_SEG_K__, c_r2i_1, SEG_0) in
  event InitRatchetDone(seg_k0, seg_k_r2i, k_hp_i2r_1, k_hp_r2i_1, r_root_1);
  out(c, aead_enc(seg_k0, seg_iv0, m_epoch1_i2r));
  out(c, aead_enc(seg_k1, seg_iv1, m_epoch1_seg1)).

let RatchetResponder(r_root0 : bitstring) =
  new e_r2 : dh_sk;
  out(c, e_r2);
  new r_kem : kem_rand;
  in(pcs_init_ch, (rid : bitstring, e_r_pub : dh_pk, ek_r_pub : kem_pk));
  if rid = RATCHET_ID_1 then
  let ct_r = kem_ct(ek_r_pub, r_kem) in
  let ss_r = kem_ss(ek_r_pub, r_kem) in
  let h_r = mix_h(__DOM_RATCHET_H__, RATCHET_ID_1, EPOCH_1, (e_r_pub, ek_r_pub, pk_dh(e_r2), ct_r)) in
  let rk1 = mix_k(r_root0, TAG_R_DH, dh_pub(e_r_pub, pk_dh(e_r2))) in
  let rk_fin = mix_k(rk1, TAG_R_PQ, ss_r) in
  let cf_tag = hkdf_bs(__DOM_RATCHET_CONFIRM__, rk_fin, h_r) in
  let c_i2r_1 = hkdf_bs(__DOM_R_C_I2R__, rk_fin, h_r) in
  let c_r2i_1 = hkdf_bs(__DOM_R_C_R2I__, rk_fin, h_r) in
  let k_hp_i2r_1 = hkdf_tr(__DOM_R_HP_I2R__, rk_fin, h_r) in
  let k_hp_r2i_1 = hkdf_tr(__DOM_R_HP_R2I__, rk_fin, h_r) in
  let r_root_1 = hkdf_bs(__DOM_R_ROOT__, rk_fin, h_r) in
  let seg_k0 = hkdf_tr(__DOM_SEG_K__, c_i2r_1, SEG_0) in
  let seg_k_r2i = hkdf_tr(__DOM_SEG_K__, c_r2i_1, SEG_0) in
  let seg_iv_r2i = hkdf_bs(__DOM_SEG_IV__, c_r2i_1, SEG_0) in
  event RespRatchetDone(seg_k0, seg_k_r2i, k_hp_i2r_1, k_hp_r2i_1, r_root_1);
  let resp_frame = (RATCHET_ID_1, EPOCH_1, pk_dh(e_r2), ct_r, cf_tag) in
  out(c, resp_frame);
  out(pcs_resp_ch, resp_frame);
  out(c, aead_enc(seg_k_r2i, seg_iv_r2i, m_epoch1_r2i)).

process
  new ck_ep0 : bitstring;
  new h_ep0 : bitstring;
  let c_i2r_0 = hkdf_bs(__DOM_TR_I2R__, ck_ep0, h_ep0) in
  let c_r2i_0 = hkdf_bs(__DOM_TR_R2I__, ck_ep0, h_ep0) in
  let k_hp_i2r_0 = hkdf_tr(__DOM_HP_I2R__, ck_ep0, h_ep0) in
  let k_hp_r2i_0 = hkdf_tr(__DOM_HP_R2I__, ck_ep0, h_ep0) in
  let r_root_0 = hkdf_bs(__DOM_RATCHET_0__, ck_ep0, h_ep0) in
  out(c, (c_i2r_0, c_r2i_0, k_hp_i2r_0, k_hp_r2i_0, r_root_0));
  (RatchetInitiator(r_root_0) | RatchetResponder(r_root_0))
`

const pvV3StreamTemplate = `%s
(* SSA-extracted CascadePQS v3 OAE2 stream model (cascade/stream.go):
   2-segment unrolling: SEG_0 (FT_DATA + FT_REKEY) -> advanceStreamSeg ->
   SEG_1 (FT_DATA + FT_CLOSE), with phase 1 leaking segment-1 chain_1.
   Symmetric HKDF rekey non-PCS and post-Close trailing-byte policy are in verify/deviations.json. *)

set selFun = Term.
free c : channel.

type key.
type nonce.

fun hkdf_seg_k(bitstring, bitstring, bitstring) : key.
fun hkdf_seg_iv(bitstring, bitstring, bitstring) : bitstring.
fun hkdf_seg_nxt(bitstring, bitstring, bitstring) : bitstring.
fun packet_nonce(bitstring, bitstring) : nonce.
fun build_stream_aad(bitstring, bitstring) : bitstring.

fun seg_seal(key, nonce, bitstring, bitstring) : bitstring.
reduc forall k : key, n : nonce, aad : bitstring, m : bitstring;
  seg_open(seg_seal(k, n, aad, m), k, n, aad) = m.

__CONST_DECL__

free m_seg0 : bitstring [private].
free m_seg1 : bitstring [private].
free stream_aad : bitstring.

event StreamFrameSent(bitstring, bitstring, bitstring).
event StreamFrameOpened(bitstring, bitstring, bitstring).
event StreamClosedSent(bitstring, bitstring).
event StreamClosedDone(bitstring, bitstring).

query attacker(m_seg0).
query sg : bitstring, sq : bitstring, m : bitstring;
  inj-event(StreamFrameOpened(sg, sq, m)) ==> inj-event(StreamFrameSent(sg, sq, m)).
query sg : bitstring, sq : bitstring;
  event(StreamClosedDone(sg, sq)) ==> event(StreamClosedSent(sg, sq)).

let StreamSender(chain_0 : bitstring) =
  let seg_k0 = hkdf_seg_k(__DOM_SEG_K__, chain_0, SEG_0) in
  let seg_iv0 = hkdf_seg_iv(__DOM_SEG_IV__, chain_0, SEG_0) in
  let chain_1 = hkdf_seg_nxt(__DOM_SEG_NXT__, chain_0, SEG_0) in

  let aad_0 = build_stream_aad(SEQ_0, stream_aad) in
  event StreamFrameSent(SEG_0, SEQ_0, m_seg0);
  let ct_0 = seg_seal(seg_k0, packet_nonce(seg_iv0, SEQ_0), aad_0, (FT_DATA, m_seg0)) in
  out(c, ct_0);

  let aad_rk = build_stream_aad(SEQ_1, stream_aad) in
  let ct_rk = seg_seal(seg_k0, packet_nonce(seg_iv0, SEQ_1), aad_rk, (FT_REKEY, EMPTY_PAYLOAD)) in
  out(c, ct_rk);

  let seg_k1 = hkdf_seg_k(__DOM_SEG_K__, chain_1, SEG_1) in
  let seg_iv1 = hkdf_seg_iv(__DOM_SEG_IV__, chain_1, SEG_1) in
  let aad_1 = build_stream_aad(SEQ_SEG1_0, stream_aad) in
  event StreamFrameSent(SEG_1, SEQ_SEG1_0, m_seg1);
  let ct_1 = seg_seal(seg_k1, packet_nonce(seg_iv1, SEQ_0), aad_1, (FT_DATA, m_seg1)) in
  out(c, ct_1);

  let aad_cl = build_stream_aad(SEQ_SEG1_1, stream_aad) in
  event StreamClosedSent(SEG_1, SEQ_SEG1_1);
  let ct_cl = seg_seal(seg_k1, packet_nonce(seg_iv1, SEQ_1), aad_cl, (FT_CLOSE, EMPTY_PAYLOAD)) in
  out(c, ct_cl).

let StreamReceiver(chain_0 : bitstring) =
  let seg_k0 = hkdf_seg_k(__DOM_SEG_K__, chain_0, SEG_0) in
  let seg_iv0 = hkdf_seg_iv(__DOM_SEG_IV__, chain_0, SEG_0) in
  let chain_1 = hkdf_seg_nxt(__DOM_SEG_NXT__, chain_0, SEG_0) in

  in(c, ct_0 : bitstring);
  let aad_0 = build_stream_aad(SEQ_0, stream_aad) in
  let (=FT_DATA, pt_0 : bitstring) = seg_open(ct_0, seg_k0, packet_nonce(seg_iv0, SEQ_0), aad_0) in
  event StreamFrameOpened(SEG_0, SEQ_0, pt_0);

  in(c, ct_rk : bitstring);
  let aad_rk = build_stream_aad(SEQ_1, stream_aad) in
  let (=FT_REKEY, =EMPTY_PAYLOAD) = seg_open(ct_rk, seg_k0, packet_nonce(seg_iv0, SEQ_1), aad_rk) in

  let seg_k1 = hkdf_seg_k(__DOM_SEG_K__, chain_1, SEG_1) in
  let seg_iv1 = hkdf_seg_iv(__DOM_SEG_IV__, chain_1, SEG_1) in
  in(c, ct_1 : bitstring);
  let aad_1 = build_stream_aad(SEQ_SEG1_0, stream_aad) in
  let (=FT_DATA, pt_1 : bitstring) = seg_open(ct_1, seg_k1, packet_nonce(seg_iv1, SEQ_0), aad_1) in
  event StreamFrameOpened(SEG_1, SEQ_SEG1_0, pt_1);

  in(c, ct_cl : bitstring);
  let aad_cl = build_stream_aad(SEQ_SEG1_1, stream_aad) in
  let (=FT_CLOSE, =EMPTY_PAYLOAD) = seg_open(ct_cl, seg_k1, packet_nonce(seg_iv1, SEQ_1), aad_cl) in
  event StreamClosedDone(SEG_1, SEQ_SEG1_1).

process
  new chain_0 : bitstring;
  let chain_1 = hkdf_seg_nxt(__DOM_SEG_NXT__, chain_0, SEG_0) in
  (* Phase 1 compromises post-rekey segment-1 chain_1; SEG_0 plaintext preserves FS *)
  (StreamSender(chain_0) | StreamReceiver(chain_0) | (phase 1; out(c, chain_1)))
`

func emitCascadePCS2Epoch(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	fam, err := requireFamily(prog, "cascade_pqs")
	if err != nil {
		return "", err
	}
	if err := verifyCascadeRatchetContract(fam); err != nil {
		return "", err
	}
	dc, err := requireDomains(fam,
		"tr_i2r", "tr_r2i", "hp_i2r", "hp_r2i", "ratchet_0",
		"seg_k", "seg_iv", "seg_nxt",
		"ratchet_h", "ratchet_confirm", "ratchet_c_i2r", "ratchet_c_r2i",
		"ratchet_hp_i2r", "ratchet_hp_r2i", "ratchet_root",
	)
	if err != nil {
		return "", err
	}
	consts := []string{
		dc["tr_i2r"], dc["tr_r2i"], dc["hp_i2r"], dc["hp_r2i"], dc["ratchet_0"],
		dc["seg_k"], dc["seg_iv"], dc["seg_nxt"],
		dc["ratchet_h"], dc["ratchet_confirm"], dc["ratchet_c_i2r"], dc["ratchet_c_r2i"],
		dc["ratchet_hp_i2r"], dc["ratchet_hp_r2i"], dc["ratchet_root"],
		"RATCHET_ID_1", "EPOCH_1", "TAG_R_DH", "TAG_R_PQ", "SEG_0", "SEG_1",
	}
	hdr := pvV3Header(v3HeaderSpec{
		summary:   "CascadePQS v3 2-epoch PQ KEM ratchet PCS healing",
		dhDecl:    pvDHCRQCDecl,
		extraBody: "set preciseActions = true.\n",
	}, fam.GoFiles)
	return strings.NewReplacer(
		"__CONST_DECL__", ir.ConstDecl(consts...),
		"__DOM_TR_I2R__", dc["tr_i2r"], "__DOM_TR_R2I__", dc["tr_r2i"],
		"__DOM_HP_I2R__", dc["hp_i2r"], "__DOM_HP_R2I__", dc["hp_r2i"],
		"__DOM_RATCHET_0__", dc["ratchet_0"],
		"__DOM_SEG_K__", dc["seg_k"], "__DOM_SEG_IV__", dc["seg_iv"], "__DOM_SEG_NXT__", dc["seg_nxt"],
		"__DOM_RATCHET_H__", dc["ratchet_h"], "__DOM_RATCHET_CONFIRM__", dc["ratchet_confirm"],
		"__DOM_R_C_I2R__", dc["ratchet_c_i2r"], "__DOM_R_C_R2I__", dc["ratchet_c_r2i"],
		"__DOM_R_HP_I2R__", dc["ratchet_hp_i2r"], "__DOM_R_HP_R2I__", dc["ratchet_hp_r2i"],
		"__DOM_R_ROOT__", dc["ratchet_root"],
	).Replace(fmt.Sprintf(pvV3PCS2EpochTemplate, hdr)), nil
}

func emitCascadeStream(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	fam, err := requireFamily(prog, "cascade_stream")
	if err != nil {
		return "", err
	}
	if err := verifyCascadeStreamContract(fam); err != nil {
		return "", err
	}
	dc, err := requireDomains(fam, "seg_k", "seg_iv", "seg_nxt")
	if err != nil {
		return "", err
	}
	consts := []string{
		dc["seg_k"], dc["seg_iv"], dc["seg_nxt"],
		"SEG_0", "SEG_1", "SEQ_0", "SEQ_1", "SEQ_SEG1_0", "SEQ_SEG1_1",
		"FT_DATA", "FT_REKEY", "FT_CLOSE", "EMPTY_PAYLOAD",
	}
	hdr := BuildHeader("CascadePQS v3 OAE2 2-segment stream FS and ordering", fam.GoFiles)
	return strings.NewReplacer(
		"__CONST_DECL__", ir.ConstDecl(consts...),
		"__DOM_SEG_K__", dc["seg_k"],
		"__DOM_SEG_IV__", dc["seg_iv"],
		"__DOM_SEG_NXT__", dc["seg_nxt"],
	).Replace(fmt.Sprintf(pvV3StreamTemplate, hdr)), nil
}
