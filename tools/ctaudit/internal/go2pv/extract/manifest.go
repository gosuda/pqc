package extract

import "gosuda.org/pqc/tools/ctaudit/internal/ssagraph"

const mod = ssagraph.ModulePath

// HelperSpec identifies one target internal Go SSA helper function and its
// logical role name inside a protocol family.
type HelperSpec struct {
	RoleName string
	Symbol   string
}

// FamilyManifest declares one protocol family's verified public API VTA roots,
// target internal helpers to extract, and spec/protocol/*.yml family mapping.
type FamilyManifest struct {
	Family      string
	SpecFamily  string
	PublicRoots []string
	Helpers     []HelperSpec
}

// TargetPackages returns the 14 production Go packages loaded in a single SSA+VTA pass.
func TargetPackages() []string {
	return []string{
		"./cascade",
		"./internal/cascade",
		"./sealbox",
		"./authbox",
		"./internal/boxaead",
		"./hpke",
		"./kem/hybrid/xwing",
		"./kem/hybrid/mlkemecdh",
		"./sign/hybrid/mldsaed25519",
		"./sign/hybrid/mldsaed448",
		"./aead/aegis256",
		"./aead/xaes256gcm",
		"./aead/aesgcmsiv",
		"./internal/ctxaead",
	}
}

// Manifest returns the 11 protocol family manifests with exact verified public
// API VTA roots and target internal helpers matching the production codebase.
func Manifest() []FamilyManifest {
	return []FamilyManifest{
		cascadePQSManifest(),
		cascadeStreamManifest(),
		sealBoxManifest(),
		authBoxManifest(),
		authBoxStreamManifest(),
		hpkeManifest(),
		xwingManifest(),
		mlkemECDHManifest(),
		mldsaEd25519Manifest(),
		mldsaEd448Manifest(),
		aeadCommitManifest(),
	}
}

func cascadePQSManifest() FamilyManifest {
	p := mod + "/cascade."
	h := mod + "/cascade.(*Handshake)."
	s := mod + "/cascade.(*Session)."
	helpers := append(cascadeCommonAndXXHelpers(p, h), cascadeIKAndRatchetHelpers(p, h, s)...)
	return FamilyManifest{
		Family:     "cascade_pqs",
		SpecFamily: "pqs",
		PublicRoots: []string{
			p + "NewClient", p + "NewServer", p + "Suite.GenerateIdentity",
			h + "WriteFlight", h + "ReadFlight", h + "Finish",
			s + "Seal", s + "AppendSeal", s + "Open", s + "AppendOpen",
			s + "AppendKEMRatchetInit", s + "AppendKEMRatchetResp", s + "NextPSK",
		},
		Helpers: helpers,
	}
}

func cascadeCommonAndXXHelpers(p, h string) []HelperSpec {
	ts := mod + "/cascade.(*transcriptState)."
	id := mod + "/cascade.(*Identity)."
	return []HelperSpec{
		{"common_init_transcript", p + "initTranscript"},
		{"common_mix_hash", ts + "mixHash"},
		{"common_derive_key_iv", ts + "deriveKeyIV"},
		{"common_confirm_tag", ts + "confirmTag"},
		{"common_split_keys", ts + "splitTransportKeys"},
		{"common_hs_seal", p + "hsSeal"},
		{"common_hs_open", p + "hsOpen"},
		{"common_cpace_isk", p + "computeCPaceISK"},
		{"common_derive_psk", p + "derivePSKMaterial"},
		{"common_derive_id", p + "deriveIdentitySeed"},
		{"common_mix_pqss", p + "mixPQSS"},
		{"common_dh_static0", id + "dhStatic0"},
		{"common_decaps_static", id + "decapsStaticStage"},
		{"xx_write_f1", h + "writeXXF1Locked"},
		{"xx_gen_f1_s0", h + "genClientF1Stage0Locked"},
		{"xx_read_f1", h + "readServerXXF1Locked"},
		{"xx_write_f2", h + "writeXXF2Locked"},
		{"xx_cpace_f2", h + "runXXF2ServerCPaceLocked"},
		{"xx_mix_f2", h + "mixXXF2KeysLocked"},
		{"xx_seal_f2", h + "sealXXF2PayloadLocked"},
		{"xx_process_f2", h + "processXXF2Locked"},
		{"xx_open_f2", h + "openAndVerifyXXF2CTLocked"},
		{"xx_write_f3", h + "writeXXF3Locked"},
		{"xx_build_f3a", h + "buildXXF3Block3ALocked"},
		{"xx_mix_f3_client", h + "mixXXF3ClientKeysLocked"},
		{"xx_seal_f3b", h + "sealXXF3Block3BLocked"},
		{"xx_read_f3", h + "readXXF3Locked"},
		{"xx_open_f3a", p + "openXXBlock3A"},
		{"xx_mix_f3_server", h + "mixXXF3ServerKeysLocked"},
		{"xx_open_f3b", h + "openXXBlock3BPayloadLocked"},
		{"xx_write_f4", h + "writeXXF4Locked"},
		{"xx_seal_f4", h + "sealXXF4Locked"},
		{"xx_process_f4", h + "processXXF4Locked"},
		{"xx_finalize", h + "finalizeXXKeysLocked"},
	}
}

func cascadeIKAndRatchetHelpers(p, h, s string) []HelperSpec {
	return []HelperSpec{
		{"ik_write_f1", h + "writeIKF1Locked"},
		{"ik_seal_f1_layers", h + "sealIKF1LayersLocked"},
		{"ik_seal_f1_inner", h + "sealIKF1InnerLocked"},
		{"ik_open_f1_layers", h + "openIKF1LayersLocked"},
		{"ik_open_f1_outer", h + "openIKF1OuterPlaintext"},
		{"ik_open_f1_inner", h + "openIKF1Inner"},
		{"ik_resolve_psk", h + "applyResolvedPSKLocked"},
		{"ik_write_f2", h + "writeIKF2Locked"},
		{"ik_stage0_server", h + "runIKF2ServerStage0Locked"},
		{"ik_cpace_f2", h + "runIKF2ServerCPaceLocked"},
		{"ik_stage0_client", h + "runIKF2ClientStage0Locked"},
		{"ik_mix_f2_pre", h + "mixIKF2PreKeysLocked"},
		{"ik_seal_f2_layers", h + "sealIKF2LayersLocked"},
		{"ik_process_f2", h + "processIKF2Locked"},
		{"ik_open_f2_layers", h + "openIKF2LayersLocked"},
		{"ik_open_f2_inner", h + "openIKF2InnerLocked"},
		{"ik_finalize_split", h + "finalizeSplitLocked"},
		{"ratchet_hash", p + "computeRatchetHash"},
		{"ratchet_rk", p + "deriveRatchetRK"},
		{"ratchet_keys", p + "computeRatchetKeys"},
		{"ratchet_verify_resp", s + "deriveAndVerifyRatchetRespLocked"},
		{"header_mask_datagram", p + "maskDatagramHeader"},
		{"header_build_aad", p + "buildDatagramAAD"},
		{"datagram_segment", p + "deriveSegmentMaterial"},
	}
}

func cascadeStreamManifest() FamilyManifest {
	s := mod + "/cascade.(*Session)."
	sw := mod + "/cascade.(*StreamWriter)."
	sr := mod + "/cascade.(*StreamReader)."
	return FamilyManifest{
		Family:     "cascade_stream",
		SpecFamily: "pqs",
		PublicRoots: []string{
			s + "NewWriter", s + "NewReader",
			sw + "Write", sw + "Rekey", sw + "Close",
			sr + "Read",
		},
		Helpers: []HelperSpec{
			{"stream_seal_frame", sw + "sealStreamFrameLocked"},
			{"stream_read_frame", sr + "readAndOpenFrameLocked"},
			{"stream_process_frame", sr + "processStreamFrameLocked"},
			{"stream_advance_seg", mod + "/cascade.(*epochSlot).advanceStreamSeg"},
			{"stream_build_aad", mod + "/cascade.buildStreamAAD"},
			{"stream_segment_mat", mod + "/cascade.deriveSegmentMaterial"},
		},
	}
}

func sealBoxManifest() FamilyManifest {
	pk := mod + "/sealbox.(*PublicKey)."
	sk := mod + "/sealbox.(*PrivateKey)."
	sw := mod + "/sealbox.(*StreamWriter)."
	sr := mod + "/sealbox.(*StreamReader)."
	ic := mod + "/internal/cascade."
	ics := mod + "/internal/cascade.(*State)."
	ib := mod + "/internal/boxaead."
	ibs := mod + "/internal/boxaead.(*StreamState)."
	return FamilyManifest{
		Family:     "sealbox",
		SpecFamily: "ies",
		PublicRoots: []string{
			mod + "/sealbox.Suite.GenerateKey",
			pk + "Seal", pk + "SealWithPSK", pk + "NewWriter", pk + "NewWriterWithPSK",
			sw + "Write", sw + "Rekey", sw + "Close",
			sk + "Open", sk + "OpenWithPSK", sk + "NewReader", sk + "NewReaderWithPSK",
			sr + "Read",
		},
		Helpers: []HelperSpec{
			{"sealbox_append_seal", pk + "appendSeal"},
			{"sealbox_append_open", sk + "appendOpen"},
			{"sealbox_new_writer", pk + "newWriter"},
			{"sealbox_new_reader", sk + "newReader"},
			{"sealbox_open_stream_hdr", sk + "openStreamHeader"},
			{"ies_new_shake", ic + "newShake"},
			{"ies_pkhash", ic + "ComputePKHash"},
			{"ies_keygen", ic + "DeriveStageSeed"},
			{"ies_init", ic + "Init"},
			{"ies_init_psk", ic + "InitPSK"},
			{"ies_advance_stage", ics + "AdvanceStage"},
			{"ies_mix_psk_final", ics + "MixPSKFinal"},
			{"ies_derive_stream_root", ics + "DeriveStreamRoot"},
			{"ies_seal_header", ic + "SealHeader"},
			{"ies_seal_header_inner", ic + "sealHeader"},
			{"ies_seal_stages", ic + "sealStages"},
			{"ies_seal_stage2", ic + "sealStage2"},
			{"ies_finalize_header", ic + "finalizeCascadeHeader"},
			{"ies_open_header", ic + "OpenHeader"},
			{"ies_open_two_stage", ic + "openTwoStage"},
			{"ies_open_three_stage", ic + "openThreeStage"},
			{"ies_open_three_stage2", ic + "openThreeStage2"},
			{"box_stream_init", ib + "InitStreamState"},
			{"box_stream_write", ibs + "WriteFrame"},
			{"box_stream_write_once", ibs + "writeFrameOnce"},
			{"box_stream_read", ibs + "ReadFrame"},
			{"box_stream_open_body", ibs + "openFrameBody"},
			{"box_stream_rotate_key", ibs + "rotateKey"},
			{"box_stream_rotate_mat", ibs + "rotateKeyMaterial"},
			{"box_seal_single", ib + "SealSingle"},
			{"box_open_single", ib + "OpenSingle"},
			{"box_seal_core", ib + "sealCore"},
			{"box_open_core", ib + "openCore"},
			{"box_raw_seal", ib + "rawSeal"},
			{"box_raw_open", ib + "rawOpen"},
		},
	}
}

func authBoxManifest() FamilyManifest {
	sk := mod + "/authbox.(*SigningKey)."
	rk := mod + "/authbox.(*RecipientPrivateKey)."
	ab := mod + "/authbox."
	return FamilyManifest{
		Family:     "authbox",
		SpecFamily: "ies",
		PublicRoots: []string{
			sk + "SealTo",
			rk + "OpenFrom",
		},
		Helpers: []HelperSpec{
			{"authbox_new_sha3512", ab + "newSHA3512"},
			{"authbox_sum_sha3512", ab + "sumSHA3512"},
			{"authbox_single_bind", ab + "computeSingleBind"},
			{"authbox_sign_single", sk + "signAndPackSingle"},
			{"authbox_verify_single", ab + "verifyAndExtractSingle"},
			{"authbox_append_seal", sk + "AppendSealTo"},
			{"authbox_append_open", rk + "AppendOpenFrom"},
		},
	}
}

func authBoxStreamManifest() FamilyManifest {
	sk := mod + "/authbox.(*SigningKey)."
	rk := mod + "/authbox.(*RecipientPrivateKey)."
	sw := mod + "/authbox.(*StreamWriter)."
	sr := mod + "/authbox.(*StreamReader)."
	ab := mod + "/authbox."
	return FamilyManifest{
		Family:     "authbox_stream",
		SpecFamily: "authbox_stream",
		PublicRoots: []string{
			sk + "NewWriterToWithConfig",
			sw + "Write", sw + "Rekey", sw + "Close",
			rk + "NewReaderFromWithConfig",
			sr + "Read", sr + "VerifyEnd",
		},
		Helpers: []HelperSpec{
			{"authstream_chain0", ab + "computeStreamChain0"},
			{"authstream_delegate_digest", ab + "computeDelegateDigest"},
			{"authstream_chunk_digest", ab + "computeChunkDigest"},
			{"authstream_advance_delegate", ab + "advanceChainDelegate"},
			{"authstream_advance_chunk", ab + "advanceChainChunk"},
			{"authstream_seal_hdr", ab + "sealAuthStreamHeader"},
			{"authstream_emit_delegate", sw + "emitDelegateFrameLocked"},
			{"authstream_sign_chunk", sw + "signChunkLocked"},
			{"authstream_emit_chunk", sw + "emitSignedChunkLocked"},
			{"authstream_open_hdr", ab + "openAuthStreamHeader"},
			{"authstream_handle_delegate", sr + "handleDelegateLocked"},
			{"authstream_handle_chunk", sr + "handleDataOrFinalLocked"},
			{"authstream_verify_chunk", sr + "verifyChunkLocked"},
		},
	}
}

func hpkeManifest() FamilyManifest {
	p := mod + "/hpke."
	kdf := mod + "/hpke.kdfAlgorithm."
	return FamilyManifest{
		Family:     "hpke",
		SpecFamily: "hpke",
		PublicRoots: []string{
			p + "NewSender", p + "NewRecipient",
			p + "NewSenderPSK", p + "NewRecipientPSK",
			mod + "/hpke.(*Sender).Seal", mod + "/hpke.(*Recipient).Open",
			p + "Seal", p + "Open", p + "SealPSK", p + "OpenPSK",
		},
		Helpers: []HelperSpec{
			{"hpke_new_context", p + "newContext"},
			{"hpke_one_stage", p + "newContextOneStage"},
			{"hpke_two_stage", p + "newContextTwoStage"},
			{"hpke_labeled_derive", kdf + "labeledDerive"},
			{"hpke_labeled_extract", kdf + "labeledExtract"},
			{"hpke_labeled_expand", kdf + "labeledExpand"},
			{"hpke_build_suite_id", p + "buildSuiteID"},
			{"hpke_encode_suite_id_core", p + "encodeHPKESuiteIDCore"},
		},
	}
}

func xwingManifest() FamilyManifest {
	p := mod + "/kem/hybrid/xwing."
	return FamilyManifest{
		Family:     "xwing",
		SpecFamily: "hybrid_kem",
		PublicRoots: []string{
			mod + "/kem/hybrid/xwing.(*PublicKey).Encapsulate",
			mod + "/kem/hybrid/xwing.(*PrivateKey).Decapsulate",
		},
		Helpers: []HelperSpec{
			{"xwing_combine", p + "combineSharedSecret"},
			{"xwing_combiner_core", p + "buildXWingCombinerInputCore"},
		},
	}
}

func mlkemECDHManifest() FamilyManifest {
	p := mod + "/kem/hybrid/mlkemecdh."
	return FamilyManifest{
		Family:     "mlkemecdh",
		SpecFamily: "hybrid_kem",
		PublicRoots: []string{
			mod + "/kem/hybrid/mlkemecdh.(*PublicKey).Encapsulate",
			mod + "/kem/hybrid/mlkemecdh.(*PrivateKey).Decapsulate",
		},
		Helpers: []HelperSpec{
			{"mlkemecdh_combine", mod + "/kem/hybrid/mlkemecdh.paramSpec.combineSharedSecret"},
			{"mlkemecdh_combiner_core", p + "buildHybridCombinerInputCore"},
			{"mlkemecdh_label_768", p + "writeHybrid768LabelCore"},
			{"mlkemecdh_label_1024", p + "writeHybrid1024LabelCore"},
			{"mlkemecdh_copy_secrets", p + "copyHybridSecretsCore"},
			{"mlkemecdh_copy_points", p + "copyHybridPointsCore"},
		},
	}
}

func mldsaEd25519Manifest() FamilyManifest {
	p := mod + "/sign/hybrid/mldsaed25519."
	sk := mod + "/sign/hybrid/mldsaed25519.(*PrivateKey)."
	pk := mod + "/sign/hybrid/mldsaed25519.(*PublicKey)."
	return FamilyManifest{
		Family:     "mldsaed25519",
		SpecFamily: "hybrid_sign",
		PublicRoots: []string{
			p + "ImportSeed",
			sk + "Sign", sk + "SignWithOptions",
			sk + "SignDeterministic", sk + "SignDeterministicWithOptions",
			pk + "Verify", pk + "VerifyContext",
		},
		Helpers: []HelperSpec{
			{"comp25519_import_seed", p + "ImportSeed"},
			{"comp25519_msg_rep", p + "buildCompositeMessageRep"},
			{"comp25519_header_core", p + "encodeComposite25519HeaderCore"},
			{"comp25519_digest_core", p + "appendComposite25519DigestCore"},
		},
	}
}

func mldsaEd448Manifest() FamilyManifest {
	p := mod + "/sign/hybrid/mldsaed448."
	sk := mod + "/sign/hybrid/mldsaed448.(*PrivateKey)."
	pk := mod + "/sign/hybrid/mldsaed448.(*PublicKey)."
	return FamilyManifest{
		Family:     "mldsaed448",
		SpecFamily: "hybrid_sign",
		PublicRoots: []string{
			p + "ImportSeed",
			sk + "Sign", sk + "SignWithOptions",
			sk + "SignDeterministic", sk + "SignDeterministicWithOptions",
			pk + "Verify", pk + "VerifyContext",
		},
		Helpers: []HelperSpec{
			{"comp448_import_seed", p + "ImportSeed"},
			{"comp448_msg_rep", p + "buildCompositeMessageRep"},
			{"comp448_header_core", p + "encodeComposite448HeaderCore"},
			{"comp448_digest_core", p + "appendComposite448DigestCore"},
		},
	}
}

func aeadCommitManifest() FamilyManifest {
	ag := mod + "/aead/aegis256."
	agc := mod + "/aead/aegis256.(*Cipher)."
	ctx := mod + "/internal/ctxaead."
	ctxw := mod + "/internal/ctxaead.(*wrapper)."
	ib := mod + "/internal/boxaead."
	return FamilyManifest{
		Family:     "aead_commit",
		SpecFamily: "aead_commit",
		PublicRoots: []string{
			agc + "SealCMT", agc + "OpenCMT",
			mod + "/aead/xaes256gcm.NewCTX",
			mod + "/aead/aesgcmsiv.NewCTX",
			mod + "/sealbox.(*PublicKey).Seal",
			mod + "/sealbox.(*PrivateKey).Open",
			mod + "/authbox.(*SigningKey).SealTo",
			mod + "/authbox.(*RecipientPrivateKey).OpenFrom",
			mod + "/cascade.(*Handshake).WriteFlight",
			mod + "/cascade.(*Handshake).ReadFlight",
		},
		Helpers: []HelperSpec{
			{"aegis_hash_ad", ag + "hashADForCMT"},
			{"aegis_seal_cmt", agc + "SealCMT"},
			{"aegis_open_cmt", agc + "OpenCMT"},
			{"xaes_new_ctx", mod + "/aead/xaes256gcm.NewCTX"},
			{"gcmsiv_new_ctx", mod + "/aead/aesgcmsiv.NewCTX"},
			{"ctxaead_new", ctx + "New"},
			{"ctxaead_seal", ctxw + "Seal"},
			{"ctxaead_open", ctxw + "Open"},
			{"ctxaead_verify_tag", ctxw + "verifyCTXTag"},
			{"ctxaead_compute_tag", ctx + "ComputeTag"},
			{"ctxaead_compute_unchecked", ctx + "computeTagUnchecked"},
			{"boxaead_ctx_domain", ib + "ctxDomain"},
			{"boxaead_compute_ctx", mod + "/internal/boxaead.Op.computeCTXTag"},
			{"boxaead_seal_ctx", ib + "sealCTX"},
			{"boxaead_open_ctx", ib + "openCTX"},
		},
	}
}
