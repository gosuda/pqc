package emit

import (
	"fmt"
	"strings"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/ir"
)

func verifyHybridKEMContract(fam *ir.FamilyIR, roleName string, wantFields []string, wantDomains ...string) (string, error) {
	wantSteps := make([]stepExpect, 0, len(wantDomains)+3)
	for _, dom := range wantDomains {
		wantSteps = append(wantSteps, stepExpect{
			op: ir.OpCombinerInput, domain: dom, inputs: wantFields, exactInputs: true,
		})
	}
	wantSteps = append(wantSteps,
		stepExpect{op: ir.OpHash, calleeSub: "NewSHA3256"},
		stepExpect{op: ir.OpHash, calleeSub: ".Write"},
		stepExpect{op: ir.OpHash, calleeSub: ".Read"},
	)
	if err := verifyRoleOrdered(fam, roleName, wantSteps); err != nil {
		return "", err
	}
	return renderCombinerTupleExpr(wantFields)
}

func renderCombinerTupleExpr(fields []string) (string, error) {
	symMap := map[string]string{
		"SSPQ": "ss1",
		"SSX":  "ss0",
		"SST":  "ss0",
		"CTX":  "epk0",
		"CTT":  "epk0",
		"PKX":  "pk0",
		"PKT":  "pk0",
	}
	parts := make([]string, 0, len(fields))
	for _, f := range fields {
		sym, ok := symMap[f]
		if !ok {
			return "", fmt.Errorf("unknown hybrid KEM combiner field %q", f)
		}
		parts = append(parts, sym)
	}
	return strings.Join(parts, ", "), nil
}

func verifyHybridSignContract(fam *ir.FamilyIR, famName string) (string, error) {
	msgRole, hdrCallee, digCallee, seedRole := hybridSignRoleNames(famName)
	prehash, err := deriveCompositePrehash(fam, msgRole)
	if err != nil {
		return "", err
	}
	contracts := []roleContract{
		{role: msgRole, steps: []stepExpect{
			{op: ir.OpHash},
			{op: ir.OpCompositeMsg, calleeSub: hdrCallee, inputs: []string{"prefix", "lbl", "ctxBytes"}, exactInputs: true},
			{op: ir.OpCompositeMsg, calleeSub: digCallee, inputs: []string{"digest"}, exactInputs: true},
		}},
		{role: seedRole, steps: []stepExpect{
			{op: ir.OpHash, calleeSub: "NewSHAKE256"},
			{op: ir.OpHash, calleeSub: ".Read"},
			{op: ir.OpAssign, calleeSub: "ExpandedSeedCore"},
			{op: ir.OpHash, calleeSub: "newFromComponentSeeds"},
		}},
	}
	if err := verifyContracts(fam, contracts); err != nil {
		return "", err
	}
	return prehash, nil
}

func hybridSignRoleNames(famName string) (msgRole, hdrCallee, digCallee, seedRole string) {
	if famName == "mldsaed448" {
		return "comp448_msg_rep", "encodeComposite448HeaderCore", "appendComposite448DigestCore", "comp448_import_seed"
	}
	return "comp25519_msg_rep", "encodeComposite25519HeaderCore", "appendComposite25519DigestCore", "comp25519_import_seed"
}

func deriveCompositePrehash(fam *ir.FamilyIR, roleName string) (string, error) {
	r, err := findRole(fam, roleName)
	if err != nil {
		return "", err
	}
	for _, s := range r.Steps {
		if s.Op != ir.OpHash {
			continue
		}
		switch {
		case strings.HasSuffix(s.Callee, "crypto/sha512.Sum512"):
			return "sha512", nil
		case strings.HasSuffix(s.Callee, "keccak.NewSHAKE256"):
			return "shake256", nil
		default:
			return "", fmt.Errorf("family %s role %s: unsupported composite pre-hash callee %q",
				fam.Family, roleName, s.Callee)
		}
	}
	return "", fmt.Errorf("family %s role %s: missing pre-hash OpHash step", fam.Family, roleName)
}

func verifyCascadeCommonContract(fam *ir.FamilyIR) error {
	return verifyContracts(fam, []roleContract{
		{role: "common_init_transcript", steps: []stepExpect{
			{op: ir.OpHash, domain: fam.Domains["h0"]},
			{op: ir.OpHKDFExtract, domain: fam.Domains["ck0"]},
		}},
		{role: "common_derive_psk", steps: []stepExpect{
			{op: ir.OpHKDFExtract, domain: fam.Domains["psk_salt"]},
			{op: ir.OpHKDFExpand, domain: fam.Domains["cpace"]},
			{op: ir.OpHKDFExpand, domain: fam.Domains["sym"]},
		}},
		{role: "common_split_keys", steps: []stepExpect{
			{op: ir.OpHKDFExpand, domain: fam.Domains["tr_i2r"]},
			{op: ir.OpHKDFExpand, domain: fam.Domains["tr_r2i"]},
			{op: ir.OpHKDFExpand, domain: fam.Domains["hp_i2r"]},
			{op: ir.OpHKDFExpand, domain: fam.Domains["hp_r2i"]},
			{op: ir.OpHKDFExpand, domain: fam.Domains["ratchet_0"]},
			{op: ir.OpHKDFExpand, domain: fam.Domains["psk_next"]},
			{op: ir.OpHKDFExpand, domain: fam.Domains["psk_id"]},
		}},
	})
}

func verifyCascadeXXContract(fam *ir.FamilyIR) error {
	if err := verifyCascadeCommonContract(fam); err != nil {
		return err
	}
	if err := verifyContracts(fam, cascadeXXF12Contracts()); err != nil {
		return err
	}
	if err := verifyContracts(fam, cascadeXXF34Contracts()); err != nil {
		return err
	}
	return verifyRoleNoOpBefore(fam, "xx_read_f3",
		stepExpect{op: ir.OpGuard, guard: "canDecapsXXStaticCore"},
		stepExpect{op: ir.OpAEADOpen, calleeSub: "processXXBlock3BLocked"},
	)
}

func cascadeXXF12Contracts() []roleContract {
	return []roleContract{
		{role: "xx_write_f1", steps: []stepExpect{
			{op: ir.OpDH, calleeSub: "genClientF1Stage0Locked"},
			{op: ir.OpRand, calleeSub: "generateEphemeralPQ"},
			{op: ir.OpMixHash, label: "xx.f1"},
		}},
		{role: "xx_write_f2", steps: []stepExpect{
			{op: ir.OpKEMEncaps, calleeSub: "encapsToStages"},
			{op: ir.OpDH, calleeSub: "runXXF2ServerStage0Locked"},
			{op: ir.OpMixHash, label: "xx.f2a"},
			{op: ir.OpMixHash, label: "mode"},
			{op: ir.OpMixKey, calleeSub: "mixXXF2KeysLocked"},
			{op: ir.OpAEADSeal, calleeSub: "sealXXF2PayloadLocked"},
			{op: ir.OpMixHash, label: "xx.f2c"},
		}},
		{role: "xx_mix_f2", steps: []stepExpect{
			{op: ir.OpMixKey, calleeSub: ".mixKey"},
			{op: ir.OpMixDH, calleeSub: ".mixDH"},
			{op: ir.OpMixKey, calleeSub: ".mixPQSS"},
			{op: ir.OpMixKey, calleeSub: ".mixKey"},
		}},
		{role: "xx_seal_f2", steps: []stepExpect{
			{op: ir.OpDeriveKeyIV, label: "xx.f2"},
			{op: ir.OpConfirmTag, label: "r1"},
			{op: ir.OpAEADSeal, calleeSub: "hsSeal"},
		}},
		{role: "xx_open_f2", steps: []stepExpect{
			{op: ir.OpDeriveKeyIV, label: "xx.f2"},
			{op: ir.OpConfirmTag, label: "r1"},
			{op: ir.OpAEADOpen, calleeSub: "hsOpen"},
			{op: ir.OpGuard, guard: "verifyConfirmTag"},
			{op: ir.OpMixHash, label: "xx.f2c"},
		}},
	}
}

func cascadeXXF34Contracts() []roleContract {
	return []roleContract{
		{role: "xx_write_f3", steps: []stepExpect{
			{op: ir.OpAEADSeal, calleeSub: "buildXXF3Block3ALocked"},
			{op: ir.OpMixHash, label: "xx.f3a"},
			{op: ir.OpMixKey, calleeSub: "mixXXF3ClientKeysLocked"},
			{op: ir.OpAEADSeal, calleeSub: "sealXXF3Block3BLocked"},
			{op: ir.OpMixHash, label: "xx.f3b"},
		}},
		{role: "xx_read_f3", steps: []stepExpect{
			{op: ir.OpAEADOpen, calleeSub: "openXXBlock3A"},
			{op: ir.OpGuard, guard: "canDecapsXXStaticCore"},
			{op: ir.OpAEADOpen, calleeSub: "processXXBlock3BLocked"},
		}},
		{role: "xx_write_f4", steps: []stepExpect{
			{op: ir.OpKEMEncaps, calleeSub: "encapsToStages"},
			{op: ir.OpDH, calleeSub: "computeEphDH"},
			{op: ir.OpAEADSeal, calleeSub: "sealXXF4Locked"},
			{op: ir.OpMixHash, label: "xx.f4"},
			{op: ir.OpSplitTransport, calleeSub: "finalizeXXKeysLocked"},
		}},
		{role: "xx_process_f4", steps: []stepExpect{
			{op: ir.OpConfirmTag, label: "r2"},
			{op: ir.OpAEADOpen, label: "xx.f4"},
			{op: ir.OpMixHash, label: "xx.f4"},
			{op: ir.OpDH, calleeSub: "dhStatic0"},
			{op: ir.OpGuard, guard: "verifyConfirmTag"},
			{op: ir.OpKEMDecaps, calleeSub: "decapsStaticPQ"},
			{op: ir.OpSplitTransport, calleeSub: "finalizeXXKeysLocked"},
		}},
		{role: "xx_finalize", steps: []stepExpect{
			{op: ir.OpMixDH, calleeSub: ".mixDH"},
			{op: ir.OpMixKey, calleeSub: ".mixPQSS"},
			{op: ir.OpSplitTransport, calleeSub: "splitTransportKeys"},
		}},
	}
}

func verifyCascadeIKContract(fam *ir.FamilyIR, requireResolver bool) error {
	if err := verifyCascadeCommonContract(fam); err != nil {
		return err
	}
	if err := verifyContracts(fam, cascadeIKF1Contracts()); err != nil {
		return err
	}
	if err := verifyContracts(fam, cascadeIKF2Contracts()); err != nil {
		return err
	}
	if err := verifyRoleNoOpBefore(fam, "ik_seal_f1_layers",
		stepExpect{op: ir.OpAEADSeal, calleeSub: "hsSeal"},
		stepExpect{op: ir.OpMixHash, label: "ik.f1c"},
	); err != nil {
		return err
	}
	if requireResolver {
		return verifyRoleOrdered(fam, "ik_resolve_psk", []stepExpect{
			{op: ir.OpGuard, guard: "ErrPSKNotFound"},
			{op: ir.OpHKDFExtract, calleeSub: "derivePSKMaterial"},
			{op: ir.OpRand, calleeSub: "crypto/rand.Read"},
		})
	}
	return nil
}

func cascadeIKF1Contracts() []roleContract {
	return []roleContract{
		{role: "ik_seal_f1_layers", steps: []stepExpect{
			{op: ir.OpMixHash, label: "ik.f1a"},
			{op: ir.OpDH, calleeSub: "computeEphDH"},
			{op: ir.OpMixDH, calleeSub: ".mixDH"},
			{op: ir.OpDeriveKeyIV, label: "ik.f1o"},
			{op: ir.OpKEMEncaps, calleeSub: "invoke:Encapsulate"},
			{op: ir.OpMixHash, label: "ik.f1b"},
			{op: ir.OpMixKey, calleeSub: ".mixKey"},
			{op: ir.OpAEADSeal, calleeSub: "sealIKF1InnerLocked"},
			{op: ir.OpAEADSeal, calleeSub: "hsSeal"},
			{op: ir.OpMixHash, label: "ik.f1c"},
		}},
		{role: "ik_seal_f1_inner", steps: []stepExpect{
			{op: ir.OpAEADSeal, label: "ik.f1i"},
			{op: ir.OpDeriveKeyIV, label: "ik.f1s1"},
			{op: ir.OpKEMEncaps, calleeSub: "invoke:Encapsulate"},
			{op: ir.OpMixHash, label: "ik.f1b2"},
			{op: ir.OpMixKey, calleeSub: ".mixKey"},
			{op: ir.OpAEADSeal, label: "ik.f1i"},
			{op: ir.OpAEADSeal, calleeSub: "hsSeal"},
		}},
		{role: "ik_open_f1_layers", steps: []stepExpect{
			{op: ir.OpMixHash, label: "ik.f1a"},
			{op: ir.OpMixDH, calleeSub: "mixServerIKDH0"},
			{op: ir.OpAEADOpen, label: "ik.f1o"},
			{op: ir.OpAEADOpen, calleeSub: "openIKF1OuterPlaintext"},
		}},
		{role: "ik_open_f1_outer", steps: []stepExpect{
			{op: ir.OpMixHash, label: "ik.f1b"},
			{op: ir.OpKEMDecaps, calleeSub: "decapsAndMixStaticStage"},
			{op: ir.OpAEADOpen, calleeSub: "openIKF1Inner"},
			{op: ir.OpMixHash, label: "ik.f1c"},
		}},
		{role: "ik_open_f1_inner", steps: []stepExpect{
			{op: ir.OpAEADOpen, label: "ik.f1i"},
			{op: ir.OpAEADOpen, label: "ik.f1s1"},
			{op: ir.OpMixHash, label: "ik.f1b2"},
			{op: ir.OpKEMDecaps, calleeSub: "decapsAndMixStaticStage"},
			{op: ir.OpAEADOpen, label: "ik.f1i"},
		}},
	}
}

func cascadeIKF2Contracts() []roleContract {
	return []roleContract{
		{role: "ik_mix_f2_pre", steps: []stepExpect{
			{op: ir.OpMixKey, calleeSub: ".mixKey"},
			{op: ir.OpMixDH, calleeSub: ".mixDH"},
			{op: ir.OpMixDH, calleeSub: ".mixDH"},
			{op: ir.OpMixKey, calleeSub: ".mixPQSS"},
			{op: ir.OpMixKey, calleeSub: ".mixKey"},
		}},
		{role: "ik_seal_f2_layers", steps: []stepExpect{
			{op: ir.OpDeriveKeyIV, label: "ik.f2pre"},
			{op: ir.OpMixKey, calleeSub: ".mixPQSS"},
			{op: ir.OpMixHash, label: "ik.f2s"},
			{op: ir.OpConfirmTag, label: "r1"},
			{op: ir.OpAEADSeal, label: "ik.f2post"},
			{op: ir.OpAEADSeal, calleeSub: "hsSeal"},
			{op: ir.OpMixHash, label: "ik.f2c"},
			{op: ir.OpSplitTransport, calleeSub: "finalizeSplitLocked"},
		}},
		{role: "ik_open_f2_layers", steps: []stepExpect{
			{op: ir.OpAEADOpen, label: "ik.f2pre"},
			{op: ir.OpKEMDecaps, calleeSub: "decapsStaticPQ"},
			{op: ir.OpMixKey, calleeSub: ".mixPQSS"},
			{op: ir.OpMixHash, label: "ik.f2s"},
			{op: ir.OpAEADOpen, calleeSub: "openIKF2InnerLocked"},
		}},
		{role: "ik_open_f2_inner", steps: []stepExpect{
			{op: ir.OpConfirmTag, label: "r1"},
			{op: ir.OpAEADOpen, label: "ik.f2post"},
			{op: ir.OpMixHash, label: "ik.f2c"},
			{op: ir.OpSplitTransport, calleeSub: "finalizeSplitLocked"},
			{op: ir.OpGuard, guard: "verifyConfirmTag"},
		}},
	}
}

func verifyCascadeRatchetContract(fam *ir.FamilyIR) error {
	return verifyContracts(fam, []roleContract{
		{role: "ratchet_hash", steps: []stepExpect{
			{op: ir.OpHash, domain: fam.Domains["ratchet_h"]},
		}},
		{role: "ratchet_rk", steps: []stepExpect{
			{op: ir.OpHash, calleeSub: "Sum512"},
			{op: ir.OpHKDFExtract, calleeSub: "hkdfExtractInto"},
			{op: ir.OpHKDFExtract, calleeSub: "hkdfExtractInto"},
		}},
		{role: "ratchet_keys", steps: []stepExpect{
			{op: ir.OpHash, calleeSub: "computeRatchetHash"},
			{op: ir.OpHKDFExtract, calleeSub: "deriveRatchetRK"},
			{op: ir.OpHash, domain: fam.Domains["ratchet_confirm"]},
			{op: ir.OpHKDFExpand, domain: fam.Domains["ratchet_c_i2r"]},
			{op: ir.OpHKDFExpand, domain: fam.Domains["ratchet_c_r2i"]},
			{op: ir.OpHKDFExpand, domain: fam.Domains["ratchet_hp_i2r"]},
			{op: ir.OpHKDFExpand, domain: fam.Domains["ratchet_hp_r2i"]},
			{op: ir.OpHKDFExpand, domain: fam.Domains["ratchet_root"]},
		}},
		{role: "ratchet_verify_resp", steps: []stepExpect{
			{op: ir.OpDH, calleeSub: "computeEphDH"},
			{op: ir.OpKEMDecaps, calleeSub: "decapsRatchetPQ"},
			{op: ir.OpRatchetKeys, calleeSub: "computeRatchetKeys"},
			{op: ir.OpGuard, guard: "verifyConfirmTag"},
		}},
	})
}

func verifyCascadeStreamContract(fam *ir.FamilyIR) error {
	return verifyContracts(fam, []roleContract{
		{role: "stream_seal_frame", steps: []stepExpect{
			{op: ir.OpAssign, calleeSub: "buildStreamAAD"},
			{op: ir.OpStreamSeal, calleeSub: "segCipher).seal"},
		}},
		{role: "stream_read_frame", steps: []stepExpect{
			{op: ir.OpAssign, calleeSub: "buildStreamAAD"},
			{op: ir.OpStreamOpen, calleeSub: "segCipher).open"},
		}},
		{role: "stream_process_frame", steps: []stepExpect{
			{op: ir.OpStreamRekey, calleeSub: "advanceStreamSeg"},
			{op: ir.OpStreamOpen, calleeSub: "handleStreamPayloadLocked"},
		}},
		{role: "stream_advance_seg", steps: []stepExpect{
			{op: ir.OpSegmentMaterial, calleeSub: "deriveSegmentMaterial"},
			{op: ir.OpStreamInit, calleeSub: "segCipher).init"},
		}},
		{role: "stream_segment_mat", steps: []stepExpect{
			{op: ir.OpHKDFExpand, domain: fam.Domains["seg_k"]},
			{op: ir.OpHKDFExpand, domain: fam.Domains["seg_iv"]},
			{op: ir.OpHKDFExpand, domain: fam.Domains["seg_nxt"]},
		}},
	})
}
