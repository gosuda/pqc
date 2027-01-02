package emit

import (
	"fmt"
	"slices"
	"strings"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/ir"
)

type stepExpect struct {
	op          ir.StepOp
	calleeSub   string
	domain      string
	label       string
	guard       string
	inputs      []string
	exactInputs bool
}

type roleContract struct {
	role  string
	steps []stepExpect
}

func findRole(fam *ir.FamilyIR, name string) (ir.RoleIR, error) {
	for _, r := range fam.Roles {
		if r.Name == name {
			return r, nil
		}
	}
	return ir.RoleIR{}, fmt.Errorf("family %s: missing lifted role %q", fam.Family, name)
}

func stepMatches(s ir.Step, w stepExpect) bool {
	if s.Op != w.op || !stepMetaMatches(s, w) {
		return false
	}
	return stepInputsMatch(s.Inputs, w.inputs, w.exactInputs)
}

func stepMetaMatches(s ir.Step, w stepExpect) bool {
	if w.calleeSub != "" && !strings.Contains(s.Callee, w.calleeSub) {
		return false
	}
	if w.domain != "" && s.DomainConst != w.domain {
		return false
	}
	if w.label != "" && s.Label != w.label {
		return false
	}
	return w.guard == "" || s.Guard == w.guard
}

func stepInputsMatch(got, want []string, exact bool) bool {
	if len(want) == 0 {
		return true
	}
	if exact {
		return slices.Equal(got, want)
	}
	for _, w := range want {
		if !slices.Contains(got, w) {
			return false
		}
	}
	return true
}

func verifyRoleOrdered(fam *ir.FamilyIR, roleName string, want []stepExpect) error {
	r, err := findRole(fam, roleName)
	if err != nil {
		return err
	}
	cursor := 0
	for _, w := range want {
		found := -1
		for i := cursor; i < len(r.Steps); i++ {
			if stepMatches(r.Steps[i], w) {
				found = i
				break
			}
		}
		if found < 0 {
			return fmt.Errorf("family %s role %s: missing ordered SSA step (%s callee=%q dom=%q lbl=%q guard=%q inputs=%v) after index %d",
				fam.Family, roleName, w.op, w.calleeSub, w.domain, w.label, w.guard, w.inputs, cursor)
		}
		cursor = found + 1
	}
	return nil
}

func findFirstStepIndex(steps []ir.Step, want stepExpect) int {
	for i, s := range steps {
		if stepMatches(s, want) {
			return i
		}
	}
	return -1
}

func verifyRoleNoOpBefore(fam *ir.FamilyIR, roleName string, first, second stepExpect) error {
	r, err := findRole(fam, roleName)
	if err != nil {
		return err
	}
	firstIdx := findFirstStepIndex(r.Steps, first)
	secondIdx := findFirstStepIndex(r.Steps, second)
	if firstIdx < 0 || secondIdx < 0 || secondIdx < firstIdx {
		return fmt.Errorf("family %s role %s: required strict ordering (%s:%s before %s:%s) violated (indices %d vs %d)",
			fam.Family, roleName, first.op, first.calleeSub, second.op, second.calleeSub, firstIdx, secondIdx)
	}
	return nil
}

func verifyContracts(fam *ir.FamilyIR, contracts []roleContract) error {
	for _, c := range contracts {
		if err := verifyRoleOrdered(fam, c.role, c.steps); err != nil {
			return err
		}
	}
	return nil
}

func verifyAEADCommitContract(fam *ir.FamilyIR) error {
	if err := verifyAEADCoreContracts(fam); err != nil {
		return err
	}
	if err := verifyBoxAEADCTXContracts(fam); err != nil {
		return err
	}
	return verifyRoleNoOpBefore(fam, "ctxaead_open",
		stepExpect{op: ir.OpCTXTag, calleeSub: "verifyCTXTag"},
		stepExpect{op: ir.OpAEADOpen, calleeSub: "invoke:Open"},
	)
}

func verifyAEADCoreContracts(fam *ir.FamilyIR) error {
	return verifyContracts(fam, []roleContract{
		{role: "aegis_hash_ad", steps: []stepExpect{
			{op: ir.OpHash, calleeSub: "NewSHA3512"},
			{op: ir.OpHash, calleeSub: ".Write", domain: fam.Domains["aegis256_cmt_ad"]},
			{op: ir.OpHash, calleeSub: ".Write", inputs: []string{"ad"}},
			{op: ir.OpHash, calleeSub: ".Read"},
		}},
		{role: "aegis_seal_cmt", steps: []stepExpect{
			{op: ir.OpHash, calleeSub: "hashADForCMT"},
			{op: ir.OpAEADSeal, calleeSub: "SealRaw256"},
		}},
		{role: "aegis_open_cmt", steps: []stepExpect{
			{op: ir.OpHash, calleeSub: "hashADForCMT"},
			{op: ir.OpAEADOpen, calleeSub: "OpenRaw256"},
		}},
		{role: "xaes_new_ctx", steps: []stepExpect{
			{op: ir.OpAEADSeal, calleeSub: "newXAESCipher"},
			{op: ir.OpCTXNew, calleeSub: "ctxaead.New", domain: fam.Domains["standalone_ctx_xaes"]},
		}},
		{role: "gcmsiv_new_ctx", steps: []stepExpect{
			{op: ir.OpAEADSeal, calleeSub: "newAeadCipher"},
			{op: ir.OpCTXNew, calleeSub: "ctxaead.New", domain: fam.Domains["standalone_ctx_gcmsiv"]},
		}},
		{role: "ctxaead_new", steps: []stepExpect{{op: ir.OpAssign, label: "field:domain"}}},
		{role: "ctxaead_seal", steps: []stepExpect{
			{op: ir.OpAEADSeal, calleeSub: "invoke:Seal"},
			{op: ir.OpCTXTag, calleeSub: "ctxaead.ComputeTag"},
		}},
	})
}

func verifyBoxAEADCTXContracts(fam *ir.FamilyIR) error {
	return verifyContracts(fam, []roleContract{
		{role: "ctxaead_open", steps: []stepExpect{
			{op: ir.OpCTXTag, calleeSub: "verifyCTXTag"},
			{op: ir.OpAEADOpen, calleeSub: "invoke:Open"},
		}},
		{role: "ctxaead_verify_tag", steps: []stepExpect{
			{op: ir.OpCTXTag, calleeSub: "ctxaead.ComputeTag"},
			{op: ir.OpGuard, guard: "equalCTXTag"},
		}},
		{role: "ctxaead_compute_unchecked", steps: []stepExpect{
			{op: ir.OpHash, calleeSub: "New512_256"},
			{op: ir.OpHash, calleeSub: "invoke:Write"},
			{op: ir.OpHash, calleeSub: "invoke:Sum"},
		}},
		{role: "boxaead_ctx_domain", steps: []stepExpect{
			{op: ir.OpAssign, domain: fam.Domains["ctx_xchacha"]},
			{op: ir.OpAssign, domain: fam.Domains["ctx_xaes"]},
			{op: ir.OpAssign, domain: fam.Domains["ctx_gcmsiv"]},
		}},
		{role: "boxaead_seal_ctx", steps: []stepExpect{
			{op: ir.OpAEADSeal, calleeSub: "rawSeal"},
			{op: ir.OpCTXTag, calleeSub: "computeCTXTag"},
		}},
		{role: "boxaead_open_ctx", steps: []stepExpect{
			{op: ir.OpCTXTag, calleeSub: "computeCTXTag"},
			{op: ir.OpAEADOpen, calleeSub: "rawOpen"},
		}},
	})
}

func verifyHPKEContract(fam *ir.FamilyIR) error {
	ver := fam.Domains["version"]
	contracts := []roleContract{
		{role: "hpke_new_context", steps: []stepExpect{
			{op: ir.OpAssign, calleeSub: "buildSuiteID"},
			{op: ir.OpLabeledDerive, calleeSub: "newContextOneStage"},
			{op: ir.OpLabeledExtract, calleeSub: "newContextTwoStage"},
		}},
		{role: "hpke_one_stage", steps: []stepExpect{
			{op: ir.OpLabeledDerive, domain: ver, label: "secret"},
			{op: ir.OpAssign, calleeSub: "finishContext"},
		}},
		{role: "hpke_two_stage", steps: []stepExpect{
			{op: ir.OpLabeledExtract, domain: ver, label: "psk_id_hash"},
			{op: ir.OpLabeledExtract, domain: ver, label: "info_hash"},
			{op: ir.OpLabeledExtract, domain: ver, label: "secret"},
			{op: ir.OpLabeledExpand, domain: ver, label: "key"},
			{op: ir.OpLabeledExpand, domain: ver, label: "exp"},
			{op: ir.OpLabeledExpand, domain: ver, label: "base_nonce"},
			{op: ir.OpAssign, calleeSub: "finishContext"},
		}},
		{role: "hpke_labeled_derive", steps: []stepExpect{
			{op: ir.OpHash, calleeSub: "NewSHAKE128"},
			{op: ir.OpHash, calleeSub: ".Write"},
			{op: ir.OpHash, calleeSub: ".Read"},
			{op: ir.OpHash, calleeSub: "NewSHAKE256"},
		}},
		{role: "hpke_labeled_extract", steps: []stepExpect{
			{op: ir.OpHash, calleeSub: "hashFunc"},
			{op: ir.OpHKDFExtract, calleeSub: "hkdf.Extract"},
		}},
		{role: "hpke_labeled_expand", steps: []stepExpect{
			{op: ir.OpHash, calleeSub: "hashFunc"},
			{op: ir.OpHKDFExpand, calleeSub: "hkdf.Expand"},
		}},
		{role: "hpke_build_suite_id", steps: []stepExpect{
			{op: ir.OpAssign, domain: fam.Domains["suite_private"]},
			{op: ir.OpAssign, domain: fam.Domains["suite_std"]},
		}},
	}
	return verifyContracts(fam, contracts)
}

func verifyIESContract(sealFam *ir.FamilyIR, requirePSK, requireStream bool) error {
	if err := verifyContracts(sealFam, iesBaseContracts(sealFam)); err != nil {
		return err
	}
	if err := verifyContracts(sealFam, iesStageContracts()); err != nil {
		return err
	}
	if requirePSK {
		if err := verifyIESPSKContracts(sealFam); err != nil {
			return err
		}
	}
	if requireStream {
		return verifyIESStreamContracts(sealFam)
	}
	return nil
}

func iesBaseContracts(sealFam *ir.FamilyIR) []roleContract {
	return []roleContract{
		{role: "sealbox_append_seal", steps: []stepExpect{
			{op: ir.OpKEMEncaps, calleeSub: "SealHeader"},
			{op: ir.OpAEADSeal, calleeSub: "SealSingle"},
		}},
		{role: "sealbox_append_open", steps: []stepExpect{
			{op: ir.OpKEMDecaps, calleeSub: "openEnvelope"},
			{op: ir.OpAEADOpen, calleeSub: "OpenSingle"},
		}},
		{role: "ies_init", steps: []stepExpect{
			{op: ir.OpHash, domain: sealFam.Domains["h0"]},
			{op: ir.OpHash, domain: sealFam.Domains["ck0"]},
		}},
		{role: "ies_advance_stage", steps: []stepExpect{
			{op: ir.OpHash, domain: sealFam.Domains["hi"]},
			{op: ir.OpHash, domain: sealFam.Domains["step"]},
		}},
		{role: "ies_seal_header_inner", steps: []stepExpect{
			{op: ir.OpDH, calleeSub: "stage0Encap"},
			{op: ir.OpHash, calleeSub: "initCascadeState"},
			{op: ir.OpHKDFExpand, calleeSub: "AdvanceStage"},
			{op: ir.OpKEMEncaps, calleeSub: "sealStages"},
		}},
		{role: "ies_finalize_header", steps: []stepExpect{
			{op: ir.OpHKDFExpand, calleeSub: "MixPSKFinal"},
			{op: ir.OpGuard, guard: "canUseCascadeDEM"},
		}},
	}
}

func iesStageContracts() []roleContract {
	return []roleContract{
		{role: "ies_seal_stages", steps: []stepExpect{
			{op: ir.OpKEMEncaps, calleeSub: "invoke:Encapsulate"},
			{op: ir.OpHKDFExpand, calleeSub: "AdvanceStage"},
			{op: ir.OpAEADSeal, calleeSub: "SealSingle"},
			{op: ir.OpKEMEncaps, calleeSub: "sealStage2"},
		}},
		{role: "ies_seal_stage2", steps: []stepExpect{
			{op: ir.OpKEMEncaps, calleeSub: "invoke:Encapsulate"},
			{op: ir.OpHKDFExpand, calleeSub: "AdvanceStage"},
			{op: ir.OpAEADSeal, calleeSub: "SealSingle"},
			{op: ir.OpAEADSeal, calleeSub: "SealSingle"},
		}},
		{role: "ies_open_header", steps: []stepExpect{
			{op: ir.OpDH, calleeSub: "stage0Decap"},
			{op: ir.OpHash, calleeSub: "initCascadeState"},
			{op: ir.OpHKDFExpand, calleeSub: "AdvanceStage"},
			{op: ir.OpAEADOpen, calleeSub: "OpenSingle"},
			{op: ir.OpKEMDecaps, calleeSub: "openTwoStage"},
			{op: ir.OpKEMDecaps, calleeSub: "openThreeStage"},
		}},
		{role: "ies_open_two_stage", steps: []stepExpect{
			{op: ir.OpKEMDecaps, calleeSub: "invoke:Decapsulate"},
			{op: ir.OpHKDFExpand, calleeSub: "AdvanceStage"},
		}},
		{role: "ies_open_three_stage", steps: []stepExpect{
			{op: ir.OpKEMDecaps, calleeSub: "invoke:Decapsulate"},
			{op: ir.OpHKDFExpand, calleeSub: "AdvanceStage"},
			{op: ir.OpAEADOpen, calleeSub: "OpenSingle"},
			{op: ir.OpKEMDecaps, calleeSub: "openThreeStage2"},
		}},
		{role: "ies_open_three_stage2", steps: []stepExpect{
			{op: ir.OpKEMDecaps, calleeSub: "invoke:Decapsulate"},
			{op: ir.OpHKDFExpand, calleeSub: "AdvanceStage"},
		}},
	}
}

func verifyIESPSKContracts(sealFam *ir.FamilyIR) error {
	return verifyContracts(sealFam, []roleContract{
		{role: "ies_init_psk", steps: []stepExpect{
			{op: ir.OpHash, domain: sealFam.Domains["h0"]},
			{op: ir.OpHash, domain: sealFam.Domains["ck0_psk"]},
		}},
		{role: "ies_mix_psk_final", steps: []stepExpect{
			{op: ir.OpHash, domain: sealFam.Domains["psk_final"]},
		}},
	})
}

func verifyIESStreamContracts(sealFam *ir.FamilyIR) error {
	return verifyContracts(sealFam, []roleContract{
		{role: "sealbox_new_writer", steps: []stepExpect{
			{op: ir.OpKEMEncaps, calleeSub: "SealHeader"},
			{op: ir.OpStreamInit, calleeSub: "DeriveStreamRoot"},
			{op: ir.OpStreamInit, calleeSub: "InitStreamState"},
		}},
		{role: "sealbox_open_stream_hdr", steps: []stepExpect{
			{op: ir.OpKEMDecaps, calleeSub: "openEnvelope"},
			{op: ir.OpStreamInit, calleeSub: "DeriveStreamRoot"},
		}},
		{role: "ies_derive_stream_root", steps: []stepExpect{
			{op: ir.OpHash, domain: sealFam.Domains["stream"]},
		}},
		{role: "box_stream_init", steps: []stepExpect{
			{op: ir.OpHash, domain: sealFam.Domains["aead_commit.stream_init"]},
		}},
		{role: "box_stream_write_once", steps: []stepExpect{
			{op: ir.OpAssign, calleeSub: "buildNonce"},
			{op: ir.OpAssign, calleeSub: "buildFrameAAD"},
			{op: ir.OpAEADSeal, domain: sealFam.Domains["aead_commit.stream_ctx"]},
		}},
		{role: "box_stream_read", steps: []stepExpect{
			{op: ir.OpStreamOpen, calleeSub: "openFrameBody"},
			{op: ir.OpGuard, guard: "CheckNoTrailingData"},
		}},
		{role: "box_stream_rotate_mat", steps: []stepExpect{
			{op: ir.OpHash, domain: sealFam.Domains["aead_commit.stream_rekey"]},
		}},
	})
}

func verifyAuthBoxContract(sealFam, authFam *ir.FamilyIR) error {
	if err := verifyIESContract(sealFam, false, false); err != nil {
		return err
	}
	contracts := []roleContract{
		{role: "authbox_single_bind", steps: []stepExpect{
			{op: ir.OpHash, calleeSub: "sumSHA3512"},
			{op: ir.OpHash, calleeSub: "newSHA3512"},
			{op: ir.OpHash, domain: authFam.Domains["authbox_sig"]},
			{op: ir.OpHash, calleeSub: ".sum"},
		}},
		{role: "authbox_sign_single", steps: []stepExpect{
			{op: ir.OpHash, calleeSub: "computeSingleBind"},
			{op: ir.OpSign, domain: authFam.Domains["authbox_ctx"]},
		}},
		{role: "authbox_verify_single", steps: []stepExpect{
			{op: ir.OpHash, calleeSub: "computeSingleBind"},
			{op: ir.OpVerify, domain: authFam.Domains["authbox_ctx"]},
			{op: ir.OpGuard, guard: "decideAfterVerify"},
		}},
		{role: "authbox_append_seal", steps: []stepExpect{
			{op: ir.OpKEMEncaps, calleeSub: "SealHeader"},
			{op: ir.OpSign, calleeSub: "signAndPackSingle"},
			{op: ir.OpAEADSeal, calleeSub: "SealSingle"},
		}},
		{role: "authbox_append_open", steps: []stepExpect{
			{op: ir.OpKEMDecaps, calleeSub: "openHeader"},
			{op: ir.OpAEADOpen, calleeSub: "OpenSingle"},
			{op: ir.OpGuard, guard: "decideAfterAEAD"},
			{op: ir.OpVerify, calleeSub: "verifyAndExtractSingle"},
		}},
	}
	if err := verifyContracts(authFam, contracts); err != nil {
		return err
	}
	return verifyRoleNoOpBefore(authFam, "authbox_append_open",
		stepExpect{op: ir.OpGuard, guard: "decideAfterAEAD"},
		stepExpect{op: ir.OpVerify, calleeSub: "verifyAndExtractSingle"},
	)
}

func verifyAuthBoxStreamContract(asFam, sealFam *ir.FamilyIR) error {
	if err := verifyIESContract(sealFam, false, true); err != nil {
		return err
	}
	contracts := []roleContract{
		{role: "authstream_chain0", steps: []stepExpect{
			{op: ir.OpHash, calleeSub: "sumSHA3512"},
			{op: ir.OpHash, domain: asFam.Domains["init"]},
		}},
		{role: "authstream_delegate_digest", steps: []stepExpect{
			{op: ir.OpHash, domain: asFam.Domains["delegate"]},
		}},
		{role: "authstream_chunk_digest", steps: []stepExpect{
			{op: ir.OpHash, calleeSub: "sumSHA3512"},
			{op: ir.OpHash, domain: asFam.Domains["chunk_msg"]},
		}},
		{role: "authstream_advance_delegate", steps: []stepExpect{
			{op: ir.OpHash, domain: asFam.Domains["chain"]},
		}},
		{role: "authstream_advance_chunk", steps: []stepExpect{
			{op: ir.OpHash, domain: asFam.Domains["chain"]},
		}},
		{role: "authstream_emit_delegate", steps: []stepExpect{
			{op: ir.OpRand, calleeSub: "indirect:"},
			{op: ir.OpHash, calleeSub: "computeDelegateDigest"},
			{op: ir.OpSign, domain: asFam.Domains["delegate_sig"]},
			{op: ir.OpStreamSeal, calleeSub: "WriteFrame", inputs: []string{"3:uint8"}},
			{op: ir.OpHash, calleeSub: "advanceChainDelegate"},
		}},
		{role: "authstream_sign_chunk", steps: []stepExpect{
			{op: ir.OpSign, calleeSub: "indirect:", domain: asFam.Domains["chunk_sig"]},
			{op: ir.OpSign, calleeSub: "signWithContext", domain: asFam.Domains["chunk_sig"]},
		}},
		{role: "authstream_handle_delegate", steps: []stepExpect{
			{op: ir.OpGuard, guard: "canVerifyDelegateFrame"},
			{op: ir.OpHash, calleeSub: "computeDelegateDigest"},
			{op: ir.OpVerify, calleeSub: "indirect:", domain: asFam.Domains["delegate_sig"]},
			{op: ir.OpHash, calleeSub: "advanceChainDelegate"},
		}},
		{role: "authstream_handle_chunk", steps: []stepExpect{
			{op: ir.OpGuard, guard: "canVerifyDataOrFinalFrame"},
			{op: ir.OpHash, calleeSub: "computeChunkDigest"},
			{op: ir.OpVerify, calleeSub: "verifyChunkLocked"},
			{op: ir.OpHash, calleeSub: "advanceChainChunk"},
		}},
		{role: "authstream_verify_chunk", steps: []stepExpect{
			{op: ir.OpVerify, calleeSub: "indirect:", domain: asFam.Domains["chunk_sig"]},
		}},
	}
	return verifyContracts(asFam, contracts)
}
