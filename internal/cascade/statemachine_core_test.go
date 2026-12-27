package cascade

import "testing"

func assertCascadeFailClosed(t *testing.T, label string, res cascadeTransition, wantErr uint8) {
	t.Helper()
	if res.ErrCode != wantErr || !res.ZeroizeSecrets || !res.Next.Failed || res.ReadyForDEM {
		t.Fatalf("%s did not fail closed (want err=%d): %+v", label, wantErr, res)
	}
}

func assertCascadeStageOK(t *testing.T, label string, res cascadeTransition, wantIdx uint8) cascadeStageState {
	t.Helper()
	if res.ErrCode != errCascadeOK || res.ZeroizeSecrets || res.ReadyForDEM || res.Next.StageIndex != wantIdx {
		t.Fatalf("%s failed (want idx=%d): %+v", label, wantIdx, res)
	}
	return res.Next
}

func TestCascadeStateMachineCoreTwoStage(t *testing.T) {
	st := initCascadeStageState(false, false)
	if !validCascadeState(st) || canUseCascadeDEM(st) {
		t.Fatal("initial state must be valid and not DEM-ready")
	}
	st = assertCascadeStageOK(t, "stage0", stepCascadeStage0(st, true, true), cascadeStage1)
	st = assertCascadeStageOK(t, "stage1", stepCascadeStage1(st, true, true), cascadeStage2)

	assertCascadeFailClosed(t, "stage2_on_2stage", stepCascadeStage2(st, true, true), errCascadeOrder)

	rf := stepCascadeFinalize(st, false)
	if rf.ErrCode != errCascadeOK || rf.ZeroizeSecrets || !rf.ReadyForDEM || !canUseCascadeDEM(rf.Next) {
		t.Fatalf("finalize failed: %+v", rf)
	}
	assertCascadeFailClosed(t, "double_finalize", stepCascadeFinalize(rf.Next, false), errCascadeAlreadyDone)
}

func TestCascadeStateMachineCoreThreeStageWithPSK(t *testing.T) {
	st := initCascadeStageState(true, true)
	st = assertCascadeStageOK(t, "stage0", stepCascadeStage0(st, true, true), cascadeStage1)
	st = assertCascadeStageOK(t, "stage1", stepCascadeStage1(st, true, true), cascadeStage2)

	assertCascadeFailClosed(t, "premature_finalize", stepCascadeFinalize(st, true), errCascadeOrder)

	st = assertCascadeStageOK(t, "stage2", stepCascadeStage2(st, true, true), cascadeStage3)
	assertCascadeFailClosed(t, "bad_psk", stepCascadeFinalize(st, false), errCascadePSKFailed)

	rf := stepCascadeFinalize(st, true)
	if rf.ErrCode != errCascadeOK || rf.ZeroizeSecrets || !rf.ReadyForDEM || !canUseCascadeDEM(rf.Next) {
		t.Fatalf("3-stage PSK finalize failed: %+v", rf)
	}
}

func TestCascadeStateMachineCoreFailClosedErrors(t *testing.T) {
	st := initCascadeStageState(true, false)
	assertCascadeFailClosed(t, "skip_stage0", stepCascadeStage1(st, true, true), errCascadeOrder)

	badCl := stepCascadeStage0(st, false, true)
	assertCascadeFailClosed(t, "stage0_classical", badCl, errCascadeStageFailed)
	assertCascadeFailClosed(t, "stage0_aead", stepCascadeStage0(st, true, false), errCascadeAEADFailed)
	assertCascadeFailClosed(t, "recover_failed", stepCascadeStage0(badCl.Next, true, true), errCascadeAlreadyDone)

	s1 := stepCascadeStage0(st, true, true).Next
	assertCascadeFailClosed(t, "stage1_kem", stepCascadeStage1(s1, false, true), errCascadeStageFailed)
	assertCascadeFailClosed(t, "stage1_aead", stepCascadeStage1(s1, true, false), errCascadeAEADFailed)

	s2 := stepCascadeStage1(s1, true, true).Next
	assertCascadeFailClosed(t, "stage2_kem", stepCascadeStage2(s2, false, true), errCascadeStageFailed)
	assertCascadeFailClosed(t, "stage2_aead", stepCascadeStage2(s2, true, false), errCascadeAEADFailed)
}
