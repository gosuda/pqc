package cascade

// Layer 1 Gobra-subset pure state machine for serial cascaded KEM/AEAD stage
// progression (2-stage: classical + PQ1; 3-stage: classical + PQ1 + PQ2/PQ3).
// Free of sync, runtime, any, clear, and range loops.

const (
	cascadeStage0 uint8 = 0
	cascadeStage1 uint8 = 1
	cascadeStage2 uint8 = 2
	cascadeStage3 uint8 = 3

	cascadeTotalTwoStages   uint8 = 2
	cascadeTotalThreeStages uint8 = 3

	errCascadeOK          uint8 = 0
	errCascadeOrder       uint8 = 1
	errCascadeStageFailed uint8 = 2
	errCascadeAEADFailed  uint8 = 3
	errCascadePSKFailed   uint8 = 4
	errCascadeAlreadyDone uint8 = 5
)

// cascadeStageState captures the verified progression of cascaded KEM/AEAD header stages.
type cascadeStageState struct {
	TotalStages uint8
	StageIndex  uint8
	Stage0Done  bool
	Stage1Done  bool
	Stage2Done  bool
	HasPSK      bool
	PSKMixed    bool
	Sealed      bool
	Failed      bool
}

// cascadeTransition is the output of a single cascade state transition.
// On any error (ErrCode != errCascadeOK), ZeroizeSecrets is guaranteed true,
// ReadyForDEM is guaranteed false, and Next.Failed is guaranteed true.
type cascadeTransition struct {
	Next           cascadeStageState
	ZeroizeSecrets bool
	ReadyForDEM    bool
	ErrCode        uint8
}

/*@
pure
decreases
@*/

func validCascadeStageFlags(st cascadeStageState) bool {
	return (st.Stage0Done == (st.StageIndex >= cascadeStage1)) &&
		(st.Stage1Done == (st.StageIndex >= cascadeStage2)) &&
		(st.Stage2Done == (st.StageIndex >= cascadeStage3))
}

/*@
pure
decreases
@*/

func cascadeAllStagesComplete(st cascadeStageState) bool {
	return st.Stage0Done && st.Stage1Done &&
		st.StageIndex == st.TotalStages &&
		(st.TotalStages == cascadeTotalTwoStages || st.Stage2Done) &&
		(!st.HasPSK || st.PSKMixed)
}

/*@
pure
decreases
@*/

func validCascadeState(st cascadeStageState) bool {
	return (st.TotalStages == cascadeTotalTwoStages || st.TotalStages == cascadeTotalThreeStages) &&
		st.StageIndex <= st.TotalStages &&
		(!st.Failed || !st.Sealed) &&
		validCascadeStageFlags(st) &&
		(!st.Sealed || (!st.Failed && cascadeAllStagesComplete(st)))
}

/*@
requires validCascadeState(st) && 0 <= st.StageIndex && 0 < errCode
ensures  validCascadeState(res.Next)
ensures  res.Next.Failed && !res.Next.Sealed
ensures  res.ZeroizeSecrets && !res.ReadyForDEM && res.ErrCode == errCode
@*/

func failCascadeTransition(st cascadeStageState, errCode uint8) (res cascadeTransition) {
	failed := st
	failed.Failed = true
	failed.Sealed = false
	return cascadeTransition{
		Next:           failed,
		ZeroizeSecrets: true,
		ReadyForDEM:    false,
		ErrCode:        errCode,
	}
}

/*@
requires true
ensures  validCascadeState(st) && 0 <= st.StageIndex
ensures  hasStage2 ==> st.TotalStages == cascadeTotalThreeStages
ensures  !hasStage2 ==> st.TotalStages == cascadeTotalTwoStages
ensures  st.StageIndex == cascadeStage0
ensures  !st.Stage0Done && !st.Stage1Done && !st.Stage2Done && !st.Sealed && !st.Failed
ensures  st.HasPSK == hasPSK && !st.PSKMixed
@*/

func initCascadeStageState(hasStage2 bool, hasPSK bool) (st cascadeStageState) {
	total := cascadeTotalTwoStages
	if hasStage2 {
		total = cascadeTotalThreeStages
	}
	return cascadeStageState{
		TotalStages: total,
		StageIndex:  cascadeStage0,
		Stage0Done:  false,
		Stage1Done:  false,
		Stage2Done:  false,
		HasPSK:      hasPSK,
		PSKMixed:    false,
		Sealed:      false,
		Failed:      false,
	}
}

/*@
requires 0 <= st.StageIndex
ensures  validCascadeState(res.Next)
ensures  (!validCascadeState(st) || st.Failed || st.Sealed || st.StageIndex != cascadeStage0 || !classicalOK || !aeadOK) ==>
	(res.Next.Failed && !res.Next.Sealed && res.ZeroizeSecrets && !res.ReadyForDEM && res.ErrCode != errCascadeOK)
ensures  (validCascadeState(st) && !st.Failed && !st.Sealed && st.StageIndex == cascadeStage0 && classicalOK && aeadOK) ==>
	(!res.Next.Failed && !res.Next.Sealed && res.Next.StageIndex == cascadeStage1 &&
		res.Next.Stage0Done && !res.Next.Stage1Done && !res.Next.Stage2Done &&
		!res.ZeroizeSecrets && !res.ReadyForDEM && res.ErrCode == errCascadeOK)
@*/

func stepCascadeStage0(st cascadeStageState, classicalOK bool, aeadOK bool) (res cascadeTransition) {
	if !validCascadeState(st) {
		return cascadeTransition{
			Next:           cascadeStageState{TotalStages: cascadeTotalTwoStages, Failed: true},
			ZeroizeSecrets: true,
			ReadyForDEM:    false,
			ErrCode:        errCascadeOrder,
		}
	}
	if st.Failed || st.Sealed {
		return failCascadeTransition(st, errCascadeAlreadyDone)
	}
	if st.StageIndex != cascadeStage0 {
		return failCascadeTransition(st, errCascadeOrder)
	}
	if !classicalOK {
		return failCascadeTransition(st, errCascadeStageFailed)
	}
	if !aeadOK {
		return failCascadeTransition(st, errCascadeAEADFailed)
	}
	next := st
	next.StageIndex = cascadeStage1
	next.Stage0Done = true
	return cascadeTransition{
		Next:           next,
		ZeroizeSecrets: false,
		ReadyForDEM:    false,
		ErrCode:        errCascadeOK,
	}
}

/*@
requires 0 <= st.StageIndex
ensures  validCascadeState(res.Next)
ensures  (!validCascadeState(st) || st.Failed || st.Sealed || !st.Stage0Done || st.StageIndex != cascadeStage1 || !kemOK || !aeadOK) ==>
	(res.Next.Failed && !res.Next.Sealed && res.ZeroizeSecrets && !res.ReadyForDEM && res.ErrCode != errCascadeOK)
ensures  (validCascadeState(st) && !st.Failed && !st.Sealed && st.Stage0Done && st.StageIndex == cascadeStage1 && kemOK && aeadOK) ==>
	(!res.Next.Failed && !res.Next.Sealed && res.Next.StageIndex == cascadeStage2 &&
		res.Next.Stage0Done && res.Next.Stage1Done && !res.Next.Stage2Done &&
		!res.ZeroizeSecrets && !res.ReadyForDEM && res.ErrCode == errCascadeOK)
@*/

func stepCascadeStage1(st cascadeStageState, kemOK bool, aeadOK bool) (res cascadeTransition) {
	if !validCascadeState(st) {
		return cascadeTransition{
			Next:           cascadeStageState{TotalStages: cascadeTotalTwoStages, Failed: true},
			ZeroizeSecrets: true,
			ReadyForDEM:    false,
			ErrCode:        errCascadeOrder,
		}
	}
	if st.Failed || st.Sealed {
		return failCascadeTransition(st, errCascadeAlreadyDone)
	}
	if !st.Stage0Done || st.StageIndex != cascadeStage1 {
		return failCascadeTransition(st, errCascadeOrder)
	}
	if !kemOK {
		return failCascadeTransition(st, errCascadeStageFailed)
	}
	if !aeadOK {
		return failCascadeTransition(st, errCascadeAEADFailed)
	}
	next := st
	next.StageIndex = cascadeStage2
	next.Stage1Done = true
	return cascadeTransition{
		Next:           next,
		ZeroizeSecrets: false,
		ReadyForDEM:    false,
		ErrCode:        errCascadeOK,
	}
}

/*@
pure
decreases
@*/

func readyForCascadeStage2(st cascadeStageState) bool {
	return st.TotalStages == cascadeTotalThreeStages && st.Stage0Done && st.Stage1Done && st.StageIndex == cascadeStage2
}

/*@
requires 0 <= st.StageIndex
ensures  validCascadeState(res.Next)
ensures  (!validCascadeState(st) || st.Failed || st.Sealed || st.TotalStages != cascadeTotalThreeStages || !st.Stage0Done || !st.Stage1Done || st.StageIndex != cascadeStage2 || !kemOK || !aeadOK) ==>
	(res.Next.Failed && !res.Next.Sealed && res.ZeroizeSecrets && !res.ReadyForDEM && res.ErrCode != errCascadeOK)
ensures  (validCascadeState(st) && !st.Failed && !st.Sealed && st.TotalStages == cascadeTotalThreeStages && st.Stage0Done && st.Stage1Done && st.StageIndex == cascadeStage2 && kemOK && aeadOK) ==>
	(!res.Next.Failed && !res.Next.Sealed && res.Next.StageIndex == cascadeStage3 &&
		res.Next.Stage0Done && res.Next.Stage1Done && res.Next.Stage2Done &&
		!res.ZeroizeSecrets && !res.ReadyForDEM && res.ErrCode == errCascadeOK)
@*/

func stepCascadeStage2(st cascadeStageState, kemOK bool, aeadOK bool) (res cascadeTransition) {
	if !validCascadeState(st) {
		return cascadeTransition{
			Next:           cascadeStageState{TotalStages: cascadeTotalTwoStages, Failed: true},
			ZeroizeSecrets: true,
			ReadyForDEM:    false,
			ErrCode:        errCascadeOrder,
		}
	}
	if st.Failed || st.Sealed {
		return failCascadeTransition(st, errCascadeAlreadyDone)
	}
	if !readyForCascadeStage2(st) {
		return failCascadeTransition(st, errCascadeOrder)
	}
	if !kemOK {
		return failCascadeTransition(st, errCascadeStageFailed)
	}
	if !aeadOK {
		return failCascadeTransition(st, errCascadeAEADFailed)
	}
	next := st
	next.StageIndex = cascadeStage3
	next.Stage2Done = true
	return cascadeTransition{
		Next:           next,
		ZeroizeSecrets: false,
		ReadyForDEM:    false,
		ErrCode:        errCascadeOK,
	}
}

/*@
requires 0 <= st.StageIndex
ensures  validCascadeState(res.Next)
ensures  (!validCascadeState(st) || st.Failed || st.Sealed || st.StageIndex != st.TotalStages || (st.HasPSK && !pskMixOK)) ==>
	(res.Next.Failed && !res.Next.Sealed && res.ZeroizeSecrets && !res.ReadyForDEM && res.ErrCode != errCascadeOK)
ensures  (validCascadeState(st) && !st.Failed && !st.Sealed && st.StageIndex == st.TotalStages && (!st.HasPSK || pskMixOK)) ==>
	(!res.Next.Failed && res.Next.Sealed && cascadeAllStagesComplete(res.Next) &&
		!res.ZeroizeSecrets && res.ReadyForDEM && res.ErrCode == errCascadeOK)
@*/

func stepCascadeFinalize(st cascadeStageState, pskMixOK bool) (res cascadeTransition) {
	if !validCascadeState(st) {
		return cascadeTransition{
			Next:           cascadeStageState{TotalStages: cascadeTotalTwoStages, Failed: true},
			ZeroizeSecrets: true,
			ReadyForDEM:    false,
			ErrCode:        errCascadeOrder,
		}
	}
	if st.Failed || st.Sealed {
		return failCascadeTransition(st, errCascadeAlreadyDone)
	}
	if st.StageIndex != st.TotalStages {
		return failCascadeTransition(st, errCascadeOrder)
	}
	if st.HasPSK && !pskMixOK {
		return failCascadeTransition(st, errCascadePSKFailed)
	}
	next := st
	next.PSKMixed = st.HasPSK
	next.Sealed = true
	return cascadeTransition{
		Next:           next,
		ZeroizeSecrets: false,
		ReadyForDEM:    true,
		ErrCode:        errCascadeOK,
	}
}

// Total predicate matching Spec.Refinement.RootProtocols.boxcascade_statePredicates_refines_spec.
/*@
requires true
ensures  allow == (!st.Failed && st.Sealed && cascadeAllStagesComplete(st))
@*/

func canUseCascadeDEM(st cascadeStageState) (allow bool) {
	if st.Failed || !st.Sealed {
		return false
	}
	return cascadeAllStagesComplete(st)
}
