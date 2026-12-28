package faest

import "testing"

func TestFAESTCoreVerifiedLayout(t *testing.T) {
	all := []Parameters{FAEST128f(), FAEST128s(), FAEST192f(), FAEST256f()}
	for _, p := range all {
		spec, ok := faestParamSpecForID(p.id)
		if !ok {
			t.Fatalf("faestParamSpecForID(%d) failed", p.id)
		}
		lay, ok := faestComputeLayout(spec)
		if !ok || int(lay.sigSize) != p.voleCfg().ProofSize() {
			t.Fatalf("%s layout failed: ok=%v sigSize=%d", p, ok, lay.sigSize)
		}
		if !faestValidateKeyLengths(spec, p.PublicKeySize(), p.PrivateKeySize()) {
			t.Fatalf("%s key length validation failed", p)
		}
		if !faestValidateSigLen(spec, p.SignatureSize()) {
			t.Fatalf("%s sig length validation failed", p)
		}
		cnt, ok := faestCountKeyScheduleSBoxes(spec)
		if !ok || cnt != p.ksSBoxes {
			t.Fatalf("%s ksSBoxes=%d ok=%v want %d", p, cnt, ok, p.ksSBoxes)
		}
	}
}

func TestFAESTKeyScheduleCounters(t *testing.T) {
	for _, p := range []Parameters{FAEST128f(), FAEST192f(), FAEST256f()} {
		spec, _ := faestParamSpecForID(p.id)
		lay, _ := faestComputeLayout(spec)
		cur := faestKSCursor{nk: lay.nk, rem: 0, rconIdx: 1}
		for i := int(lay.nk); i < int(lay.totalWords); i++ {
			nextCur, act, stepOK := faestStepKeySchedule(cur)
			if !stepOK {
				t.Fatalf("%s step failed at word %d", p, i)
			}
			checkFAESTKSStep(t, int(lay.nk), i, act)
			cur = nextCur
		}
	}
}

func checkFAESTKSStep(t *testing.T, nk, wordIdx int, act faestKSAction) {
	t.Helper()
	wantSubRot := wordIdx%nk == 0
	wantSubOnly := nk > 6 && wordIdx%nk == 4
	if act.subRot != wantSubRot || act.subOnly != wantSubOnly {
		t.Fatalf("nk=%d word %d: got (%v,%v) want (%v,%v)", nk, wordIdx, act.subRot, act.subOnly, wantSubRot, wantSubOnly)
	}
	if wantSubRot && int(act.useRconIdx) != wordIdx/nk {
		t.Fatalf("nk=%d word %d: rconIdx=%d want %d", nk, wordIdx, act.useRconIdx, wordIdx/nk)
	}
}

func TestFAESTCoreVerifiedRejectsInvalid(t *testing.T) {
	if _, ok := faestParamSpecForID(0); ok {
		t.Fatal("id=0 should fail")
	}
	if _, ok := faestParamSpecForID(5); ok {
		t.Fatal("id=5 should fail")
	}
	var st [faestBlockSize]byte
	if faestXORBlock16(&st, make([]byte, 15)) {
		t.Fatal("short rk should fail")
	}
}
