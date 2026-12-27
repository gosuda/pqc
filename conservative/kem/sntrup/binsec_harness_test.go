package sntrup

import (
	"testing"

	"gosuda.org/pqc/conservative/internal/kernels"
)

// binsecSNTRUPRecipCheck is a flat-argument ABIInternal entry point for Binsec/Rel
// verifying relational declassification of sntrup_recip_check.
//
//go:noinline
func binsecSNTRUPRecipCheck(deltaPtr *int32) uint8 {
	if sntrupRecipCheck(*deltaPtr) {
		return 1
	}
	return 0
}

// binsecSNTRUPJumpDivStep is a flat-argument ABIInternal entry point for Binsec/Rel
// verifying constant-time execution of production rqBaseStep over secret polynomial
// state (1928 bytes) and secret delta (4 bytes).
//
//go:noinline
func binsecSNTRUPJumpDivStep(st *rqBaseState, deltaPtr *int32) int32 {
	next := rqBaseStep(fqCfg{q: 4591, m: 239492840, q12: 2295, q12i16: 2295}, st, *deltaPtr)
	*deltaPtr = next
	return next
}

// binsecSNTRUPNTTButterfly is a flat-argument ABIInternal entry point for Binsec/Rel
// verifying constant-time execution of nttButterflyFwd, nttButterflyInv, nttR4BlockFwd,
// and nttR4BlockInv over secret lane values and a public twiddle factor.
//
//go:noinline
func binsecSNTRUPNTTButterfly(uPtr, vPtr, twPtr *uint64) uint64 {
	loF, hiF := nttButterflyFwd(*uPtr, *vPtr, *twPtr)
	loI, hiI := nttButterflyInv(loF, hiF, *twPtr)
	blk := [4]uint64{loF, hiF, loI, hiI}
	nttR4BlockFwd(&blk)
	nttR4BlockInv(&blk)
	*uPtr = blk[0] ^ blk[2]
	*vPtr = blk[1] ^ blk[3]
	return *uPtr ^ *vPtr
}

// binsecSNTRUPR3DivStepBit is a flat-argument ABIInternal entry point for Binsec/Rel
// verifying constant-time execution of production r3DivStepBit over the full 20-lane
// bitsliced GF(3) state (1280 bytes) and secret delta (4 bytes).
//
//go:noinline
func binsecSNTRUPR3DivStepBit(st *[r3Words]r3Lane, deltaPtr *int32) int32 {
	next := r3DivStepBit(st, *deltaPtr)
	*deltaPtr = next
	return next
}

func TestBinsecSNTRUPHarnessAnchor(t *testing.T) {
	z := int32(0)
	nz := int32(5)
	if binsecSNTRUPRecipCheck(&z) != 1 || binsecSNTRUPRecipCheck(&nz) != 0 {
		t.Fatal("binsecSNTRUPRecipCheck mismatch")
	}
	var st rqBaseState
	st.f[0] = 1
	st.g[0] = 3
	st.u[0] = 1
	st.r[0] = 1
	delta := int32(1)
	if got := binsecSNTRUPJumpDivStep(&st, &delta); got != delta {
		t.Fatalf("binsecSNTRUPJumpDivStep returned %d, want delta %d", got, delta)
	}
	u, v, tw := uint64(12345), uint64(67890), sntrupNTTFwdTw[4]
	if got := binsecSNTRUPNTTButterfly(&u, &v, &tw); got != (u ^ v) {
		t.Fatalf("binsecSNTRUPNTTButterfly returned %#x, want %#x", got, u^v)
	}
	var r3St [r3Words]r3Lane
	r3St[0].fp = 1
	r3St[0].gp = 1
	r3St[0].rp = 1
	r3Delta := int32(1)
	if got := binsecSNTRUPR3DivStepBit(&r3St, &r3Delta); got != r3Delta {
		t.Fatalf("binsecSNTRUPR3DivStepBit returned %d, want delta %d", got, r3Delta)
	}
}

func checkTwiddlePowers(t *testing.T, tbl [nttMaxN]uint64, m int, root uint64) {
	t.Helper()
	const nttR = uint64(0x00000047FFFFFFFC)
	w := nttR
	for j := range m {
		if want := kernels.SNTRUPNTTCanon(w); tbl[m+j] != want {
			t.Fatalf("twiddle[%d] = %#x, want %#x", m+j, tbl[m+j], want)
		}
		w = kernels.SNTRUPNTTMontMul(w, root)
	}
}

func checkTwiddleDecimation(t *testing.T, tbl [nttMaxN]uint64) {
	t.Helper()
	for i := range 4 {
		if tbl[i] != 0 {
			t.Fatalf("twiddle[%d] = %#x, want 0", i, tbl[i])
		}
	}
	for m := nttMaxN >> 2; m >= 4; m >>= 1 {
		for j := range m {
			if tbl[m+j] != tbl[2*m+2*j] {
				t.Fatalf("twiddle[%d] = %#x, want %#x", m+j, tbl[m+j], tbl[2*m+2*j])
			}
		}
	}
}

func checkStaticTwiddleTable(t *testing.T, tbl [nttMaxN]uint64, roots [2]uint64) {
	t.Helper()
	if got := kernels.SNTRUPNTTCanon(kernels.SNTRUPNTTMontMul(roots[0], roots[0])); got != roots[1] {
		t.Fatalf("root square mismatch: got %#x, want %#x", got, roots[1])
	}
	checkTwiddlePowers(t, tbl, nttMaxN/2, roots[0])
	checkTwiddlePowers(t, tbl, nttN2048/2, roots[1])
	checkTwiddleDecimation(t, tbl)
}

func TestSNTRUPStaticTwiddles(t *testing.T) {
	const (
		nttW4096M  = uint64(0x30C6396DC05CBB19)
		nttWI4096M = uint64(0x24F7405DE7C874F0)
		nttW2048M  = uint64(0x2FBA1D1D1AD808AF)
		nttWI2048M = uint64(0x26B1AEC649D2FA8D)
	)
	checkStaticTwiddleTable(t, sntrupNTTFwdTw, [2]uint64{nttW4096M, nttW2048M})
	checkStaticTwiddleTable(t, sntrupNTTInvTw, [2]uint64{nttWI4096M, nttWI2048M})
	if sntrupNTTFwdTw[6] != nttW4M {
		t.Fatalf("sntrupNTTFwdTw[6] = %#x, want nttW4M %#x", sntrupNTTFwdTw[6], nttW4M)
	}
	if sntrupNTTInvTw[6] != nttWI4M {
		t.Fatalf("sntrupNTTInvTw[6] = %#x, want nttWI4M %#x", sntrupNTTInvTw[6], nttWI4M)
	}
}
