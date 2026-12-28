package decaf448

import (
	"testing"

	internaled448 "gosuda.org/pqc/internal/ed448"
)

// binsecDecafInvSqrtSelect exposes FeInvSqrtSelect to Binsec/Rel with layout P:1,P:64,S:64,S:64,S:64.
//
//nolint:complexity // Binsec/Rel ABIInternal pointer harness layout requires 5 parameters
//go:noinline
func binsecDecafInvSqrtSelect(wasSqOut *uint8, out, r, check, u *internaled448.FieldElem) {
	*wasSqOut = internaled448.FeInvSqrtSelect(out, r, check, u)
}

// binsecDecafEncodeFixup exposes decafEncodeFixup to Binsec/Rel with layout P:56,S:64.
//
//go:noinline
func binsecDecafEncodeFixup(out *[ElementSize]byte, rawS *internaled448.FieldElem) {
	decafEncodeFixup(out, rawS)
}

// binsecDecafDecodeCheck exposes decafDecodeCheck to Binsec/Rel with layout P:1,S:192,S:64,S:1,S:1,P:1.
//
//nolint:complexity // Binsec/Rel ABIInternal pointer harness layout requires 6 parameters
//go:noinline
func binsecDecafDecodeCheck(okOut *uint8, dst *internaled448.ProjPoint, s *internaled448.FieldElem, canonPtr, wasSqPtr, rejectIDPtr *uint8) {
	flags := (*canonPtr & 1) | ((*wasSqPtr & 1) << 1) | ((*rejectIDPtr & 1) << 2)
	*okOut = decafDecodeCheck(dst, s, flags)
}

// binsecDecafElligatorSelect exposes decafElligatorSelect to Binsec/Rel with layout P:64,P:64,S:64,S:64,S:1.
//
//nolint:complexity // Binsec/Rel ABIInternal pointer harness layout requires 5 parameters
//go:noinline
func binsecDecafElligatorSelect(vPrime, sgn, v, tv *internaled448.FieldElem, wasSqPtr *uint8) {
	var pair [2]internaled448.FieldElem
	decafElligatorSelect(&pair, v, tv, *wasSqPtr&1)
	*vPrime = pair[0]
	*sgn = pair[1]
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var a, b, c, d internaled448.FieldElem
	var pt internaled448.ProjPoint
	var out [ElementSize]byte
	var f1, f2, f3, f4 uint8
	binsecDecafInvSqrtSelect(&f1, &a, &b, &c, &d)
	binsecDecafEncodeFixup(&out, &a)
	binsecDecafDecodeCheck(&f1, &pt, &a, &f2, &f3, &f4)
	binsecDecafElligatorSelect(&a, &b, &c, &d, &f1)
}
