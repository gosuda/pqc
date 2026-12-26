package sntrup

import "testing"

func TestSNTRUPJumpDivStepsZeroPivotParity(t *testing.T) {
	for _, p := range []Parameters{SNTRUP761(), SNTRUP1013(), SNTRUP1277()} {
		// Construct a small polynomial with trailing zero coefficients (zero-pivot g[0] == 0 in reversed poly).
		var f [maxP]int8
		f[0] = 1
		f[1] = -1
		f[3] = 1
		f[p.p-1] = 0 // forces g_0[0] == 0!
		f[p.p-2] = 0 // forces g_0[1] == 0!
		f[p.p-3] = 1

		var outJump, outScalar [maxP]int16
		okJ := rqRecip3Jump(p, &outJump, &f)
		okS := rqRecip3Scalar(p, &outScalar, &f)
		if okJ != okS || !okJ {
			t.Fatalf("%s zero-pivot invertibility mismatch: jump=%v scalar=%v", p.name, okJ, okS)
		}
		for i := range p.p {
			if outJump[i] != outScalar[i] {
				t.Fatalf("%s coeff[%d]: jump=%d scalar=%d", p.name, i, outJump[i], outScalar[i])
			}
		}
	}
}
