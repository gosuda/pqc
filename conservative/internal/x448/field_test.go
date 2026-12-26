package x448

import "testing"

func assertX448LimbsBelow256(t *testing.T, label string, fe *fieldElem) {
	t.Helper()
	for i, limb := range fe {
		if limb >= uint64(1)<<56 {
			t.Fatalf("%s: limb[%d] = 0x%x violates < 2^56 invariant", label, i, limb)
		}
	}
}

func TestX448CarryWeakStrictLimbBound(t *testing.T) {
	var dst, zero fieldElem
	a1 := fieldElem{0, 0, 0, 0, 2, 0, 0, 0}
	feSub(&dst, &a1, &zero)
	assertX448LimbsBelow256(t, "feSub(2*2^224, 0)", &dst)

	a2 := fieldElem{0, 0, 1, 0, 1, 0, 0, 0}
	feSub(&dst, &a2, &zero)
	assertX448LimbsBelow256(t, "feSub(2^224+2^112, 0)", &dst)

	allOnes := fieldElem{mask56, mask56, mask56, mask56, mask56, mask56, mask56, mask56}
	feAdd(&dst, &allOnes, &allOnes)
	assertX448LimbsBelow256(t, "feAdd(2^448-1, 2^448-1)", &dst)
}
