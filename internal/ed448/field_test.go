package ed448

import "testing"

func assertLimbsBelow256(t *testing.T, label string, fe *fieldElem) {
	t.Helper()
	for i, limb := range fe {
		if limb >= uint64(1)<<56 {
			t.Fatalf("%s: limb[%d] = 0x%x violates < 2^56 invariant", label, i, limb)
		}
	}
}

func TestFeCarryWeakStrictLimbBound(t *testing.T) {
	var dst, zero fieldElem
	// Counterexample 1: feSub(2 * 2^224, 0)
	a1 := fieldElem{0, 0, 0, 0, 2, 0, 0, 0}
	feSub(&dst, &a1, &zero)
	assertLimbsBelow256(t, "feSub(2*2^224, 0)", &dst)

	// Counterexample 2: feSub(2^224 + 2^112, 0)
	a2 := fieldElem{0, 0, 1, 0, 1, 0, 0, 0}
	feSub(&dst, &a2, &zero)
	assertLimbsBelow256(t, "feSub(2^224+2^112, 0)", &dst)

	// Counterexample 3: feAdd(2^448 - 1, 2^448 - 1) (raw wire input 0xff..ff)
	allOnes := fieldElem{mask56, mask56, mask56, mask56, mask56, mask56, mask56, mask56}
	feAdd(&dst, &allOnes, &allOnes)
	assertLimbsBelow256(t, "feAdd(2^448-1, 2^448-1)", &dst)
}
