//go:build pqckat

package xwing_test

import (
	"bytes"
	"fmt"
	"testing"

	"gosuda.org/pqc/kem/hybrid/xwing"
)

func TestOfficialXWingDraft11Encapsulation(t *testing.T) {
	for i, v := range officialXWingVectors(t) {
		t.Run(fmt.Sprint(i+1), func(t *testing.T) {
			wantPK := xwingVectorBytes(t, v.PK)
			pk, err := xwing.ImportPublicKey(wantPK)
			if err != nil {
				t.Fatal(err)
			}
			if raw, err := pk.ExportRaw(); err != nil || !bytes.Equal(raw, wantPK) {
				t.Fatal("parsed public key differs from Appendix C")
			}
			ss, ct, err := pk.EncapsulateWithSeedForKAT(xwingVectorBytes(t, v.EncSeed))
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(ct, xwingVectorBytes(t, v.CT)) || !bytes.Equal(ss, xwingVectorBytes(t, v.SS)) {
				t.Fatal("encapsulation differs from Appendix C")
			}
		})
	}
}
