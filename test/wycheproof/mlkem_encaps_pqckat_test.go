//go:build pqckat

package wycheproof

import (
	"bytes"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/mlkem"
)

type mlkemEncapsCase struct {
	testCase
	EK hexBytes
	M  hexBytes
	C  hexBytes
	K  hexBytes
}

func TestMLKEMEncaps(t *testing.T) {
	for _, suite := range []struct {
		params mlkem.Parameters
		file   vectorFile
	}{
		{mlkem.MLKEM512(), vectorFile{"mlkem_512_encaps_test.json", 261}},
		{mlkem.MLKEM768(), vectorFile{"mlkem_768_encaps_test.json", 265}},
		{mlkem.MLKEM1024(), vectorFile{"mlkem_1024_encaps_test.json", 269}},
	} {
		runVectors(t, suite.file, mlkemCases[mlkemEncapsCase], func(t *testing.T, _ *mlkemGroup[mlkemEncapsCase], tc *mlkemEncapsCase) {
			pk, err := mlkem.NewPublicKey(suite.params, tc.EK)
			if tc.Result == "invalid" {
				if !errors.Is(err, pqc.ErrInvalidKey) {
					t.Fatalf("NewPublicKey: got %v, want %v", err, pqc.ErrInvalidKey)
				}
				return
			}
			if err != nil {
				t.Fatalf("NewPublicKey: %v", err)
			}
			k, c, err := pk.EncapsulateWithSeedForKAT(tc.M)
			if err != nil {
				t.Fatalf("EncapsulateWithSeedForKAT: %v", err)
			}
			if !bytes.Equal(c, tc.C) {
				t.Fatal("encapsulated ciphertext differs from vector")
			}
			if !bytes.Equal(k, tc.K) {
				t.Fatal("encapsulated shared key differs from vector")
			}
		})
	}
}
