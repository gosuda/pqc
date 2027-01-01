//go:build !pqckat

package frodo_test

import (
	"testing"

	"gosuda.org/pqc/kem/frodo"
)

const frodoExpandedKAT = false

// The quick fixture carries the published count-0 ciphertext, so decapsulation
// can be checked without the build-tagged deterministic encapsulation API.
func frodoOfficialCiphertext(_ *testing.T, _ *frodo.PublicKey, _ *nistKATDRBG, v frodoOfficialVector) []byte {
	return v.CT
}
