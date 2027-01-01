package pqc_test

import (
	"errors"
	"testing"

	"gosuda.org/pqc"
)

func TestDigestOwnership(t *testing.T) {
	for alg := pqc.PreHashSHA224; alg <= pqc.PreHashSHAKE256; alg++ {
		input := make([]byte, alg.DigestSize())
		input[0] = 1
		d, err := pqc.NewDigest(alg, input)
		if err != nil {
			t.Fatal(err)
		}
		clear(input)
		out := d.Bytes()
		if len(out) != len(input) || out[0] != 1 || d.Algorithm() != alg {
			t.Fatalf("invalid digest %d", alg)
		}
		clear(out)
		if d.Bytes()[0] != 1 {
			t.Fatal("export aliases digest")
		}
		for _, n := range []int{len(input) - 1, len(input) + 1} {
			if _, err := pqc.NewDigest(alg, make([]byte, n)); !errors.Is(err, pqc.ErrInvalidInput) {
				t.Fatalf("length %d: %v", n, err)
			}
		}
	}
	for _, alg := range []pqc.PreHash{0, 255} {
		if _, err := pqc.NewDigest(alg, nil); !errors.Is(err, pqc.ErrUnsupportedHash) {
			t.Fatalf("algorithm %d: %v", alg, err)
		}
	}
}
