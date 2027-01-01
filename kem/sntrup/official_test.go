package sntrup_test

import (
	"bytes"
	"compress/gzip"
	"encoding/json"
	"io"
	"os"
	"slices"
	"strconv"
	"testing"

	"gosuda.org/pqc/kem/sntrup"
)

const sntrupOfficialCount = 100

type roundThreeVector struct {
	Count              int
	PK, SKHead, SKTail []byte
	CT, SS, RejectedSS []byte
}

// KAT/kem/<name>/kat_kem.rsp in the NTRU Prime round-three submission
// (20201007). The submission uses a different RNG, so start from the
// published expanded keys rather than its DRBG seed.
func TestOfficialSNTRUPRoundThreeVectors(t *testing.T) {
	t.Parallel()
	full := os.Getenv("PQC_FULL_KAT") == "1"
	for _, p := range []sntrup.Parameters{sntrup.SNTRUP761(), sntrup.SNTRUP1013(), sntrup.SNTRUP1277()} {
		t.Run(p.Name(), func(t *testing.T) {
			t.Parallel()
			vectors := roundThreeVectors(t, p)
			if !full {
				vectors = vectors[:2]
			}
			for _, v := range vectors {
				t.Run(strconv.Itoa(v.Count), func(t *testing.T) {
					testSNTRUPOfficialVector(t, p, v)
				})
			}
		})
	}
}

func roundThreeVectors(t *testing.T, p sntrup.Parameters) []roundThreeVector {
	t.Helper()
	file, err := os.Open("testdata/" + p.Name() + ".json.gz")
	if err != nil {
		t.Fatal(err)
	}
	defer file.Close()
	z, err := gzip.NewReader(file)
	if err != nil {
		t.Fatal(err)
	}
	defer z.Close()
	raw, err := io.ReadAll(z)
	if err != nil {
		t.Fatal(err)
	}
	var vectors []roundThreeVector
	if err := json.Unmarshal(raw, &vectors); err != nil {
		t.Fatal(err)
	}
	if len(vectors) != sntrupOfficialCount {
		t.Fatalf("got %d KATs, want %d", len(vectors), sntrupOfficialCount)
	}
	for i, v := range vectors {
		if v.Count != i {
			t.Fatalf("record %d has count %d", i, v.Count)
		}
	}
	return vectors
}

func testSNTRUPOfficialVector(t *testing.T, p sntrup.Parameters, v roundThreeVector) {
	t.Helper()
	pk, err := sntrup.NewPublicKey(p, v.PK)
	if err != nil {
		t.Fatal(err)
	}
	// The published expanded key embeds the exact public key; store it once.
	sk, err := sntrup.NewPrivateKeyFromExpanded(p, slices.Concat(v.SKHead, v.PK, v.SKTail))
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	if !pk.Equal(sk.PublicKey()) {
		t.Fatal("expanded private key's public key differs from the published public key")
	}
	ss, err := sk.Decapsulate(v.CT)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(ss, v.SS) {
		t.Fatalf("decapsulated shared secret = %x, want %x", ss, v.SS)
	}

	// Flip only the confirmation byte's low bit. RejectedSS is not an RSP
	// field: it is HashSession(0, rho, mutatedCT) from the submission's
	// reference kem.c, using the fallback rho in the published private key.
	ct := slices.Clone(v.CT)
	ct[len(ct)-1] ^= 1
	checkSNTRUPImplicitRejection(t, sk, ct, v.RejectedSS)
}

func checkSNTRUPImplicitRejection(t *testing.T, sk *sntrup.PrivateKey, ct, want []byte) {
	t.Helper()
	ss, err := sk.Decapsulate(ct)
	if err != nil {
		t.Fatalf("decapsulate mutated ciphertext: %v", err)
	}
	if !bytes.Equal(ss, want) {
		t.Fatalf("implicit rejection shared secret = %x, want %x", ss, want)
	}
}
