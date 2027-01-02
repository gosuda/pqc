package x448

import (
	"encoding/hex"
	"os"
	"testing"
)

type x448Checkpoint struct {
	steps int
	want  string
}

// RFC 7748 Section 5.2 specifies X448(k, u) directly. Exercise the full
// ECDH API for the first 1,000 iterations, then use its ladder for the
// longer checkpoint without also deriving unused public keys.
func TestOfficialRFC7748X448Iterations(t *testing.T) {
	t.Parallel()
	checkpoints := []x448Checkpoint{
		{1, "3f482c8a9f19b01e6c46ee9711d9dc14fd4bf67af30765c2ae2b846a4d23a8cd0db897086239492caf350b51f833868b9bc2b3bca9cf4113"},
		{1_000, "aa3b4749d55b9daf1e5b00288826c467274ce3ebbdd5c17b975e09d4af6c67cf10d087202db88286e2b79fceea3ec353ef54faa26e219f38"},
	}
	if os.Getenv("PQC_FULL_KAT") == "1" {
		checkpoints = append(checkpoints, x448Checkpoint{1_000_000, "077f453681caca3693198420bbe515cae0002472519b3e67661a7e89cab94695c8f4bcd66e61b9b9c946da8d524de3d69bd9d9d66b997e37"})
	}
	k, u := [PublicKeySize]byte{5}, [PublicKeySize]byte{5}
	var next [PublicKeySize]byte
	done := 0
	for _, cp := range checkpoints {
		for ; done < cp.steps; done++ {
			if done < 1_000 {
				next = iterateECDH(t, k, u)
			} else {
				scalarMult(&next, &k, &u)
			}
			u, k = k, next
		}
		if got := hex.EncodeToString(k[:]); got != cp.want {
			t.Fatalf("iteration %d: got %s, want %s", done, got, cp.want)
		}
	}
	t.Logf("RFC 7748: %d iterated X448 cases (%d iterations)", len(checkpoints), done)
}

func iterateECDH(t *testing.T, k, u [PublicKeySize]byte) [PublicKeySize]byte {
	t.Helper()
	sk, err := ImportSeed(k[:])
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk, err := ImportPublicKey(u[:])
	if err != nil {
		t.Fatal(err)
	}
	out, err := sk.ECDH(pk)
	if err != nil {
		t.Fatal(err)
	}
	var next [PublicKeySize]byte
	copy(next[:], out)
	clear(out)
	return next
}
