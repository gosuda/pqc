package faest_test

import (
	"bytes"
	"os"
	"testing"

	"gosuda.org/pqc/sign/exp/faest"
)

// The round-three 128f and 128s RSP files have identical (sk, pk) pairs.
// Only the AES one-way function matches, not the signature transcript.
func TestOfficialFAEST128Keys(t *testing.T) {
	raw, err := os.ReadFile("testdata/FAEST-128.bin")
	if err != nil || len(raw) != 100*64 {
		t.Fatalf("expected 100 FAEST key pairs: %v", err)
	}
	for _, p := range []faest.Parameters{faest.FAEST128f(), faest.FAEST128s()} {
		t.Run(p.String(), func(t *testing.T) {
			for i := range 100 {
				row := raw[64*i : 64*(i+1)]
				// The submission stores x || k, the library takes k || x.
				var key [32]byte
				copy(key[:16], row[16:32])
				copy(key[16:], row[:16])
				sk, err := p.ImportSeed(key[:])
				if err != nil {
					t.Fatalf("count %d: %v", i, err)
				}
				got, err := sk.PublicKey().ExportRaw()
				sk.Destroy()
				if err != nil || !bytes.Equal(got, row[32:]) {
					t.Fatalf("count %d: AES public key mismatch: %v", i, err)
				}
			}
			t.Log("100 key cases")
		})
	}
}
