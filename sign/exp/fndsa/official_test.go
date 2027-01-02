package fndsa

import (
	"bytes"
	"os"
	"testing"
)

// Only the public polynomial encoding is common to Falcon round three
// and this experimental track. Repack the decoded coefficients, not raw.
func TestOfficialFalconPublicKeys(t *testing.T) {
	for _, p := range []Parameters{FNDSA512(), FNDSA1024()} {
		t.Run(p.String(), func(t *testing.T) {
			raw, err := os.ReadFile("testdata/" + p.String() + ".bin")
			size := p.PublicKeySize()
			if err != nil || len(raw) != 100*size {
				t.Fatalf("expected 100 Falcon public keys: %v", err)
			}
			for i := range 100 {
				row := raw[i*size : (i+1)*size]
				pk, err := p.ImportPublicKey(row)
				if err != nil {
					t.Fatalf("count %d: %v", i, err)
				}
				if !bytes.Equal(packPublicKey(pk.h, p.logn), row) {
					t.Fatalf("count %d: public polynomial mismatch", i)
				}
			}
			t.Log("100 public key cases")
		})
	}
}
