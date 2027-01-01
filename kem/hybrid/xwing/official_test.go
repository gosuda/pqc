package xwing_test

import (
	"bytes"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"testing"

	"gosuda.org/pqc/kem/hybrid/xwing"
)

type officialXWingVector struct {
	Seed    string `json:"seed"`
	SK      string `json:"sk"`
	PK      string `json:"pk"`
	EncSeed string `json:"eseed"`
	CT      string `json:"ct"`
	SS      string `json:"ss"`
}

func officialXWingVectors(t *testing.T) []officialXWingVector {
	t.Helper()
	data, err := os.ReadFile("testdata/xwing-11-appendix-c.json")
	if err != nil {
		t.Fatal(err)
	}
	var vectors []officialXWingVector
	if err := json.Unmarshal(data, &vectors); err != nil {
		t.Fatal(err)
	}
	if len(vectors) != 3 {
		t.Fatalf("got %d vectors, want all three Appendix C vectors", len(vectors))
	}
	return vectors
}

func xwingVectorBytes(t *testing.T, hexValue string) []byte {
	t.Helper()
	b, err := hex.DecodeString(hexValue)
	if err != nil {
		t.Fatal(err)
	}
	return b
}

// draft-connolly-cfrg-xwing-kem-11, Appendix C, all three vectors.
func TestOfficialXWingDraft11(t *testing.T) {
	for i, v := range officialXWingVectors(t) {
		t.Run(fmt.Sprint(i+1), func(t *testing.T) {
			sk, err := xwing.ImportSeed(xwingVectorBytes(t, v.Seed))
			if err != nil {
				t.Fatal(err)
			}
			defer sk.Destroy()
			if got, err := sk.ExportSeed(); err != nil || !bytes.Equal(got, xwingVectorBytes(t, v.SK)) {
				t.Fatalf("private key = %x, %v; want %s", got, err, v.SK)
			}
			if raw, err := sk.PublicKey().ExportRaw(); err != nil || !bytes.Equal(raw, xwingVectorBytes(t, v.PK)) {
				t.Fatal("derived public key differs from Appendix C")
			}
			got, err := sk.Decapsulate(xwingVectorBytes(t, v.CT))
			if err != nil || !bytes.Equal(got, xwingVectorBytes(t, v.SS)) {
				t.Fatalf("Decapsulate = %x, %v; want %s", got, err, v.SS)
			}
		})
	}
}
