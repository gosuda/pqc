//go:build pqckat

// Package acvptest reads the pinned NIST ACVP internal projections used by
// the extended vector tests. Production packages must not depend on it.
package acvptest

import (
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"

	"gosuda.org/pqc"
)

// Reporter keeps the test runner out of the package dependency graph.
type Reporter interface {
	Helper()
	Fatalf(string, ...any)
	Skip(...any)
}

// Hex decodes a required JSON hex string, including the empty message.
type Hex []byte

func (h *Hex) UnmarshalJSON(raw []byte) error {
	if len(raw) < 2 || raw[0] != '"' || raw[len(raw)-1] != '"' {
		return fmt.Errorf("ACVP: expected a hex string")
	}
	var err error
	*h, err = hex.AppendDecode((*h)[:0], raw[1:len(raw)-1])
	return err
}

func readProjection(t Reporter, name string) []byte {
	t.Helper()
	dir := os.Getenv("PQC_ACVP_DIR")
	if dir == "" && os.Getenv("PQC_FULL_KAT") != "1" {
		t.Skip("run scripts/test_official_vectors.sh for the full NIST corpus")
	}
	if dir == "" || filepath.Base(name) != name {
		t.Fatalf("ACVP: missing PQC_ACVP_DIR or invalid name %q", name)
	}
	raw, err := os.ReadFile(filepath.Join(dir, name)) //nolint:gosec // fixed test vector filename
	if err != nil {
		t.Fatalf("read %s: %v", name, err)
	}
	return raw
}

// Load reads a corpus from the directory verified by test_official_vectors.sh.
func Load[G any](t Reporter, name string) []G {
	t.Helper()
	raw := readProjection(t, name)
	var suite struct {
		Algorithm  string `json:"algorithm"`
		Mode       string `json:"mode"`
		Revision   string `json:"revision"`
		TestGroups []G    `json:"testGroups"`
	}
	if err := json.Unmarshal(raw, &suite); err != nil {
		t.Fatalf("decode %s: %v", name, err)
	}
	id := suite.Algorithm
	if suite.Mode != "" {
		id += "-" + suite.Mode
	}
	if id+"-"+suite.Revision+".json" != name || len(suite.TestGroups) == 0 {
		t.Fatalf("ACVP: wrong or empty corpus for %s", name)
	}
	return suite.TestGroups
}

// PreHash maps an ACVP hashAlg name to the FIPS 204/205 pre-hash identifier.
func PreHash(t Reporter, name string) pqc.PreHash {
	t.Helper()
	for i, label := range [...]string{
		"none", "SHA2-224", "SHA2-256", "SHA2-384", "SHA2-512", "SHA2-512/224", "SHA2-512/256",
		"SHA3-224", "SHA3-256", "SHA3-384", "SHA3-512", "SHAKE-128", "SHAKE-256",
	} {
		if label == name {
			return pqc.PreHash(i)
		}
	}
	t.Fatalf("ACVP: unsupported pre-hash %q", name)
	return pqc.PreHashNone
}
