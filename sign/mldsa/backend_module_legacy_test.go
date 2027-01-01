//go:build go1.27 && fips140v1.0

package mldsa

import (
	"crypto/fips140"
	"errors"
	"testing"

	"gosuda.org/pqc"
)

func TestFrozenModuleSupport(t *testing.T) {
	if !fips140.Enabled() {
		t.Skip("requires the frozen standard module to be enabled")
	}
	p := MLDSA65()
	for _, op := range []pqc.Operation{
		pqc.OpGenerateKey, pqc.OpImportSeed, pqc.OpImportPublicKey, pqc.OpImportExpandedKey,
	} {
		support := p.Support(op)
		if support.Allowed || !errors.Is(support.Reason, pqc.ErrUnsupportedSuite) {
			t.Fatalf("operation %d: %+v", op, support)
		}
	}
	if sk, err := GenerateKey(p); sk != nil || !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("GenerateKey using unavailable standard backend: %v", err)
	}
}
