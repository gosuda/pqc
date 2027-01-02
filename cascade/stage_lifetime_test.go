package cascade

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/mlkem"
)

type callbackStage struct {
	mlkem.Parameters
	onExpand func()
	queries  int
}

func (s *callbackStage) ExpandPrivateKey(seed []byte) (pqc.KEMDecapsulator, error) {
	if s.onExpand != nil {
		s.onExpand()
	}
	return s.Parameters.ExpandPrivateKey(seed)
}

func (s *callbackStage) Support(op pqc.Operation) pqc.OperationSupport {
	s.queries++
	return s.Parameters.Support(op)
}

func TestInjectedStageNeverBorrowsIdentityLock(t *testing.T) {
	var missing *callbackStage
	if _, err := NewSuite(Default().ID(), missing); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("typed nil: %v", err)
	}
	stage := &callbackStage{Parameters: mlkem.MLKEM1024()}
	s, err := NewSuite(Default().ID(), stage)
	if err != nil {
		t.Fatal(err)
	}
	decision := s.Support(pqc.OpGenerateKey)
	if stage.queries != 0 {
		t.Fatal("preflight invoked a caller-controlled method")
	}
	if fips140.Enforced() {
		if decision.Allowed || !errors.Is(decision.Reason, pqc.ErrPolicyViolation) {
			t.Fatal("strict external stage allowed")
		}
		return
	}
	id, err := s.GenerateIdentity()
	if err != nil {
		t.Fatal(err)
	}
	defer id.Destroy()
	checkExternalReentry(t, id, stage)
}

func checkExternalReentry(t *testing.T, id *Identity, stage *callbackStage) {
	t.Helper()
	ss, ct, err := stage.Encapsulate(id.PublicKey().stagePKs[0])
	if err != nil {
		t.Fatal(err)
	}
	stage.onExpand = id.Destroy
	got, err := id.decapsStaticStage(0, ct)
	if err != nil || !bytes.Equal(got, ss) {
		t.Fatalf("operation failed with independent snapshot: %v", err)
	}
	if _, err := id.ExportSeed(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("provider callback didn't destroy identity: %v", err)
	}
}
