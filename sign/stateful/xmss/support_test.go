package xmss

import (
	"crypto/fips140"
	"errors"
	"os"
	"testing"
	"time"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/stateful/statefultest"
)

func TestFIPS140OnlyRejectsLiveXMSSSigning(t *testing.T) {
	if !fips140.Enforced() {
		t.Skip("requires GODEBUG=fips140=only")
	}
	ctx := t.Context()
	store := statefultest.NewMemStateStore()
	keyID := [32]byte{1}
	params := XMSSSHA2_10_256()
	if err := store.Init(ctx, keyID, 0, params.MaxSignatures()); err != nil {
		t.Fatal(err)
	}
	lease, _, err := store.AcquireLease(ctx, keyID, time.Hour)
	if err != nil {
		t.Fatal(err)
	}
	key := &PrivateKey{
		params: params, pub: &PublicKey{params: params, ok: true},
		store: store, keyID: keyID, leaseID: lease, createdPID: int64(os.Getpid()),
	}
	checkStrictXMSSPolicy(t, key)
	if next, _, err := store.Current(ctx, keyID); err != nil || next != 0 {
		t.Errorf("strict signing changed the index: next = %d, err = %v", next, err)
	}
}

func checkStrictXMSSPolicy(t *testing.T, key *PrivateKey) {
	t.Helper()
	for _, op := range []pqc.Operation{pqc.OpGenerateKey, pqc.OpParseKey} {
		if support := key.Parameters().Support(op); support.Allowed || !errors.Is(support.Reason, pqc.ErrPolicyViolation) {
			t.Errorf("strict parameters support for %v = %+v", op, support)
		}
	}
	if support := key.Support(pqc.OpSign); support.Allowed || !errors.Is(support.Reason, pqc.ErrPolicyViolation) {
		t.Errorf("strict signing support = %+v", support)
	}
	if sig, err := key.AsSigner().SignMessage(nil, nil, nil); sig != nil || !errors.Is(err, pqc.ErrPolicyViolation) {
		t.Errorf("strict signing = %v, want ErrPolicyViolation", err)
	}
}
