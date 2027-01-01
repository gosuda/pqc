package pqc_test

import (
	"crypto/fips140"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/aead/aegis256"
	"gosuda.org/pqc/aead/aesgcmsiv"
	"gosuda.org/pqc/aead/xaes256gcm"
)

func TestCipherSupport(t *testing.T) {
	for _, tc := range []struct {
		newCipher  func([]byte) (pqc.AEAD, error)
		backend    pqc.Backend
		restricted bool
	}{
		{aegis256.New, pqc.BackendLocal, false},
		{aegis256.NewCMT, pqc.BackendLocal, false},
		{aesgcmsiv.New, pqc.BackendMixed, false},
		{aesgcmsiv.NewCTX, pqc.BackendMixed, false},
		{xaes256gcm.New, pqc.BackendMixed, true},
		{xaes256gcm.NewCTX, pqc.BackendMixed, true},
	} {
		a, err := tc.newCipher(make([]byte, 32))
		if tc.restricted && fips140.Enforced() {
			if !errors.Is(err, pqc.ErrUnsupportedSuite) {
				t.Fatalf("strict: %v", err)
			}
			continue
		}
		if err != nil {
			t.Fatal(err)
		}
		checkLiveOperations(t, a, tc.backend)
		checkCipherLifetime(t, a)
	}
}

func checkLiveOperations(t *testing.T, a pqc.AEAD, backend pqc.Backend) {
	t.Helper()
	for _, op := range []pqc.Operation{pqc.OpSeal, pqc.OpOpen} {
		if got := a.Support(op); !got.Allowed || got.Backend != backend || got.Reason != nil {
			t.Fatalf("%T: %+v", a, got)
		}
	}
	if a.Support(pqc.OpUnknown).Allowed || a.Support(pqc.OpSign).Allowed {
		t.Fatal("unsupported operation allowed")
	}
}

func checkCipherLifetime(t *testing.T, a pqc.AEAD) {
	t.Helper()
	nonce := make([]byte, a.NonceSize())
	ct := a.Seal(nil, nonce, []byte("msg"), nil)
	if got, err := a.Open(nil, nonce, ct, nil); err != nil || string(got) != "msg" {
		t.Fatal("operation failed after support check")
	}
	a.Destroy()
	if got := a.Support(pqc.OpOpen); got.Allowed || !errors.Is(got.Reason, pqc.ErrKeyDestroyed) {
		t.Fatal("destroyed key available")
	}
	if _, err := a.Open(nil, nonce, ct, nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatal(err)
	}
}
