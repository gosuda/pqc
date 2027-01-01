package mlkem_test

import (
	"bytes"
	"crypto"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/mlkem"
)

func TestMLKEMStdlibKeyConversions(t *testing.T) {
	t.Run("ML-KEM-768", func(t *testing.T) {
		checkStdlibConversions(t, mlkem.MLKEM768(), (*mlkem.PrivateKey).ToStdlib768, mlkem.FromStdlibPrivate768)
	})
	t.Run("ML-KEM-1024", func(t *testing.T) {
		checkStdlibConversions(t, mlkem.MLKEM1024(), (*mlkem.PrivateKey).ToStdlib1024, mlkem.FromStdlibPrivate1024)
	})
}

func checkStdlibConversions[D crypto.Decapsulator](t *testing.T, p mlkem.Parameters, export func(*mlkem.PrivateKey) (D, error), load func(D) (*mlkem.PrivateKey, error)) {
	t.Helper()
	sk, err := mlkem.GenerateKey(p)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	standard, err := export(sk)
	if err != nil {
		t.Fatal(err)
	}
	imported, err := load(standard)
	if err != nil {
		t.Fatal(err)
	}
	defer imported.Destroy()
	checkStdlibNoSeed(t, sk, export)
	ss, ct := encapsulateMLKEM(t, sk.PublicKey())
	sk.Destroy()
	if got, err := standard.Decapsulate(ct); err != nil || !bytes.Equal(got, ss) {
		t.Fatalf("Go standard object no longer works after original key destruction: %v", err)
	}
	stdSS, stdCT := standard.Encapsulator().Encapsulate()
	if got, err := imported.Decapsulate(stdCT); err != nil || !bytes.Equal(got, stdSS) {
		t.Fatalf("imported key does not interoperate with Go standard: %v", err)
	}
}

func checkStdlibNoSeed[D crypto.Decapsulator](t *testing.T, sk *mlkem.PrivateKey, export func(*mlkem.PrivateKey) (D, error)) {
	t.Helper()
	expanded, err := sk.ExportExpanded()
	if errors.Is(err, pqc.ErrKeyNotExportable) {
		return
	}
	if err != nil {
		t.Fatal(err)
	}
	defer clear(expanded)
	expandedKey, err := sk.Parameters().ImportExpandedKey(expanded)
	if err != nil {
		t.Fatal(err)
	}
	defer expandedKey.Destroy()
	if _, err := export(expandedKey); !errors.Is(err, pqc.ErrNoSeed) {
		t.Fatalf("expanded key passed to seed-only standard backend: %v", err)
	}
}
