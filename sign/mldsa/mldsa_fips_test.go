package mldsa

import (
	"crypto/fips140"
	"testing"
)

func skUsesStdlib(sk *PrivateKey) bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return sk.std.usesStdlib()
}

func verifyDefaultVerifiedCore(t *testing.T, params Parameters) {
	t.Helper()
	sk, err := GenerateKey(params)
	if err != nil {
		t.Fatalf("%s GenerateKey: %v", params, err)
	}
	defer sk.Destroy()
	if skUsesStdlib(sk) || sk.PublicKey().std.usesStdlib() {
		t.Fatalf("%s default key unexpectedly delegated to stdlib", params)
	}
	pkParsed, err := NewPublicKey(params, sk.PublicKey().Bytes())
	if err != nil {
		t.Fatalf("%s NewPublicKey: %v", params, err)
	}
	if pkParsed.std.usesStdlib() {
		t.Fatalf("%s parsed default public key unexpectedly delegated to stdlib", params)
	}
	sig, err := sk.SignDeterministic([]byte("verified-core-check"), nil)
	if err != nil {
		t.Fatalf("%s SignDeterministic: %v", params, err)
	}
	if err := Verify(pkParsed, []byte("verified-core-check"), sig, nil); err != nil {
		t.Fatalf("%s Verify: %v", params, err)
	}
}

func TestDefaultUsesVerifiedCore(t *testing.T) {
	if fips140.Enabled() {
		t.Skip("fips140 enabled in this run; verified by TestFIPS140UsesStdlib")
	}
	for _, params := range []Parameters{MLDSA44(), MLDSA65(), MLDSA87()} {
		verifyDefaultVerifiedCore(t, params)
	}
}

func TestFIPS140UsesStdlib(t *testing.T) {
	if !stdMLDSAAvailable {
		t.Skip("stdlib crypto/mldsa requires Go 1.27+")
	}
	if !fips140.Enabled() {
		t.Skip("run with GODEBUG=fips140=on to verify stdlib FIPS 140 delegation")
	}
	for _, params := range []Parameters{MLDSA44(), MLDSA65(), MLDSA87()} {
		sk, err := GenerateKey(params)
		if err != nil {
			t.Fatalf("%s GenerateKey: %v", params, err)
		}
		if !skUsesStdlib(sk) {
			t.Fatalf("%s FIPS 140 private key did not delegate to stdlib", params)
		}
		if !sk.PublicKey().std.usesStdlib() {
			t.Fatalf("%s FIPS 140 public key did not delegate to stdlib", params)
		}
		sig, err := sk.SignDeterministic([]byte("fips140-check"), nil)
		if err != nil {
			t.Fatalf("%s SignDeterministic: %v", params, err)
		}
		if err := Verify(sk.PublicKey(), []byte("fips140-check"), sig, nil); err != nil {
			t.Fatalf("%s Verify: %v", params, err)
		}
		sk.Destroy()
	}
}
