package mlkem

import (
	"bytes"
	"crypto/fips140"
	"testing"
)

func verifyDefaultVerifiedCore(t *testing.T, params Parameters) {
	t.Helper()
	sk, err := GenerateKey(params)
	if err != nil {
		t.Fatalf("%s GenerateKey: %v", params, err)
	}
	defer sk.Destroy()
	if sk.usesStdlib() || sk.PublicKey().usesStdlib() {
		t.Fatalf("%s default key unexpectedly delegated to stdlib", params)
	}
	pkParsed, err := NewPublicKey(params, sk.PublicKey().Bytes())
	if err != nil {
		t.Fatalf("%s NewPublicKey: %v", params, err)
	}
	if pkParsed.usesStdlib() {
		t.Fatalf("%s parsed default public key unexpectedly delegated to stdlib", params)
	}
	ss1, ct := pkParsed.Encapsulate()
	ss2, err := sk.Decapsulate(ct)
	if err != nil {
		t.Fatalf("%s Decapsulate: %v", params, err)
	}
	if !bytes.Equal(ss1, ss2) {
		t.Fatalf("%s shared secret mismatch", params)
	}
}

func TestDefaultUsesVerifiedCore(t *testing.T) {
	if fips140.Enabled() {
		t.Skip("fips140 enabled in this run; verified by TestFIPS140UsesStdlib")
	}
	for _, params := range []Parameters{MLKEM512(), MLKEM768(), MLKEM1024()} {
		verifyDefaultVerifiedCore(t, params)
	}
}

func TestFIPS140UsesStdlib(t *testing.T) {
	if !fips140.Enabled() {
		t.Skip("run with GODEBUG=fips140=on to verify stdlib FIPS 140 delegation")
	}
	for _, params := range []Parameters{MLKEM768(), MLKEM1024()} {
		sk, err := GenerateKey(params)
		if err != nil {
			t.Fatalf("%s GenerateKey: %v", params, err)
		}
		if !sk.usesStdlib() {
			t.Fatalf("%s FIPS 140 private key did not delegate to stdlib", params)
		}
		if !sk.PublicKey().usesStdlib() {
			t.Fatalf("%s FIPS 140 public key did not delegate to stdlib", params)
		}
		ss1, ct := sk.PublicKey().Encapsulate()
		ss2, err := sk.Decapsulate(ct)
		if err != nil {
			t.Fatalf("%s Decapsulate: %v", params, err)
		}
		if !bytes.Equal(ss1, ss2) {
			t.Fatalf("%s shared secret mismatch", params)
		}
		sk.Destroy()
	}
}
