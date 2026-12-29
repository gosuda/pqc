//go:build go1.27

package stdinterop_test

import (
	"bytes"
	"crypto/fips140"
	stdmldsa "crypto/mldsa"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/mldsa"
	"gosuda.org/pqc/sign/mldsa/stdinterop"
)

func TestStdlibInteropRoundTrip(t *testing.T) {
	for _, p := range []mldsa.Parameters{mldsa.MLDSA44(), mldsa.MLDSA65(), mldsa.MLDSA87()} {
		t.Run(p.String(), func(t *testing.T) {
			verifyStdInteropParam(t, p)
		})
	}
	var zeroSK mldsa.PrivateKey
	if _, err := stdinterop.ToStdlibPrivateKey(&zeroSK); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("ToStdlibPrivateKey(zeroSK) err = %v, want ErrInvalidKey", err)
	}
}

func verifyStdInteropParam(t *testing.T, p mldsa.Parameters) {
	t.Helper()
	sk, err := mldsa.GenerateKey(p)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()

	stdSK, err := stdinterop.ToStdlibPrivateKey(sk)
	stdPK, err2 := stdinterop.ToStdlibPublicKey(sk.PublicKey())
	if err != nil || err2 != nil || !bytes.Equal(stdPK.Bytes(), sk.PublicKey().Bytes()) {
		t.Fatalf("ToStdlib(%s) failed: %v / %v", p, err, err2)
	}
	verifyStdInteropSigs(t, sk, stdSK, stdPK)
	sk2, err := stdinterop.FromStdlibPrivateKey(stdSK)
	pk2, err2 := stdinterop.FromStdlibPublicKey(stdPK)
	if err != nil || err2 != nil || !sk.Equal(sk2) || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("FromStdlib(%s) failed: %v / %v", p, err, err2)
	}
	verifyStdInteropErrors(t, p, sk, sk2)
}

func verifyStdInteropErrors(t *testing.T, p mldsa.Parameters, sk, sk2 *mldsa.PrivateKey) {
	t.Helper()
	sk2.Destroy()
	if _, err := stdinterop.ToStdlibPrivateKey(sk2); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("ToStdlibPrivateKey(destroyed %s) err = %v, want ErrKeyDestroyed", p, err)
	}
	exp, err := sk.ExpandedBytes()
	if fips140.Enabled() {
		if !errors.Is(err, pqc.ErrUnsupportedSuite) {
			t.Fatalf("ExpandedBytes(%s) under fips140 err = %v, want ErrUnsupportedSuite", p, err)
		}
		return
	}
	if err != nil {
		t.Fatalf("ExpandedBytes(%s): %v", p, err)
	}
	expSK, err := mldsa.NewPrivateKeyFromExpanded(p, exp)
	if err != nil {
		t.Fatalf("NewPrivateKeyFromExpanded(%s): %v", p, err)
	}
	defer expSK.Destroy()
	if _, err := stdinterop.ToStdlibPrivateKey(expSK); !errors.Is(err, pqc.ErrNoSeed) {
		t.Fatalf("ToStdlibPrivateKey(expanded-only %s) err = %v, want ErrNoSeed", p, err)
	}
}

func verifyStdInteropSigs(t *testing.T, sk *mldsa.PrivateKey, stdSK *stdmldsa.PrivateKey, stdPK *stdmldsa.PublicKey) {
	t.Helper()
	msg := []byte("stdinterop-test")
	sigStd, err := stdSK.SignDeterministic(msg, &stdmldsa.Options{Context: "ctx"})
	sigOur, err2 := sk.SignDeterministic(msg, nil)
	if err != nil || err2 != nil {
		t.Fatalf("SignDeterministic: %v / %v", err, err2)
	}
	if err := stdmldsa.Verify(stdPK, msg, sigOur, nil); err != nil {
		t.Fatalf("stdlib Verify of our sig failed: %v", err)
	}
	if err := mldsa.Verify(sk.PublicKey(), msg, sigStd, nil); err == nil {
		t.Fatal("mismatched context unexpectedly verified")
	}
	if err := mldsa.Verify(sk.PublicKey(), msg, sigStd, &pqc.SignOptions{Context: "ctx"}); err != nil {
		t.Fatalf("our Verify of stdlib ctx sig failed: %v", err)
	}
}
