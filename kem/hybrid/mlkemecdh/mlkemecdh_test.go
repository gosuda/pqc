package mlkemecdh_test

import (
	"bytes"
	"errors"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/hybrid/mlkemecdh"
)

func verifyZeroPrivateKeySafety(t *testing.T) {
	t.Helper()
	var nilSK *mlkemecdh.PrivateKey
	var zeroSK mlkemecdh.PrivateKey
	if nilSK.Encapsulator() != nil || zeroSK.Encapsulator() != nil {
		t.Fatal("nil or zero PrivateKey.Encapsulator() returned non-nil interface")
	}
	if _, err := nilSK.Seed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nil Seed err = %v", err)
	}
	if _, err := zeroSK.Seed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero Seed err = %v", err)
	}
	if zeroSK.Equal(&zeroSK) {
		t.Fatal("zero PrivateKey.Equal returned true")
	}
	zeroSK.Destroy()
	if _, err := zeroSK.Decapsulate(make([]byte, mlkemecdh.MLKEM768P256CiphertextSize)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PrivateKey.Decapsulate err = %v, want ErrInvalidKey", err)
	}
}

func TestZeroValueAndNilSafety(t *testing.T) {
	var zeroP mlkemecdh.Parameters
	if zeroP.String() != "MLKEM-ECDH-invalid" || zeroP.PublicKeySize() != 0 || zeroP.PrivateKeySize() != 0 || zeroP.CiphertextSize() != 0 || zeroP.SharedKeySize() != 0 {
		t.Fatalf("zero Parameters returned unexpected metadata: %+v", zeroP)
	}
	verifyZeroPrivateKeySafety(t)

	var zeroPK mlkemecdh.PublicKey
	if err := zeroPK.EncapsulateTo(make([]byte, mlkemecdh.SharedKeySize), make([]byte, mlkemecdh.MLKEM768P256CiphertextSize)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PublicKey.EncapsulateTo err = %v, want ErrInvalidKey", err)
	}
	defer func() {
		if recover() == nil {
			t.Fatal("zero PublicKey.Encapsulate did not panic")
		}
	}()
	_, _ = zeroPK.Encapsulate()
}

func verifyMLKEMECDHParamAliasAndDestroy(t *testing.T, p mlkemecdh.Parameters) {
	t.Helper()
	sk1, err := mlkemecdh.GenerateKey(p)
	if err != nil {
		t.Fatal(err)
	}
	seed1, err := sk1.Seed()
	if err != nil {
		t.Fatal(err)
	}
	sk2, err := mlkemecdh.NewPrivateKey(p, seed1)
	if err != nil {
		t.Fatal(err)
	}
	overlap := make([]byte, p.CiphertextSize())
	if err := sk1.PublicKey().EncapsulateTo(overlap[:mlkemecdh.SharedKeySize], overlap); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("%s EncapsulateTo overlap err = %v, want ErrInvalidInput", p, err)
	}
	ss, ct := sk1.PublicKey().Encapsulate()
	aliasBuf := append([]byte(nil), ct...)
	if err := sk1.DecapsulateTo(aliasBuf[:mlkemecdh.SharedKeySize], aliasBuf); err != nil || !bytes.Equal(aliasBuf[:mlkemecdh.SharedKeySize], ss) {
		t.Fatalf("aliased DecapsulateTo failed: %v", err)
	}

	var wg sync.WaitGroup
	wg.Go(func() { _ = sk1.Equal(sk2) })
	wg.Go(func() { _ = sk2.Equal(sk1) })
	wg.Go(func() { _, _ = sk1.Decapsulate(ct) })
	wg.Go(func() { sk1.Destroy(); sk1.Destroy() })
	wg.Wait()
	sk2.Destroy()
	if _, err := sk1.Decapsulate(ct); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Decapsulate err = %v, want ErrKeyDestroyed", err)
	}
	if _, err := sk1.Seed(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Seed err = %v, want ErrKeyDestroyed", err)
	}
}

func TestMLKEMECDHZeroKeyAliasAndConcurrentDestroy(t *testing.T) {
	for _, p := range []mlkemecdh.Parameters{mlkemecdh.MLKEM768P256(), mlkemecdh.MLKEM1024P384()} {
		verifyMLKEMECDHParamAliasAndDestroy(t, p)
	}
}
