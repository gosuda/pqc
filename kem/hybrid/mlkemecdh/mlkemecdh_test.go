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
	if nilSK.AsDecapsulator() != nil || zeroSK.AsDecapsulator() != nil {
		t.Fatal("nil or zero PrivateKey.AsDecapsulator() returned non-nil interface")
	}
	if _, err := nilSK.ExportSeed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nil ExportSeed err = %v", err)
	}
	if _, err := zeroSK.ExportSeed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero ExportSeed err = %v", err)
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
	if zeroP.String() != "MLKEM-ECDH-invalid" || zeroP.PublicKeySize() != 0 || zeroP.SeedSize() != 0 || zeroP.CiphertextSize() != 0 || zeroP.SharedKeySize() != 0 {
		t.Fatalf("zero Parameters returned unexpected metadata: %+v", zeroP)
	}
	verifyZeroPrivateKeySafety(t)
}

func TestZeroPublicKeySafety(t *testing.T) {
	var zeroPK mlkemecdh.PublicKey
	if err := zeroPK.EncapsulateTo(make([]byte, mlkemecdh.SharedKeySize), make([]byte, mlkemecdh.MLKEM768P256CiphertextSize)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PublicKey.EncapsulateTo err = %v, want ErrInvalidKey", err)
	}
	if ss, ct, err := zeroPK.Encapsulate(); ss != nil || ct != nil || !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PublicKey.Encapsulate error = %v, want ErrInvalidKey and no output", err)
	}
}

func verifyMLKEMECDHParamAliasAndDestroy(t *testing.T, p mlkemecdh.Parameters) {
	t.Helper()
	sk1, err := mlkemecdh.GenerateKey(p)
	if err != nil {
		t.Fatal(err)
	}
	seed1, err := sk1.ExportSeed()
	if err != nil {
		t.Fatal(err)
	}
	sk2, err := p.ImportSeed(seed1)
	if err != nil {
		t.Fatal(err)
	}
	overlap := make([]byte, p.CiphertextSize())
	if err := sk1.PublicKey().EncapsulateTo(overlap[:mlkemecdh.SharedKeySize], overlap); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("%s EncapsulateTo overlap err = %v, want ErrInvalidInput", p, err)
	}
	ss, ct, err := sk1.PublicKey().Encapsulate()
	if err != nil {
		t.Fatal(err)
	}
	aliasBuf := append([]byte(nil), ct...)
	if err := sk1.DecapsulateTo(aliasBuf[:mlkemecdh.SharedKeySize], aliasBuf); err != nil || !bytes.Equal(aliasBuf[:mlkemecdh.SharedKeySize], ss) {
		t.Fatalf("aliased DecapsulateTo failed: %v", err)
	}

	verifyConcurrentDestroy(t, sk1, sk2, ct)
}

func verifyConcurrentDestroy(t *testing.T, sk1, sk2 *mlkemecdh.PrivateKey, ct []byte) {
	t.Helper()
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
	if _, err := sk1.ExportSeed(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed ExportSeed err = %v, want ErrKeyDestroyed", err)
	}
}

func TestMLKEMECDHZeroKeyAliasAndConcurrentDestroy(t *testing.T) {
	for _, p := range []mlkemecdh.Parameters{mlkemecdh.MLKEM768P256(), mlkemecdh.MLKEM1024P384()} {
		verifyMLKEMECDHParamAliasAndDestroy(t, p)
	}
}
