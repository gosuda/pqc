package mlkemecdh_test

import (
	"bytes"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/hybrid/mlkemecdh"
)

func verifyHybridKEMMetadata(t *testing.T, kem pqc.KEM, pk []byte) {
	t.Helper()
	if kem.SeedSize() != mlkemecdh.SeedSize || kem.SharedKeySize() != mlkemecdh.SharedKeySize {
		t.Fatalf("%s unexpected SeedSize=%d SharedKeySize=%d", kem.Name(), kem.SeedSize(), kem.SharedKeySize())
	}
	if len(pk) != kem.PublicKeySize() {
		t.Fatalf("%s PublicKey len = %d, want %d", kem.Name(), len(pk), kem.PublicKeySize())
	}
	if err := kem.ValidatePublicKey(pk); err != nil {
		t.Fatalf("%s ValidatePublicKey: %v", kem.Name(), err)
	}
}

func verifyHybridKEMRoundTrip(t *testing.T, kem pqc.KEM) {
	t.Helper()
	dec, err := kem.GenerateKey()
	if err != nil {
		t.Fatalf("%s GenerateKey: %v", kem.Name(), err)
	}
	pk := dec.PublicKey()
	verifyHybridKEMMetadata(t, kem, pk)
	ss1, ct, err := kem.Encapsulate(pk)
	if err != nil {
		dec.Destroy()
		t.Fatalf("%s Encapsulate: %v", kem.Name(), err)
	}
	if len(ct) != kem.CiphertextSize() || len(ss1) != kem.SharedKeySize() {
		dec.Destroy()
		t.Fatalf("%s Encapsulate sizes ct=%d ss=%d", kem.Name(), len(ct), len(ss1))
	}
	ss2, err := dec.Decapsulate(ct)
	dec.Destroy()
	if err != nil || !bytes.Equal(ss1, ss2) {
		t.Fatalf("%s Decapsulate mismatch: err=%v", kem.Name(), err)
	}
	if _, err := dec.Decapsulate(ct); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("%s destroyed Decapsulate err = %v, want ErrKeyDestroyed", kem.Name(), err)
	}
}

func verifyHybridKEMExpand(t *testing.T, kem pqc.KEM) {
	t.Helper()
	var seed [mlkemecdh.SeedSize]byte
	for i := range seed {
		seed[i] = byte(i + 17)
	}
	dec1, err := kem.ExpandPrivateKey(seed[:])
	if err != nil {
		t.Fatalf("%s ExpandPrivateKey: %v", kem.Name(), err)
	}
	defer dec1.Destroy()
	dec2, err := kem.ExpandPrivateKey(seed[:])
	if err != nil {
		t.Fatalf("%s ExpandPrivateKey(2): %v", kem.Name(), err)
	}
	defer dec2.Destroy()
	if !bytes.Equal(dec1.PublicKey(), dec2.PublicKey()) {
		t.Fatalf("%s ExpandPrivateKey not deterministic", kem.Name())
	}
	ss1, ct, err := kem.Encapsulate(dec1.PublicKey())
	if err != nil {
		t.Fatalf("%s Encapsulate: %v", kem.Name(), err)
	}
	ss2, err := dec2.Decapsulate(ct)
	if err != nil || !bytes.Equal(ss1, ss2) {
		t.Fatalf("%s expanded Decapsulate mismatch: err=%v", kem.Name(), err)
	}
	if _, err := kem.ExpandPrivateKey(seed[:mlkemecdh.SeedSize-1]); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("%s short seed err = %v, want ErrInvalidKey", kem.Name(), err)
	}
}

func verifyZeroHybridKEMMetadata(t *testing.T, zero pqc.KEM) {
	t.Helper()
	if zero.Name() != "MLKEM-ECDH-invalid" || zero.SeedSize() != 0 || zero.PublicKeySize() != 0 {
		t.Fatalf("zero Parameters returned unexpected KEM metadata: %s", zero.Name())
	}
	if zero.CiphertextSize() != 0 || zero.SharedKeySize() != 0 {
		t.Fatalf("zero Parameters returned unexpected sizes: ct=%d ss=%d", zero.CiphertextSize(), zero.SharedKeySize())
	}
}

func verifyZeroHybridKEM(t *testing.T, zero pqc.KEM) {
	t.Helper()
	verifyZeroHybridKEMMetadata(t, zero)
	if _, err := zero.GenerateKey(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero GenerateKey err = %v, want ErrInvalidKey", err)
	}
	if _, err := zero.ExpandPrivateKey(make([]byte, mlkemecdh.SeedSize)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero ExpandPrivateKey err = %v, want ErrInvalidKey", err)
	}
	if err := zero.ValidatePublicKey(nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero ValidatePublicKey err = %v, want ErrInvalidKey", err)
	}
	if _, _, err := zero.Encapsulate(nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero Encapsulate err = %v, want ErrInvalidKey", err)
	}
}

func TestKEMInterface(t *testing.T) {
	for _, p := range []mlkemecdh.Parameters{mlkemecdh.MLKEM768P256(), mlkemecdh.MLKEM1024P384()} {
		t.Run(p.Name(), func(t *testing.T) {
			var kem pqc.KEM = p
			verifyHybridKEMRoundTrip(t, kem)
			verifyHybridKEMExpand(t, kem)
		})
	}
	verifyZeroHybridKEM(t, mlkemecdh.Parameters{})
}
