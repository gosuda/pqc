package sntruphqc_test

import (
	"bytes"
	"crypto"
	"errors"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/kem/kemtest"
	"gosuda.org/pqc/conservative/kem/sntruphqc"
)

func TestFlagshipThreeWayHybridAllProfiles(t *testing.T) {
	profiles := []struct {
		p     sntruphqc.Parameters
		pkLen int
		ctLen int
	}{
		{sntruphqc.SNTRUP761HQC192Draft2025X448(), 5728, 10073},
		{sntruphqc.SNTRUP1013HQC256Draft2025X448(), 8916, 15932},
		{sntruphqc.SNTRUP1277HQC256Draft2025X448(), 9360, 16324},
	}
	for _, tc := range profiles {
		t.Run(tc.p.String(), func(t *testing.T) {
			checkFlagshipProfile(t, tc.p, tc.pkLen, tc.ctLen)
		})
	}
}

func checkFlagshipProfile(t *testing.T, p sntruphqc.Parameters, pkLen, ctLen int) {
	t.Helper()
	if p.PublicKeySize() != pkLen || p.CiphertextSize() != ctLen {
		t.Fatalf("wire size mismatch: pk=%d/%d ct=%d/%d", p.PublicKeySize(), pkLen, p.CiphertextSize(), ctLen)
	}
	sk, err := sntruphqc.GenerateKey(p)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()

	var _ crypto.Decapsulator = sk
	var _ crypto.Encapsulator = sk.PublicKey()

	pk2, err := sntruphqc.NewPublicKey(p, sk.PublicKey().Bytes())
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("NewPublicKey round-trip failed: %v", err)
	}
	sk2, err := sntruphqc.NewPrivateKey(p, sk.Bytes())
	if err != nil || !sk2.Equal(sk) {
		t.Fatalf("NewPrivateKey round-trip failed: %v", err)
	}
	defer sk2.Destroy()

	checkFlagshipEncapAndTamper(t, pk2, sk2, ctLen)
}

func checkFlagshipEncapAndTamper(t *testing.T, pk *sntruphqc.PublicKey, sk *sntruphqc.PrivateKey, ctLen int) {
	t.Helper()
	ss1, ct := pk.Encapsulate()
	if len(ss1) != sntruphqc.SharedKeySize || len(ct) != ctLen {
		t.Fatalf("ss/ct len mismatch: %d/%d", len(ss1), len(ct))
	}
	ss2, err := sk.Decapsulate(ct)
	if err != nil || !bytes.Equal(ss1, ss2) {
		t.Fatalf("Decapsulate failed: %v", err)
	}
	checkFlagshipTamperAndAlias(t, sk, ss1, ct)
}

func checkFlagshipTamperAndAlias(t *testing.T, sk *sntruphqc.PrivateKey, ss1, ct []byte) {
	t.Helper()
	ctLen := len(ct)
	for _, off := range []int{0, ctLen - 56 - 10, ctLen - 1} {
		bad := append([]byte(nil), ct...)
		bad[off] ^= 0x01
		ssBad, err := sk.Decapsulate(bad)
		if err != nil || bytes.Equal(ssBad, ss1) {
			t.Fatalf("offset %d tamper failed: err=%v", off, err)
		}
	}
	checkFlagshipLowOrderAndAlias(t, sk, ss1, ct)
}

func checkFlagshipLowOrderAndAlias(t *testing.T, sk *sntruphqc.PrivateKey, ss1, ct []byte) {
	t.Helper()
	lowOrderCT := append([]byte(nil), ct...)
	clear(lowOrderCT[len(ct)-56:])
	ssLow1, err1 := sk.Decapsulate(lowOrderCT)
	ssLow2, err2 := sk.Decapsulate(lowOrderCT)
	if err1 != nil || err2 != nil || !bytes.Equal(ssLow1, ssLow2) || bytes.Equal(ssLow1, ss1) {
		t.Fatal("low-order X448 implicit reject invariant failed")
	}
	buf := append([]byte(nil), ct...)
	if err := sk.DecapsulateTo(buf[:sntruphqc.SharedKeySize], buf); err != nil || !bytes.Equal(buf[:sntruphqc.SharedKeySize], ss1) {
		t.Fatalf("aliased DecapsulateTo failed: %v", err)
	}
}

func TestSNTRUPHQCConcurrencyAndErrors(t *testing.T) {
	p := sntruphqc.SNTRUP761HQC192Draft2025X448()
	sk1, err := sntruphqc.GenerateKey(p)
	if err != nil {
		t.Fatal(err)
	}
	sk2, err := sntruphqc.NewPrivateKey(p, sk1.Bytes())
	if err != nil {
		t.Fatal(err)
	}
	if _, err := sk1.Decapsulate(make([]byte, p.CiphertextSize()-1)); !errors.Is(err, pqc.ErrInvalidCiphertext) {
		t.Fatalf("short ct err = %v", err)
	}
	var wg sync.WaitGroup
	wg.Go(func() { _ = sk1.Equal(sk2) })
	wg.Go(func() { _ = sk2.Equal(sk1) })
	wg.Go(func() { sk1.Destroy(); sk1.Destroy() })
	wg.Wait()
	sk2.Destroy()
	if _, err := sk1.Decapsulate(make([]byte, p.CiphertextSize())); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Decapsulate err = %v", err)
	}
}

func TestSNTRUPHQCMetaDigest(t *testing.T) {
	p := sntruphqc.SNTRUP761HQC192Draft2025X448()
	got, err := kemtest.ComputeKEMTestVectorsSHA256(p.String(), func(seed []byte) (crypto.Decapsulator, error) {
		return sntruphqc.NewPrivateKey(p, seed)
	}, sntruphqc.SeedSize, sntruphqc.EncapsSeedSize)
	if err != nil {
		t.Fatalf("ComputeKEMTestVectorsSHA256: %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got); err != nil {
		t.Fatal(err)
	}
}
