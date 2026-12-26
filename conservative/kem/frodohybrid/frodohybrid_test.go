package frodohybrid_test

import (
	"bytes"
	"crypto"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/kem/frodohybrid"
	"gosuda.org/pqc/conservative/kem/kemtest"
)

func TestFrodoHybridAllProfilesRoundTrip(t *testing.T) {
	profiles := []struct {
		p     frodohybrid.Parameters
		pkLen int
		ctLen int
	}{
		{frodohybrid.Frodo640SHAKEX25519(), 9648, 9784},
		{frodohybrid.Frodo976SHAKEX448(), 15688, 15848},
		{frodohybrid.Frodo1344SHAKEX448(), 21576, 21752},
		{frodohybrid.SNTRUP761Frodo976SHAKEX448(), 16846, 16887},
	}
	for _, tc := range profiles {
		t.Run(tc.p.String(), func(t *testing.T) {
			checkFrodoHybridProfile(t, tc.p, tc.pkLen, tc.ctLen)
		})
	}
}

func checkFrodoHybridProfile(t *testing.T, p frodohybrid.Parameters, pkLen, ctLen int) {
	t.Helper()
	if p.PublicKeySize() != pkLen || p.CiphertextSize() != ctLen {
		t.Fatalf("size mismatch: pk=%d/%d ct=%d/%d", p.PublicKeySize(), pkLen, p.CiphertextSize(), ctLen)
	}
	sk, err := frodohybrid.GenerateKey(p)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()

	var _ crypto.Decapsulator = sk
	var _ crypto.Encapsulator = sk.PublicKey()

	pk2, err := frodohybrid.NewPublicKey(p, sk.PublicKey().Bytes())
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("NewPublicKey round-trip failed: %v", err)
	}
	checkFrodoHybridEncapDecap(t, pk2, sk)
}

func checkFrodoHybridEncapDecap(t *testing.T, pk *frodohybrid.PublicKey, sk *frodohybrid.PrivateKey) {
	t.Helper()
	ss1, ct := pk.Encapsulate()
	ss2, err := sk.Decapsulate(ct)
	if err != nil || !bytes.Equal(ss1, ss2) {
		t.Fatalf("round-trip failed: err=%v", err)
	}
	ecSize := 56
	if pk.Parameters() == frodohybrid.Frodo640SHAKEX25519() {
		ecSize = 32
	}
	lowCT := append([]byte(nil), ct...)
	clear(lowCT[len(lowCT)-ecSize:])
	ssLow, err := sk.Decapsulate(lowCT)
	if err != nil || bytes.Equal(ssLow, ss1) {
		t.Fatalf("low-order EC implicit reject failed: err=%v", err)
	}
}

func TestFrodoHybridLowOrderX25519RejectAndZeroAllocTo(t *testing.T) {
	p25 := frodohybrid.Frodo640SHAKEX25519()
	sk25, err := frodohybrid.GenerateKey(p25)
	if err != nil {
		t.Fatal(err)
	}
	defer sk25.Destroy()
	badPK := sk25.PublicKey().Bytes()
	clear(badPK[len(badPK)-32:])
	if _, err := frodohybrid.NewPublicKey(p25, badPK); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("all-zero X25519 pk err = %v, want ErrInvalidKey", err)
	}

	p448 := frodohybrid.Frodo976SHAKEX448()
	sk448, err := frodohybrid.GenerateKey(p448)
	if err != nil {
		t.Fatal(err)
	}
	defer sk448.Destroy()
	pk448 := sk448.PublicKey()
	ss := make([]byte, frodohybrid.SharedKeySize)
	ct := make([]byte, p448.CiphertextSize())
	if allocs := testing.AllocsPerRun(2, func() {
		if err := pk448.EncapsulateTo(ss, ct); err != nil {
			t.Fatal(err)
		}
	}); !raceEnabled && allocs != 0 {
		t.Fatalf("Frodo976SHAKEX448 EncapsulateTo allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(2, func() {
		if err := sk448.DecapsulateTo(ss, ct); err != nil {
			t.Fatal(err)
		}
	}); !raceEnabled && allocs != 0 {
		t.Fatalf("Frodo976SHAKEX448 DecapsulateTo allocs = %v, want 0", allocs)
	}
}

func TestFrodoHybridMetaDigest(t *testing.T) {
	p := frodohybrid.Frodo976SHAKEX448()
	got, err := kemtest.ComputeKEMTestVectorsSHA256(p.String(), func(seed []byte) (crypto.Decapsulator, error) {
		return frodohybrid.NewPrivateKey(p, seed)
	}, frodohybrid.SeedSize, p.EncapsSeedSize())
	if err != nil {
		t.Fatalf("ComputeKEMTestVectorsSHA256: %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got); err != nil {
		t.Fatal(err)
	}
}
