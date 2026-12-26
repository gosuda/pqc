package sntrup_test

import (
	"bytes"
	"crypto"
	"errors"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/kem/sntrup"
)

type sntrupTestCase struct {
	p     sntrup.Parameters
	pkLen int
	ctLen int
	skLen int
}

func TestSNTRUPAllParameterSetsRoundTrip(t *testing.T) {
	sets := []sntrupTestCase{
		{sntrup.SNTRUP761(), 1158, 1039, 1763},
		{sntrup.SNTRUP1013(), 1623, 1455, 2417},
		{sntrup.SNTRUP1277(), 2067, 1847, 3059},
	}
	for _, tc := range sets {
		t.Run(tc.p.String(), func(t *testing.T) {
			checkSNTRUPSetRoundTrip(t, tc)
		})
	}
}

func checkSNTRUPSetRoundTrip(t *testing.T, tc sntrupTestCase) {
	t.Helper()
	p := tc.p
	if p.PublicKeySize() != tc.pkLen || p.CiphertextSize() != tc.ctLen || p.PrivateKeySize() != tc.skLen {
		t.Fatalf("unexpected sizes for %s", p)
	}
	sk, err := sntrup.GenerateKey(p)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()

	var _ crypto.Decapsulator = sk
	var _ crypto.Encapsulator = sk.PublicKey()

	pk2, err := sntrup.NewPublicKey(p, sk.PublicKey().Bytes())
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("NewPublicKey round-trip failed: %v", err)
	}
	sk2 := checkSNTRUPSeedAndExpanded(t, p, sk)
	defer sk2.Destroy()

	checkSNTRUPEncapDecap(t, pk2, sk2, tc.ctLen)
}

func checkSNTRUPSeedAndExpanded(t *testing.T, p sntrup.Parameters, sk *sntrup.PrivateKey) *sntrup.PrivateKey {
	t.Helper()
	seed, err := sk.Seed()
	if err != nil || len(seed) != sntrup.SeedSize {
		t.Fatalf("Seed failed: err=%v", err)
	}
	skSeed, err := sntrup.NewPrivateKey(p, seed)
	if err != nil || !skSeed.Equal(sk) {
		t.Fatalf("NewPrivateKey(seed) round-trip failed: %v", err)
	}
	defer skSeed.Destroy()

	exp, err := sk.ExpandedBytes()
	if err != nil {
		t.Fatalf("ExpandedBytes: %v", err)
	}
	sk2, err := sntrup.NewPrivateKeyFromExpanded(p, exp)
	if err != nil || !sk2.Equal(sk) {
		t.Fatalf("NewPrivateKeyFromExpanded round-trip failed: %v", err)
	}
	if _, err := sk2.Seed(); !errors.Is(err, pqc.ErrNoSeed) {
		t.Fatalf("expanded key Seed() err = %v, want ErrNoSeed", err)
	}
	return sk2
}

func checkSNTRUPEncapDecap(t *testing.T, pk *sntrup.PublicKey, sk *sntrup.PrivateKey, ctLen int) {
	t.Helper()
	overlap := make([]byte, ctLen)
	if err := pk.EncapsulateTo(overlap[:sntrup.SharedKeySize], overlap); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("EncapsulateTo overlap err = %v, want ErrInvalidInput", err)
	}
	ss1, ct := pk.Encapsulate()
	if len(ss1) != sntrup.SharedKeySize || len(ct) != ctLen {
		t.Fatalf("ss/ct len mismatch: %d / %d", len(ss1), len(ct))
	}
	ss2, err := sk.Decapsulate(ct)
	if err != nil || !bytes.Equal(ss1, ss2) {
		t.Fatalf("Decapsulate failed: %v", err)
	}
	checkSNTRUPRejectAndAlias(t, sk, ss1, ct)
}

func checkSNTRUPRejectAndAlias(t *testing.T, sk *sntrup.PrivateKey, ss1, ct []byte) {
	t.Helper()
	badCT := append([]byte(nil), ct...)
	badCT[0] ^= 0x01
	ssRej1, err1 := sk.Decapsulate(badCT)
	ssRej2, err2 := sk.Decapsulate(badCT)
	if err1 != nil || err2 != nil || bytes.Equal(ssRej1, ss1) || !bytes.Equal(ssRej1, ssRej2) {
		t.Fatal("implicit reject invariant failed")
	}
	buf := append([]byte(nil), ct...)
	if err := sk.DecapsulateTo(buf[:sntrup.SharedKeySize], buf); err != nil || !bytes.Equal(buf[:sntrup.SharedKeySize], ss1) {
		t.Fatalf("aliased DecapsulateTo failed: %v", err)
	}
}

func TestZeroValueAndNilSafety(t *testing.T) {
	var zeroPK sntrup.PublicKey
	var nilPK *sntrup.PublicKey
	if err := zeroPK.EncapsulateTo(make([]byte, 32), make([]byte, 1039)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroPK.EncapsulateTo err = %v", err)
	}
	if err := nilPK.EncapsulateTo(make([]byte, 32), make([]byte, 1039)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nilPK.EncapsulateTo err = %v", err)
	}
	var zeroSK sntrup.PrivateKey
	var nilSK *sntrup.PrivateKey
	if _, err := zeroSK.Seed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroSK.Seed err = %v", err)
	}
	if _, err := nilSK.ExpandedBytes(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nilSK.ExpandedBytes err = %v", err)
	}
	if _, err := zeroSK.Decapsulate(make([]byte, 1039)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroSK.Decapsulate err = %v", err)
	}
	zeroSK.Destroy()
	nilSK.Destroy()
}

func TestSNTRUPInvalidInputsAndConcurrency(t *testing.T) {
	p := sntrup.SNTRUP761()
	badPK := bytes.Repeat([]byte{0xFF}, p.PublicKeySize())
	if _, err := sntrup.NewPublicKey(p, badPK); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("all-0xFF pk err = %v, want ErrInvalidKey", err)
	}
	if _, err := sntrup.NewPublicKey(p, badPK[:10]); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("short pk err = %v", err)
	}
	sk, err := sntrup.GenerateKey(p)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := sk.Decapsulate(make([]byte, p.CiphertextSize()-1)); !errors.Is(err, pqc.ErrInvalidCiphertext) {
		t.Fatalf("short ct err = %v, want ErrInvalidCiphertext", err)
	}
	exp, err := sk.ExpandedBytes()
	if err != nil {
		t.Fatal(err)
	}
	sk2, err := sntrup.NewPrivateKeyFromExpanded(p, exp)
	if err != nil {
		t.Fatal(err)
	}
	var wg sync.WaitGroup
	wg.Go(func() { _ = sk.Equal(sk2) })
	wg.Go(func() { _ = sk2.Equal(sk) })
	wg.Go(func() { sk.Destroy(); sk.Destroy() })
	wg.Wait()
	sk2.Destroy()
	if _, err := sk.Decapsulate(make([]byte, p.CiphertextSize())); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Decapsulate err = %v, want ErrKeyDestroyed", err)
	}
}
