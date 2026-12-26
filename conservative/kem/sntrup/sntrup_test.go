package sntrup_test

import (
	"bytes"
	"crypto"
	"errors"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/kem/kemtest"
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
	sk2, err := sntrup.NewPrivateKey(p, sk.Bytes())
	if err != nil || !sk2.Equal(sk) {
		t.Fatalf("NewPrivateKey round-trip failed: %v", err)
	}
	defer sk2.Destroy()

	checkSNTRUPEncapDecap(t, pk2, sk2, tc.ctLen)
}

func checkSNTRUPEncapDecap(t *testing.T, pk *sntrup.PublicKey, sk *sntrup.PrivateKey, ctLen int) {
	t.Helper()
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

func TestSNTRUPInvalidInputsAndConcurrency(t *testing.T) {
	p := sntrup.SNTRUP761()
	// Non-canonical all-0xFF public key must be rejected.
	badPK := bytes.Repeat([]byte{0xFF}, p.PublicKeySize())
	if _, err := sntrup.NewPublicKey(p, badPK); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("all-0xFF pk err = %v, want ErrInvalidKey", err)
	}
	// Wrong lengths.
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
	sk2, err := sntrup.NewPrivateKey(p, sk.Bytes())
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

func TestSNTRUPMetaDigest(t *testing.T) {
	got, err := kemtest.ComputeKEMTestVectorsSHA256("sntrup761", func(seed []byte) (crypto.Decapsulator, error) {
		return sntrup.NewPrivateKeyFromSeed(sntrup.SNTRUP761(), seed)
	}, sntrup.SeedSize, sntrup.EncapsSeedSize)
	if err != nil {
		t.Fatalf("ComputeKEMTestVectorsSHA256: %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got); err != nil {
		t.Fatal(err)
	}
}
