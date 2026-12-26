package hqc_test

import (
	"bytes"
	"crypto"
	"errors"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/kem/hqc"
	"gosuda.org/pqc/conservative/kem/kemtest"
)

func TestHQCAllDraft2025SetsRoundTrip(t *testing.T) {
	sets := []struct {
		p     hqc.Parameters
		pkLen int
		ctLen int
	}{
		{hqc.HQC128Draft2025(), 2241, 4433},
		{hqc.HQC192Draft2025(), 4514, 8978},
		{hqc.HQC256Draft2025(), 7237, 14421},
	}
	for _, tc := range sets {
		t.Run(tc.p.String(), func(t *testing.T) {
			checkHQCSetRoundTrip(t, tc.p, tc.pkLen, tc.ctLen)
		})
	}
}

func checkHQCSetRoundTrip(t *testing.T, p hqc.Parameters, pkLen, ctLen int) {
	t.Helper()
	if p.PublicKeySize() != pkLen || p.CiphertextSize() != ctLen {
		t.Fatalf("sizes mismatch for %s", p)
	}
	sk, err := hqc.GenerateKey(p)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()

	var _ crypto.Decapsulator = sk
	var _ crypto.Encapsulator = sk.PublicKey()

	pk2, err := hqc.NewPublicKey(p, sk.PublicKey().Bytes())
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("NewPublicKey round-trip failed: %v", err)
	}
	sk2, err := hqc.NewPrivateKey(p, sk.Bytes())
	if err != nil || !sk2.Equal(sk) {
		t.Fatalf("NewPrivateKey round-trip failed: %v", err)
	}
	defer sk2.Destroy()

	checkHQCExpandedKeyRoundTrip(t, p, sk)
	checkHQCEncapDecap(t, pk2, sk2, ctLen)
}

func checkHQCExpandedKeyRoundTrip(t *testing.T, p hqc.Parameters, sk *hqc.PrivateKey) {
	t.Helper()
	expBytes := sk.ExpandedBytes()
	if len(expBytes) != p.ExpandedPrivateKeySize() {
		t.Fatalf("ExpandedBytes len = %d, want %d", len(expBytes), p.ExpandedPrivateKeySize())
	}
	skExp, err := hqc.NewPrivateKeyFromExpanded(p, expBytes)
	if err != nil || !skExp.Equal(sk) {
		t.Fatalf("NewPrivateKeyFromExpanded round-trip failed: %v", err)
	}
	defer skExp.Destroy()
	badExp := append([]byte(nil), expBytes...)
	badExp[0] ^= 0x01
	if _, err := hqc.NewPrivateKeyFromExpanded(p, badExp); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("tampered expanded key err = %v, want ErrInvalidKey", err)
	}
}

func checkHQCEncapDecap(t *testing.T, pk *hqc.PublicKey, sk *hqc.PrivateKey, ctLen int) {
	t.Helper()
	ss1, ct := pk.Encapsulate()
	if len(ss1) != hqc.SharedKeySize || len(ct) != ctLen {
		t.Fatalf("ss/ct len mismatch: %d / %d", len(ss1), len(ct))
	}
	ss2, err := sk.Decapsulate(ct)
	if err != nil || !bytes.Equal(ss1, ss2) {
		t.Fatalf("Decapsulate failed: %v", err)
	}
	checkHQCRejectAndAlias(t, sk, ss1, ct)
}

func checkHQCRejectAndAlias(t *testing.T, sk *hqc.PrivateKey, ss1, ct []byte) {
	t.Helper()
	badCT := append([]byte(nil), ct...)
	badCT[0] ^= 0x01
	ssRej1, err1 := sk.Decapsulate(badCT)
	ssRej2, err2 := sk.Decapsulate(badCT)
	if err1 != nil || err2 != nil || bytes.Equal(ssRej1, ss1) || !bytes.Equal(ssRej1, ssRej2) {
		t.Fatal("implicit reject invariant failed")
	}
	buf := append([]byte(nil), ct...)
	if err := sk.DecapsulateTo(buf[:hqc.SharedKeySize], buf); err != nil || !bytes.Equal(buf[:hqc.SharedKeySize], ss1) {
		t.Fatalf("aliased DecapsulateTo failed: %v", err)
	}
}

func TestHQCNonCanonicalAndConcurrency(t *testing.T) {
	p := hqc.HQC128Draft2025()
	sk, err := hqc.GenerateKey(p)
	if err != nil {
		t.Fatal(err)
	}
	// Non-zero unused high bits in final byte of pk must be rejected.
	badPK := sk.PublicKey().Bytes()
	badPK[len(badPK)-1] |= 0x80
	if _, err := hqc.NewPublicKey(p, badPK); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("non-canonical pk err = %v, want ErrInvalidKey", err)
	}
	if _, err := sk.Decapsulate(make([]byte, p.CiphertextSize()-1)); !errors.Is(err, pqc.ErrInvalidCiphertext) {
		t.Fatalf("short ct err = %v", err)
	}
	sk2, err := hqc.NewPrivateKey(p, sk.Bytes())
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

func TestHQCMetaDigest(t *testing.T) {
	got, err := kemtest.ComputeKEMTestVectorsSHA256("HQC-128-Draft2025", func(seed []byte) (crypto.Decapsulator, error) {
		return hqc.NewPrivateKey(hqc.HQC128Draft2025(), seed)
	}, hqc.SeedSize, hqc.EncapsSeedSize)
	if err != nil {
		t.Fatalf("ComputeKEMTestVectorsSHA256: %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got); err != nil {
		t.Fatal(err)
	}
}
