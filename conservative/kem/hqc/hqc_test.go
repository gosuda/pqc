package hqc_test

import (
	"bytes"
	"crypto"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/kem/hqc"
)

func TestHQCAllSetsRoundTrip(t *testing.T) {
	sets := []struct {
		p     hqc.Parameters
		pkLen int
		ctLen int
	}{
		{hqc.HQC1(), 2241, 4433},
		{hqc.HQC3(), 4514, 8978},
		{hqc.HQC5(), 7237, 14421},
	}
	for _, tc := range sets {
		t.Run(tc.p.String(), func(t *testing.T) {
			checkHQCSetRoundTrip(t, tc.p, tc.pkLen, tc.ctLen)
		})
	}
}

func checkHQCSetRoundTrip(t *testing.T, p hqc.Parameters, pkLen, ctLen int) {
	t.Helper()
	if p.PublicKeySize() != pkLen || p.CiphertextSize() != ctLen || p.PrivateKeySize() != hqc.SeedSize || p.SharedKeySize() != hqc.SharedKeySize {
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
	sk2 := checkHQCSeedRoundTrip(t, p, sk)
	defer sk2.Destroy()

	checkHQCEncapDecap(t, pk2, sk2, ctLen)
}

func checkHQCSeedRoundTrip(t *testing.T, p hqc.Parameters, sk *hqc.PrivateKey) *hqc.PrivateKey {
	t.Helper()
	seed, err := sk.Seed()
	if err != nil || len(seed) != hqc.SeedSize {
		t.Fatalf("Seed failed: err=%v len=%d", err, len(seed))
	}
	var seedBuf [hqc.SeedSize]byte
	if err := sk.SeedTo(seedBuf[:]); err != nil || !bytes.Equal(seedBuf[:], seed) {
		t.Fatalf("SeedTo mismatch: %v", err)
	}
	sk2, err := hqc.NewPrivateKey(p, seed)
	if err != nil || !sk2.Equal(sk) {
		t.Fatalf("NewPrivateKey round-trip failed: %v", err)
	}
	return sk2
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
	// Overlapping EncapsulateTo must fail closed with ErrInvalidInput.
	overlap := make([]byte, ctLen)
	if err := pk.EncapsulateTo(overlap[:hqc.SharedKeySize], overlap); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("overlapping EncapsulateTo err = %v, want ErrInvalidInput", err)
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

func TestZeroValueAndNilSafety(t *testing.T) {
	var zeroP hqc.Parameters
	if zeroP.String() != "hqc-invalid" || zeroP.PublicKeySize() != 0 || zeroP.PrivateKeySize() != 0 || zeroP.CiphertextSize() != 0 || zeroP.SharedKeySize() != 0 {
		t.Fatalf("zero Parameters returned unexpected metadata: %+v", zeroP)
	}
	checkHQCZeroPublicKeySafety(t)
	checkHQCZeroPrivateKeySafety(t)
}

func checkHQCZeroPublicKeySafety(t *testing.T) {
	t.Helper()
	var zeroPK hqc.PublicKey
	var nilPK *hqc.PublicKey
	if err := zeroPK.EncapsulateTo(make([]byte, 32), make([]byte, 4433)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroPK.EncapsulateTo err = %v, want ErrInvalidKey", err)
	}
	if err := nilPK.EncapsulateTo(make([]byte, 32), make([]byte, 4433)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nilPK.EncapsulateTo err = %v, want ErrInvalidKey", err)
	}
}

func checkHQCZeroPrivateKeySafety(t *testing.T) {
	t.Helper()
	var zeroSK hqc.PrivateKey
	var nilSK *hqc.PrivateKey
	if _, err := zeroSK.Seed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroSK.Seed err = %v, want ErrInvalidKey", err)
	}
	if _, err := nilSK.Seed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nilSK.Seed err = %v, want ErrInvalidKey", err)
	}
	if _, err := zeroSK.Decapsulate(make([]byte, 4433)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroSK.Decapsulate err = %v, want ErrInvalidKey", err)
	}
	zeroSK.Destroy()
	nilSK.Destroy()
}

func TestHQCNonCanonicalAndConcurrency(t *testing.T) {
	p := hqc.HQC1()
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
	_, ct := sk.PublicKey().Encapsulate()
	var wg sync.WaitGroup
	decap := func() {
		_, _ = sk.Decapsulate(ct)
	}
	wg.Go(decap)
	wg.Go(decap)
	wg.Go(decap)
	wg.Go(decap)
	wg.Go(func() {
		sk.Destroy()
	})
	wg.Wait()
	if _, err := sk.Decapsulate(ct); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("post-destroy Decapsulate err = %v, want ErrKeyDestroyed", err)
	}
	if _, err := sk.Seed(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("post-destroy Seed err = %v, want ErrKeyDestroyed", err)
	}
}

func TestHQCMetaDigest(t *testing.T) {
	raw, err := os.ReadFile(filepath.Join("testdata", "hqc-1_kat.rsp"))
	if err != nil {
		t.Fatalf("read testdata/hqc-1_kat.rsp: %v", err)
	}
	raw = bytes.ReplaceAll(raw, []byte("\r\n"), []byte("\n"))
	sum := sha256.Sum256(raw)
	got := hex.EncodeToString(sum[:])
	metaRaw, err := os.ReadFile("META.yml")
	if err != nil {
		t.Fatalf("read META.yml: %v", err)
	}
	var want string
	for line := range strings.SplitSeq(string(metaRaw), "\n") {
		if after, ok := strings.CutPrefix(strings.TrimSpace(line), "testvectors-sha256:"); ok {
			want = strings.TrimSpace(after)
			break
		}
	}
	if got != want {
		t.Fatalf("META.yml digest mismatch:\ngot:  %s\nwant: %s", got, want)
	}
}
