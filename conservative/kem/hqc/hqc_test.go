package hqc_test

import (
	"bytes"
	"crypto"
	"crypto/aes"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/internal/kemdet"
	"gosuda.org/pqc/conservative/kem/hqc"
)

type nistDRBG struct {
	key [32]byte
	v   [16]byte
}

func newNISTDRBG(seed48 []byte) *nistDRBG {
	d := &nistDRBG{}
	d.update(seed48)
	return d
}

func (d *nistDRBG) incV() {
	for j := 15; j >= 0; j-- {
		if d.v[j] == 0xff {
			d.v[j] = 0
		} else {
			d.v[j]++
			break
		}
	}
}

func (d *nistDRBG) update(provided []byte) {
	blk, err := aes.NewCipher(d.key[:])
	if err != nil {
		panic(err)
	}
	var temp [48]byte
	for i := range 3 {
		d.incV()
		blk.Encrypt(temp[i*16:(i+1)*16], d.v[:])
	}
	for i := range provided {
		temp[i] ^= provided[i]
	}
	copy(d.key[:], temp[:32])
	copy(d.v[:], temp[32:48])
}

func (d *nistDRBG) read(out []byte) {
	blk, err := aes.NewCipher(d.key[:])
	if err != nil {
		panic(err)
	}
	var block [16]byte
	i := 0
	for i < len(out) {
		d.incV()
		blk.Encrypt(block[:], d.v[:])
		n := copy(out[i:], block[:])
		i += n
	}
	d.update(nil)
}

func mustHex(t *testing.T, s string) []byte {
	t.Helper()
	b, err := hex.DecodeString(strings.TrimSpace(s))
	if err != nil {
		t.Fatalf("hex decode: %v", err)
	}
	return b
}

func TestHQCOfficialV511KATs(t *testing.T) {
	cases := []struct {
		p     hqc.Parameters
		kLen  int
		rsp   string
		inter string
	}{
		{hqc.HQC1(), 16, "hqc-1_kat.rsp", "hqc-1_intermediates.txt"},
		{hqc.HQC3(), 24, "hqc-3_kat.rsp", "hqc-3_intermediates.txt"},
		{hqc.HQC5(), 32, "hqc-5_kat.rsp", "hqc-5_intermediates.txt"},
	}
	for _, tc := range cases {
		t.Run(tc.p.String(), func(t *testing.T) {
			raw, err := os.ReadFile(filepath.Join("testdata", tc.rsp))
			if err != nil {
				t.Fatalf("read %s: %v", tc.rsp, err)
			}
			var seed, wantPK, wantSK, wantCT, wantSS []byte
			checked := 0
			runOne := func() {
				if seed == nil {
					return
				}
				drbg := newNISTDRBG(seed)
				seedKEM := make([]byte, hqc.SeedSize)
				drbg.read(seedKEM)
				if !bytes.Equal(seedKEM, wantSK) {
					t.Fatalf("count %d DRBG seedKEM mismatch:\ngot:  %x\nwant: %x", checked, seedKEM, wantSK)
				}
				sk, err := hqc.NewPrivateKey(tc.p, seedKEM)
				if err != nil {
					t.Fatalf("count %d NewPrivateKey: %v", checked, err)
				}
				defer sk.Destroy()
				if !bytes.Equal(sk.PublicKey().Bytes(), wantPK) {
					t.Fatalf("count %d PK mismatch:\ngot:  %x...\nwant: %x...", checked, sk.PublicKey().Bytes()[:32], wantPK[:32])
				}
				encSeed := make([]byte, tc.kLen+hqc.SaltSize)
				drbg.read(encSeed[:tc.kLen])
				drbg.read(encSeed[tc.kLen:])
				ss, ct, err := sk.PublicKey().EncapsulateWithSeed(kemdet.Token{}, encSeed)
				if err != nil {
					t.Fatalf("count %d EncapsulateWithSeed: %v", checked, err)
				}
				if !bytes.Equal(ct, wantCT) {
					t.Fatalf("count %d CT mismatch:\ngot:  %x...\nwant: %x...", checked, ct[:32], wantCT[:32])
				}
				if !bytes.Equal(ss, wantSS) {
					t.Fatalf("count %d SS mismatch:\ngot:  %x\nwant: %x", checked, ss, wantSS)
				}
				ssDec, err := sk.Decapsulate(ct)
				if err != nil || !bytes.Equal(ssDec, wantSS) {
					t.Fatalf("count %d Decapsulate mismatch: err=%v ss=%x", checked, err, ssDec)
				}
				checked++
				seed, wantPK, wantSK, wantCT, wantSS = nil, nil, nil, nil, nil
			}
			for _, line := range strings.Split(string(raw), "\n") {
				line = strings.TrimSpace(line)
				switch {
				case strings.HasPrefix(line, "seed = "):
					runOne()
					seed = mustHex(t, strings.TrimPrefix(line, "seed = "))
				case strings.HasPrefix(line, "pk = "):
					wantPK = mustHex(t, strings.TrimPrefix(line, "pk = "))
				case strings.HasPrefix(line, "sk = "):
					wantSK = mustHex(t, strings.TrimPrefix(line, "sk = "))
				case strings.HasPrefix(line, "ct = "):
					wantCT = mustHex(t, strings.TrimPrefix(line, "ct = "))
				case strings.HasPrefix(line, "ss = "):
					wantSS = mustHex(t, strings.TrimPrefix(line, "ss = "))
				}
			}
			runOne()
			if checked < 3 {
				t.Fatalf("expected >= 3 KATs in %s, checked %d", tc.rsp, checked)
			}
		})
	}
}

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
	defer sk2.Destroy()

	checkHQCEncapDecap(t, pk2, sk2, ctLen)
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
	var zeroPK hqc.PublicKey
	var nilPK *hqc.PublicKey
	if err := zeroPK.EncapsulateTo(make([]byte, 32), make([]byte, 4433)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroPK.EncapsulateTo err = %v, want ErrInvalidKey", err)
	}
	if err := nilPK.EncapsulateTo(make([]byte, 32), make([]byte, 4433)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nilPK.EncapsulateTo err = %v, want ErrInvalidKey", err)
	}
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
	for range 4 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			_, _ = sk.Decapsulate(ct)
		}()
	}
	wg.Add(1)
	go func() {
		defer wg.Done()
		sk.Destroy()
	}()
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
	sum := sha256.Sum256(raw)
	got := hex.EncodeToString(sum[:])
	metaRaw, err := os.ReadFile("META.yml")
	if err != nil {
		t.Fatalf("read META.yml: %v", err)
	}
	var want string
	for _, line := range strings.Split(string(metaRaw), "\n") {
		if after, ok := strings.CutPrefix(strings.TrimSpace(line), "testvectors-sha256:"); ok {
			want = strings.TrimSpace(after)
			break
		}
	}
	if got != want {
		t.Fatalf("META.yml digest mismatch:\ngot:  %s\nwant: %s", got, want)
	}
}
