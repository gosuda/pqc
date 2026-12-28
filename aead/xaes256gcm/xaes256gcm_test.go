package xaes256gcm

import (
	"bytes"
	"crypto/sha3"
	"encoding/hex"
	"errors"
	"sync"
	"testing"

	"gosuda.org/pqc"
)

func mustHex(t *testing.T, s string) []byte {
	t.Helper()
	b, err := hex.DecodeString(s)
	if err != nil {
		t.Fatalf("bad hex %q: %v", s, err)
	}
	return b
}

// TestC2SPVectors verifies the official C2SP XAES-256-GCM test vectors covering
// both MSB(L) = 0 and MSB(L) = 1 CMAC subkey derivation paths.
func TestC2SPVectors(t *testing.T) {
	vectors := []struct {
		name  string
		key   string
		nonce string
		pt    string
		aad   string
		want  string
	}{
		{
			name:  "msb_zero_empty_aad",
			key:   "0101010101010101010101010101010101010101010101010101010101010101",
			nonce: "4142434445464748494a4b4c4d4e4f505152535455565758", // "ABCDEFGHIJKLMNOPQRSTUVWX"
			pt:    "584145532d3235362d47434d",                         // "XAES-256-GCM"
			aad:   "",
			want:  "ce546ef63c9cc60765923609b33a9a1974e96e52daf2fcf7075e2271",
		},
		{
			name:  "msb_one_with_aad",
			key:   "0303030303030303030303030303030303030303030303030303030303030303",
			nonce: "4142434445464748494a4b4c4d4e4f505152535455565758", // "ABCDEFGHIJKLMNOPQRSTUVWX"
			pt:    "584145532d3235362d47434d",                         // "XAES-256-GCM"
			aad:   "633273702e6f72672f584145532d3235362d47434d",       // "c2sp.org/XAES-256-GCM"
			want:  "986ec1832593df5443a179437fd083bf3fdb41abd740a21f71eb769d",
		},
	}

	for _, tc := range vectors {
		t.Run(tc.name, func(t *testing.T) {
			key := mustHex(t, tc.key)
			nonce := mustHex(t, tc.nonce)
			pt := mustHex(t, tc.pt)
			aad := mustHex(t, tc.aad)
			want := mustHex(t, tc.want)

			a, err := New(key)
			if err != nil {
				t.Fatalf("New: %v", err)
			}
			defer a.Destroy()

			got := a.Seal(nil, nonce, pt, aad)
			if !bytes.Equal(got, want) {
				t.Fatalf("Seal mismatch:\n got  %x\n want %x", got, want)
			}
			dec, err := a.Open(nil, nonce, got, aad)
			if err != nil {
				t.Fatalf("Open: %v", err)
			}
			if !bytes.Equal(dec, pt) {
				t.Fatalf("Open plaintext mismatch: got %x want %x", dec, pt)
			}
		})
	}
}

// TestC2SPAccumulated10000 verifies the official C2SP 10,000-iteration SHAKE128
// accumulated randomized test vector (e6b9edf2df6cec60c8cbd864e2211b597fb69a529160cd040d56c0c210081939).
func TestC2SPAccumulated10000(t *testing.T) {
	const wantHex = "e6b9edf2df6cec60c8cbd864e2211b597fb69a529160cd040d56c0c210081939"
	s := sha3.NewSHAKE128()
	d := sha3.NewSHAKE128()

	var key [KeySize]byte
	var nonce [NonceSize]byte
	var lenByte [1]byte

	for i := range 10_000 {
		_, _ = s.Read(key[:])
		_, _ = s.Read(nonce[:])
		_, _ = s.Read(lenByte[:])
		pt := make([]byte, lenByte[0])
		_, _ = s.Read(pt)
		_, _ = s.Read(lenByte[:])
		aad := make([]byte, lenByte[0])
		_, _ = s.Read(aad)

		a, err := New(key[:])
		if err != nil {
			t.Fatalf("iter %d New: %v", i, err)
		}
		ct := a.Seal(nil, nonce[:], pt, aad)
		dec, err := a.Open(nil, nonce[:], ct, aad)
		a.Destroy()
		if err != nil {
			t.Fatalf("iter %d Open: %v", i, err)
		}
		if !bytes.Equal(dec, pt) {
			t.Fatalf("iter %d plaintext mismatch", i)
		}
		_, _ = d.Write(ct)
	}

	var got [32]byte
	_, _ = d.Read(got[:])
	if gotHex := hex.EncodeToString(got[:]); gotHex != wantHex {
		t.Fatalf("accumulated 10,000 hash mismatch:\n got  %s\n want %s", gotHex, wantHex)
	}
}

func TestSecurityMetadata(t *testing.T) {
	wantRaw := pqc.Security{
		Category:      pqc.Category5,
		IND:           pqc.INDCCA3,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: 256,
		SymmetricBits: 256,
		CommitBits:    0,
		ConstantTime:  true,
		FIPS:          pqc.FIPSDelegated,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionSymmetric,
		Attrs:         pqc.AttrINTCTXT | pqc.AttrINDDollar,
	}
	if Security() != wantRaw || !Security().IsFIPS() {
		t.Fatalf("Security() = %+v, want %+v", Security(), wantRaw)
	}

	wantCTX := wantRaw
	wantCTX.CommitBits = 128
	wantCTX.Attrs |= pqc.AttrCMT4
	if SecurityCTX() != wantCTX || !SecurityCTX().IsFIPS() {
		t.Fatalf("SecurityCTX() = %+v, want %+v", SecurityCTX(), wantCTX)
	}
}

func assertCTXNoRUPTamper(t *testing.T, a pqc.AEAD, nonce, ct, aad []byte, ptLen int) { //nolint:complexity // test helper verifying No-RUP across tag and body flips
	t.Helper()
	for _, idx := range []int{0, ptLen, ptLen + TagSize - 1, ptLen + TagSize, len(ct) - 1} {
		bad := append([]byte(nil), ct...)
		bad[idx] ^= 0x01
		outBuf := make([]byte, 2, 2+ptLen+16)
		outBuf[0], outBuf[1] = 0xAA, 0xBB
		if _, err := a.Open(outBuf, nonce, bad, aad); !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("flip idx %d err = %v, want ErrOpenFailed", idx, err)
		}
		for i, b := range outBuf[2 : 2+ptLen] {
			if b != 0 {
				t.Fatalf("flip idx %d leaked byte %#x at %d", idx, b, i)
			}
		}
	}
}

func assertCTXCommitment(t *testing.T, a pqc.AEAD, key, nonce, ct, aad []byte) { //nolint:complexity // test helper verifying key, nonce, and AAD commitment
	t.Helper()
	key2 := append([]byte(nil), key...)
	key2[31] ^= 0x01
	a2, err := NewCTX(key2)
	if err != nil {
		t.Fatalf("NewCTX key2: %v", err)
	}
	defer a2.Destroy()
	if _, err := a2.Open(nil, nonce, ct, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong key err = %v, want ErrOpenFailed", err)
	}
	badNonce := append([]byte(nil), nonce...)
	badNonce[0] ^= 0x01
	if _, err := a.Open(nil, badNonce, ct, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong nonce err = %v, want ErrOpenFailed", err)
	}
	badAAD := append([]byte(nil), aad...)
	badAAD[0] ^= 0x01
	if _, err := a.Open(nil, nonce, ct, badAAD); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong aad err = %v, want ErrOpenFailed", err)
	}
}

func TestInvalidKeyLengths(t *testing.T) {
	if _, err := New(make([]byte, KeySize-1)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("New short key err = %v, want ErrInvalidKey", err)
	}
	if _, err := NewCTX(make([]byte, KeySize-1)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("NewCTX short key err = %v, want ErrInvalidKey", err)
	}
}

func assertCTXMetadata(t *testing.T, a pqc.AEAD) {
	t.Helper()
	if a.NonceSize() != NonceSize || a.Overhead() != CTXTagSize || a.Security() != SecurityCTX() {
		t.Fatalf("unexpected CTX metadata: nonce=%d overhead=%d sec=%+v", a.NonceSize(), a.Overhead(), a.Security())
	}
}

func TestNewCTXRoundTripCommitmentAndNoRUP(t *testing.T) {
	key := bytes.Repeat([]byte{0x5A}, KeySize)
	nonce := bytes.Repeat([]byte{0xA5}, NonceSize)
	pt := []byte("xaes-256-gcm-ctx-payload")
	aad := []byte("xaes-aad")

	a, err := NewCTX(key)
	if err != nil {
		t.Fatalf("NewCTX: %v", err)
	}
	defer a.Destroy()
	assertCTXMetadata(t, a)

	ct := a.Seal(nil, nonce, pt, aad)
	if len(ct) != len(pt)+CTXTagSize {
		t.Fatalf("CTX ct len = %d, want %d", len(ct), len(pt)+CTXTagSize)
	}
	got, err := a.Open(nil, nonce, ct, aad)
	if err != nil || !bytes.Equal(got, pt) {
		t.Fatalf("CTX Open failed: %v", err)
	}

	assertCTXNoRUPTamper(t, a, nonce, ct, aad, len(pt))
	assertCTXCommitment(t, a, key, nonce, ct, aad)
}

type destroyTestCase struct {
	nonce []byte
	pt    []byte
	ct    []byte
	aad   []byte
}

func assertDestroyBehavior(t *testing.T, a pqc.AEAD, tc destroyTestCase) {
	t.Helper()
	var wg sync.WaitGroup
	wg.Go(func() { _, _ = a.Open(nil, tc.nonce, tc.ct, tc.aad) })
	wg.Go(func() { _, _ = a.Open(nil, tc.nonce, tc.ct, tc.aad) })
	wg.Go(func() { a.Destroy(); a.Destroy() })
	wg.Wait()

	if _, err := a.Open(nil, tc.nonce, tc.ct, tc.aad); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("post-Destroy Open err = %v, want ErrKeyDestroyed", err)
	}
	defer func() {
		if recover() == nil {
			t.Fatal("post-Destroy Seal did not panic")
		}
	}()
	_ = a.Seal(nil, tc.nonce, tc.pt, tc.aad)
}

func assertRawEdgeRejections(t *testing.T, a pqc.AEAD, nonce, ct, aad []byte) { //nolint:complexity // test helper covering edge input rejections
	t.Helper()
	if _, err := a.Open(nil, nonce[:NonceSize-1], ct, aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("short nonce Open err = %v", err)
	}
	if _, err := a.Open(nil, nonce, ct[:TagSize-1], aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("short ct Open err = %v", err)
	}
	buf := make([]byte, 128)
	copy(buf[:len(ct)], ct)
	if _, err := a.Open(buf[1:1], nonce, buf[:len(ct)], aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("overlap Open err = %v", err)
	}
	var nilX *xaesCipher
	nilX.Destroy()
	if _, err := nilX.Open(nil, nonce, ct, aad); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nil receiver Open err = %v", err)
	}
}

func TestDestroyConcurrencyAndEdgeCases(t *testing.T) {
	key := bytes.Repeat([]byte{0x19}, KeySize)
	nonce := bytes.Repeat([]byte{0x28}, NonceSize)
	pt := []byte("destroy-race-payload")
	aad := []byte("aad")

	a, err := New(key)
	if err != nil {
		t.Fatalf("New: %v", err)
	}
	if a.NonceSize() != NonceSize || a.Overhead() != TagSize || a.Security() != Security() {
		t.Fatal("unexpected raw metadata")
	}
	ct := a.Seal(nil, nonce, pt, aad)
	assertRawEdgeRejections(t, a, nonce, ct, aad)
	assertDestroyBehavior(t, a, destroyTestCase{nonce: nonce, pt: pt, ct: ct, aad: aad})

	aCTX, err := NewCTX(key)
	if err != nil {
		t.Fatalf("NewCTX: %v", err)
	}
	ctCTX := aCTX.Seal(nil, nonce, pt, aad)
	assertDestroyBehavior(t, aCTX, destroyTestCase{nonce: nonce, pt: pt, ct: ctCTX, aad: aad})
}
