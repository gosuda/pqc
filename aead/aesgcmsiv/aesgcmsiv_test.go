package aesgcmsiv

import (
	"bytes"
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

func TestAES256GCMSIVRegressionVectors(t *testing.T) {
	// These preexisting cases are not part of RFC 8452 Appendix C.
	for _, tc := range [...]rfc8452Vector{
		{
			ID:    "aad12_pt20",
			Key:   "0100000000000000000000000000000000000000000000000000000000000000",
			Nonce: "030000000000000000000000",
			AAD:   "010000000000000000000000",
			PT:    "0200000000000000000000000000000003000000",
			CT:    "8932854141f6bbe652fddeee7d3f2f0995be8d637ab44c86af13b3cd505d7db19160ac03",
		},
		{
			ID:    "aad16_pt48",
			Key:   "e66021d5eb8e4f4066d4adb9c33560e4f4645a3e60903923a6f3339e8c308046",
			Nonce: "a27c8c8971a0e81e3f35b009",
			AAD:   "e25614e3a78079e8d294898037939673",
			PT:    "010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000",
			CT:    "cbda9ef3ad4b3a9daa88ea19988000088e62598b7cb0c66734f3f3ab13b8e49886e8e5f2dc59764831575c93cd60f4f7f2bb5bb8877107698efa9623079c1b8b",
		},
	} {
		t.Run(tc.ID, func(t *testing.T) { checkAES256Vector(t, tc) })
	}
}

func assertGCMSIVMetadata(t *testing.T, a pqc.AEAD) {
	t.Helper()
	if a.NonceSize() != NonceSize || a.Overhead() != TagSize {
		t.Fatalf("unexpected AEAD sizes: %d / %d", a.NonceSize(), a.Overhead())
	}
	if a.Security() != Security() || !a.Security().Has(pqc.AttrMRAE) || a.Security().Has(pqc.AttrCMT4) {
		t.Fatalf("unexpected Security: %+v", a.Security())
	}
	if !SecurityCTX().Has(pqc.AttrMRAE|pqc.AttrCMT4) || SecurityCTX().CommitBits != 128 {
		t.Fatalf("unexpected SecurityCTX: %+v", SecurityCTX())
	}
}

type gcmsivDestroyCase struct {
	nonce []byte
	pt    []byte
	ct    []byte
	aad   []byte
}

func assertGCMSIVDestroyBehavior(t *testing.T, a pqc.AEAD, tc gcmsivDestroyCase) {
	t.Helper()
	var wg sync.WaitGroup
	wg.Go(func() { _, _ = a.Open(nil, tc.nonce, tc.ct, tc.aad) })
	wg.Go(func() { a.Destroy(); a.Destroy() })
	wg.Wait()

	if _, err := a.Open(nil, tc.nonce, tc.ct, tc.aad); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Open err = %v, want ErrKeyDestroyed", err)
	}
	defer func() {
		if recover() == nil {
			t.Fatal("destroyed Seal did not panic")
		}
	}()
	_ = a.Seal(nil, tc.nonce, tc.pt, tc.aad)
}

func TestOverlapAndPublicAEAD(t *testing.T) {
	if _, err := New(make([]byte, KeySize-1)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("New short key err = %v, want ErrInvalidKey", err)
	}
	var key [KeySize]byte
	var nonce [NonceSize]byte
	for i := range key {
		key[i] = byte(i + 1)
	}
	for i := range nonce {
		nonce[i] = byte(i + 5)
	}
	c := NewCipher(&key)
	defer c.Clear()

	buf := make([]byte, 128)
	if _, err := c.Seal(buf[1:1], &nonce, buf[:32], nil); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("inexact overlap Seal err = %v, want ErrInvalidInput", err)
	}

	a, err := New(key[:])
	if err != nil {
		t.Fatalf("New: %v", err)
	}
	assertGCMSIVMetadata(t, a)

	pt := []byte("aes-gcm-siv-public-aead")
	aad := []byte("aad")
	ct := a.Seal(nil, nonce[:], pt, aad)
	if got, err := a.Open(nil, nonce[:], ct, aad); err != nil || !bytes.Equal(got, pt) {
		t.Fatalf("Open failed: %v", err)
	}
	if _, err := a.Open(nil, nonce[:NonceSize-1], ct, aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("bad nonce Open err = %v, want ErrInvalidInput", err)
	}
	assertGCMSIVDestroyBehavior(t, a, gcmsivDestroyCase{nonce: nonce[:], pt: pt, ct: ct, aad: aad})
}

func assertGCMSIVCipherOpsErr(t *testing.T, label string, c *Cipher, want error) {
	t.Helper()
	var nonce [NonceSize]byte
	pt := []byte("state-check")
	aad := []byte("aad")
	ct := make([]byte, len(pt)+TagSize)
	if _, err := c.Seal(nil, &nonce, pt, aad); !errors.Is(err, want) {
		t.Fatalf("%s Seal err = %v, want %v", label, err, want)
	}
	if _, err := c.Open(nil, &nonce, ct, aad); !errors.Is(err, want) {
		t.Fatalf("%s Open err = %v, want %v", label, err, want)
	}
}

func TestCipherLifecycleAndZeroKey(t *testing.T) {
	var nilCipher *Cipher
	nilCipher.Clear()
	assertGCMSIVCipherOpsErr(t, "nil", nilCipher, pqc.ErrInvalidKey)

	var zeroCipher Cipher
	assertGCMSIVCipherOpsErr(t, "zero-value", &zeroCipher, pqc.ErrInvalidKey)

	nilKeyCipher := NewCipher(nil)
	assertGCMSIVCipherOpsErr(t, "NewCipher(nil)", &nilKeyCipher, pqc.ErrInvalidKey)

	badState := Cipher{state: 99}
	assertGCMSIVCipherOpsErr(t, "invalid-state", &badState, pqc.ErrInvalidKey)

	// Legitimate all-zero KAT key via NewCipher(&zeroKey) must succeed.
	var zeroKey [KeySize]byte
	var nonce [NonceSize]byte
	c := NewCipher(&zeroKey)
	pt := []byte("all-zero-kat-key")
	aad := []byte("aad")
	ct, err := c.Seal(nil, &nonce, pt, aad)
	if err != nil {
		t.Fatalf("all-zero key Seal: %v", err)
	}
	if got, err := c.Open(nil, &nonce, ct, aad); err != nil || !bytes.Equal(got, pt) {
		t.Fatalf("all-zero key Open: %v", err)
	}

	c.Clear()
	c.Clear()
	assertGCMSIVCipherOpsErr(t, "post-Clear", &c, pqc.ErrKeyDestroyed)
}

func TestDstNonceAndAADOverlapRejected(t *testing.T) {
	var key [KeySize]byte
	key[0] = 0x55
	c := NewCipher(&key)
	defer c.Clear()

	var buf [128]byte
	nonce := (*[NonceSize]byte)(buf[:NonceSize])
	nonce[0] = 0x09
	aad := buf[48:64]
	aad[0] = 0x22
	pt := []byte("overlap-check-payload")

	// Seal: dst overlaps nonce or aad (including empty plaintext tag overlap).
	if _, err := c.Seal(buf[:0], nonce, pt, []byte("ok")); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Seal dst/nonce overlap err = %v, want ErrInvalidInput", err)
	}
	if _, err := c.Seal(buf[:0], nonce, nil, []byte("ok")); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Seal empty-pt dst/nonce overlap err = %v, want ErrInvalidInput", err)
	}
	if _, err := c.Seal(buf[44:44], nonce, pt, aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Seal dst/aad overlap err = %v, want ErrInvalidInput", err)
	}
	if _, err := c.Seal(buf[44:44], nonce, nil, aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Seal empty-pt dst/aad overlap err = %v, want ErrInvalidInput", err)
	}

	// Open: dst overlaps nonce or aad.
	ct, err := c.Seal(nil, nonce, pt, aad)
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	if _, err := c.Open(buf[:0], nonce, ct, aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Open dst/nonce overlap err = %v, want ErrInvalidInput", err)
	}
	if _, err := c.Open(buf[44:44], nonce, ct, aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Open dst/aad overlap err = %v, want ErrInvalidInput", err)
	}
}

func TestCounterLE32Wraparound(t *testing.T) {
	var ctr [16]byte
	ctr[0], ctr[1], ctr[2], ctr[3] = 0xFF, 0xFF, 0xFF, 0xFF
	ctr[4] = 0x42
	ctr[15] = 0x80
	incCounterLE32(&ctr)
	if ctr[0] != 0 || ctr[1] != 0 || ctr[2] != 0 || ctr[3] != 0 {
		t.Fatalf("expected 32-bit LE wraparound to 0, got %x", ctr[:4])
	}
	if ctr[4] != 0x42 || ctr[15] != 0x80 {
		t.Fatalf("counter wrap corrupted upper bytes: %x", ctr[4:])
	}
}

func assertGCMSIVCTXNoRUP(t *testing.T, a pqc.AEAD, tc gcmsivDestroyCase) {
	t.Helper()
	ptLen := len(tc.pt)
	for _, idx := range []int{0, ptLen, ptLen + TagSize - 1, ptLen + TagSize, len(tc.ct) - 1} {
		tampered := append([]byte(nil), tc.ct...)
		tampered[idx] ^= 0x01
		outBuf := make([]byte, 2, 2+ptLen+16)
		outBuf[0], outBuf[1] = 0xAA, 0xBB
		if _, err := a.Open(outBuf, tc.nonce, tampered, tc.aad); !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("tampered idx %d err = %v, want ErrOpenFailed", idx, err)
		}
		for i, b := range outBuf[2 : 2+ptLen] {
			if b != 0 {
				t.Fatalf("tampered idx %d leaked byte %#x at %d", idx, b, i)
			}
		}
	}
}

func assertGCMSIVCTXCommitment(t *testing.T, a pqc.AEAD, key *[KeySize]byte, tc gcmsivDestroyCase) {
	t.Helper()
	key2 := *key
	key2[0] ^= 0x01
	a2, err := NewCTX(key2[:])
	if err != nil {
		t.Fatalf("NewCTX key2: %v", err)
	}
	defer a2.Destroy()
	if _, err := a2.Open(nil, tc.nonce, tc.ct, tc.aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong key err = %v, want ErrOpenFailed", err)
	}
	badNonce := append([]byte(nil), tc.nonce...)
	badNonce[0] ^= 0x01
	if _, err := a.Open(nil, badNonce, tc.ct, tc.aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong nonce err = %v, want ErrOpenFailed", err)
	}
	badAAD := append([]byte(nil), tc.aad...)
	badAAD[0] ^= 0x01
	if _, err := a.Open(nil, tc.nonce, tc.ct, badAAD); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong aad err = %v, want ErrOpenFailed", err)
	}
}

func assertGCMSIVCTXMetadataAndRoundTrip(t *testing.T, a pqc.AEAD, nonce, pt, aad []byte) []byte { //nolint:complexity // test helper verifying CTX metadata and deterministic round-trip
	t.Helper()
	if a.NonceSize() != NonceSize || a.Overhead() != CTXTagSize || a.Security() != SecurityCTX() {
		t.Fatalf("unexpected CTX metadata: nonce=%d overhead=%d sec=%+v", a.NonceSize(), a.Overhead(), a.Security())
	}
	ct := a.Seal(nil, nonce, pt, aad)
	if len(ct) != len(pt)+CTXTagSize {
		t.Fatalf("CTX ciphertext len = %d, want %d", len(ct), len(pt)+CTXTagSize)
	}
	if ct2 := a.Seal(nil, nonce, pt, aad); !bytes.Equal(ct, ct2) {
		t.Fatal("AES-GCM-SIV CTX Seal is not deterministic")
	}
	if got, err := a.Open(nil, nonce, ct, aad); err != nil || !bytes.Equal(got, pt) {
		t.Fatalf("CTX Open failed: %v", err)
	}
	return ct
}

func TestNewCTXRoundTripCommitmentNoRUPAndDestroy(t *testing.T) {
	if _, err := NewCTX(make([]byte, KeySize-1)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("NewCTX short key err = %v, want ErrInvalidKey", err)
	}

	var key [KeySize]byte
	var nonce [NonceSize]byte
	for i := range key {
		key[i] = byte(i + 0x10)
	}
	for i := range nonce {
		nonce[i] = byte(i + 0x20)
	}

	a, err := NewCTX(key[:])
	if err != nil {
		t.Fatalf("NewCTX: %v", err)
	}
	pt := []byte("aes-gcm-siv-ctx-committed-payload")
	aad := []byte("aes-gcm-siv-ctx-aad")
	ct := assertGCMSIVCTXMetadataAndRoundTrip(t, a, nonce[:], pt, aad)

	tc := gcmsivDestroyCase{nonce: nonce[:], pt: pt, ct: ct, aad: aad}
	assertGCMSIVCTXNoRUP(t, a, tc)
	assertGCMSIVCTXCommitment(t, a, &key, tc)
	assertGCMSIVDestroyBehavior(t, a, tc)
}
