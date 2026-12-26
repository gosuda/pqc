package openssh_test

import (
	"bytes"
	"crypto"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/kem/kemtest"
	"gosuda.org/pqc/conservative/kem/openssh"
)

func TestOpenSSHSNTRUP761X25519RoundTripAndLowOrderReject(t *testing.T) {
	sk, err := openssh.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()

	pk, err := openssh.NewPublicKey(sk.PublicKey().Bytes())
	if err != nil || !pk.Equal(sk.PublicKey()) {
		t.Fatalf("NewPublicKey failed: %v", err)
	}
	ss1, ct := pk.Encapsulate()
	if len(ss1) != openssh.SharedKeySize || len(ct) != openssh.CiphertextSize {
		t.Fatalf("len mismatch: ss=%d ct=%d", len(ss1), len(ct))
	}
	ss2, err := sk.Decapsulate(ct)
	if err != nil {
		t.Fatalf("Decapsulate: %v", err)
	}
	if !bytes.Equal(ss1, ss2) {
		t.Fatal("shared secret mismatch")
	}
	// All-zero X25519 low-order ciphertext point must be rejected per OpenSSH / RFC 7748.
	badCT := append([]byte(nil), ct...)
	clear(badCT[len(badCT)-32:])
	if _, err := sk.Decapsulate(badCT); !errors.Is(err, pqc.ErrInvalidCiphertext) {
		t.Fatalf("all-zero X25519 ct err = %v, want ErrInvalidCiphertext", err)
	}
	checkOpenSSHLowOrderX25519PKs(t, sk)
}

func checkOpenSSHLowOrderX25519PKs(t *testing.T, sk *openssh.PrivateKey) {
	t.Helper()
	// Low-order X25519 public keys (all-zero and order-8 points) must be rejected at parse time so Encapsulate never panics.
	lowOrderX25 := [][32]byte{
		{},
		{1},
		{0xe0, 0xeb, 0x7a, 0x7c, 0x3b, 0x41, 0xb8, 0xae, 0x16, 0x56, 0xe3, 0xfa, 0xf1, 0x9f, 0xc4, 0x6a, 0xda, 0x09, 0x8d, 0xeb, 0x9c, 0x32, 0xb1, 0xfd, 0x86, 0x62, 0x05, 0x16, 0x5f, 0x49, 0xb8, 0x00},
	}
	for i, pt := range lowOrderX25 {
		badPK := sk.PublicKey().Bytes()
		copy(badPK[len(badPK)-32:], pt[:])
		if _, err := openssh.NewPublicKey(badPK); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("low-order X25519 pk #%d err = %v, want ErrInvalidKey", i, err)
		}
	}
}

func TestOpenSSHMetaDigest(t *testing.T) {
	got, err := kemtest.ComputeKEMTestVectorsSHA256("sntrup761x25519-sha512", func(seed []byte) (crypto.Decapsulator, error) {
		return openssh.NewPrivateKey(seed)
	}, openssh.SeedSize, openssh.EncapsSeedSize)
	if err != nil {
		t.Fatalf("ComputeKEMTestVectorsSHA256: %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got); err != nil {
		t.Fatal(err)
	}
}
