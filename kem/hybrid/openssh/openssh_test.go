package openssh_test

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/hybrid/openssh"
)

func TestOpenSSHSNTRUP761X25519RoundTripAndLowOrderReject(t *testing.T) {
	sk, err := openssh.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()

	seed, err := sk.ExportSeed()
	if err != nil {
		t.Fatalf("ExportSeed: %v", err)
	}
	sk2, err := openssh.ImportSeed(seed)
	if err != nil || !sk2.Equal(sk) {
		t.Fatalf("ImportSeed failed: %v", err)
	}
	defer sk2.Destroy()

	raw, err := sk.PublicKey().ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	pk, err := openssh.ImportPublicKey(raw)
	if err != nil || !pk.Equal(sk.PublicKey()) {
		t.Fatalf("ImportPublicKey failed: %v", err)
	}
	checkOpenSSHEncapDecap(t, pk, sk)
	checkOpenSSHLowOrderX25519PKs(t, sk)
}

func checkOpenSSHEncapDecap(t *testing.T, pk *openssh.PublicKey, sk *openssh.PrivateKey) {
	t.Helper()
	overlap := make([]byte, openssh.CiphertextSize)
	if err := pk.EncapsulateTo(overlap[:openssh.SharedKeySize], overlap); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("EncapsulateTo overlap err = %v, want ErrInvalidInput", err)
	}
	ss1, ct, err := pk.Encapsulate()
	if err != nil {
		t.Fatal(err)
	}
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
	badCT := append([]byte(nil), ct...)
	clear(badCT[len(badCT)-32:])
	if _, err := sk.Decapsulate(badCT); !errors.Is(err, pqc.ErrInvalidCiphertext) {
		t.Fatalf("all-zero X25519 ct err = %v, want ErrInvalidCiphertext", err)
	}
}

func checkOpenSSHLowOrderX25519PKs(t *testing.T, sk *openssh.PrivateKey) {
	t.Helper()
	lowOrderX25 := [][32]byte{
		{},
		{1},
		{0xe0, 0xeb, 0x7a, 0x7c, 0x3b, 0x41, 0xb8, 0xae, 0x16, 0x56, 0xe3, 0xfa, 0xf1, 0x9f, 0xc4, 0x6a, 0xda, 0x09, 0x8d, 0xeb, 0x9c, 0x32, 0xb1, 0xfd, 0x86, 0x62, 0x05, 0x16, 0x5f, 0x49, 0xb8, 0x00},
	}
	for i, pt := range lowOrderX25 {
		badPK, err := sk.PublicKey().ExportRaw()
		if err != nil {
			t.Fatal(err)
		}
		copy(badPK[len(badPK)-32:], pt[:])
		if _, err := openssh.ImportPublicKey(badPK); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("low-order X25519 pk #%d err = %v, want ErrInvalidKey", i, err)
		}
	}
}

func TestFIPS140OnlyContract(t *testing.T) {
	if !fips140.Enforced() {
		t.Skip("requires GODEBUG=fips140=only")
	}
	checkFIPS140OnlyOpenSSHConstructors(t)
	checkFIPS140OnlyOpenSSHInvalidKeys(t)
}

func checkFIPS140OnlyOpenSSHConstructors(t *testing.T) {
	t.Helper()
	if sk, err := openssh.GenerateKey(); sk != nil || !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("GenerateKey: err = %v, want ErrUnsupportedSuite and no key", err)
	}
	for _, seed := range [][]byte{nil, make([]byte, openssh.SeedSize)} {
		if sk, err := openssh.ImportSeed(seed); sk != nil || !errors.Is(err, pqc.ErrUnsupportedSuite) {
			t.Errorf("ImportSeed(%d bytes): err = %v, want ErrUnsupportedSuite and no key", len(seed), err)
		}
	}
	for _, raw := range [][]byte{nil, make([]byte, openssh.PublicKeySize)} {
		if pk, err := openssh.ImportPublicKey(raw); pk != nil || !errors.Is(err, pqc.ErrUnsupportedSuite) {
			t.Errorf("ImportPublicKey(%d bytes): err = %v, want ErrUnsupportedSuite and no key", len(raw), err)
		}
	}
}

func checkFIPS140OnlyOpenSSHInvalidKeys(t *testing.T) {
	t.Helper()
	var ss [openssh.SharedKeySize]byte
	var ct [openssh.CiphertextSize]byte
	for _, pk := range []*openssh.PublicKey{nil, {}} {
		if err := pk.EncapsulateTo(ss[:], ct[:]); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Errorf("EncapsulateTo (nil key: %t): err = %v, want ErrInvalidKey", pk == nil, err)
		}
	}
	for _, sk := range []*openssh.PrivateKey{nil, {}} {
		if err := sk.DecapsulateTo(ss[:], ct[:]); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Errorf("DecapsulateTo (nil key: %t): err = %v, want ErrInvalidKey", sk == nil, err)
		}
	}
}

func TestZeroValueAndNilSafety(t *testing.T) {
	var zeroPK openssh.PublicKey
	var nilPK *openssh.PublicKey
	if err := zeroPK.EncapsulateTo(make([]byte, openssh.SharedKeySize), make([]byte, openssh.CiphertextSize)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroPK.EncapsulateTo err = %v", err)
	}
	if err := nilPK.EncapsulateTo(make([]byte, openssh.SharedKeySize), make([]byte, openssh.CiphertextSize)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nilPK.EncapsulateTo err = %v", err)
	}
	var zeroSK openssh.PrivateKey
	var nilSK *openssh.PrivateKey
	if _, err := zeroSK.ExportSeed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroSK.ExportSeed err = %v", err)
	}
	if _, err := nilSK.ExportSeed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nilSK.ExportSeed err = %v", err)
	}
	if _, err := zeroSK.Decapsulate(make([]byte, openssh.CiphertextSize)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroSK.Decapsulate err = %v", err)
	}
	zeroSK.Destroy()
	nilSK.Destroy()
}
