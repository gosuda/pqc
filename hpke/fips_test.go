package hpke

import (
	"bytes"
	"crypto"
	"crypto/fips140"
	stdmlkem "crypto/mlkem"
	"errors"
	"fmt"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/mlkem"
)

func TestFIPS140OnlyContract(t *testing.T) {
	if !fips140.Enforced() {
		t.Skip("requires GODEBUG=fips140=only")
	}
	t.Run("suites", testFIPS140OnlySuites)
	t.Run("XWing", testFIPS140OnlyXWing)
	t.Run("MLKEM512", testFIPS140OnlyMLKEM512)
	t.Run("invalid-curve-point", testFIPS140OnlyInvalidCurvePoint)
	t.Run("recipient-precedence", testHPKERecipientErrorPrecedence)
}

func TestFIPS140OnNativeExtensions(t *testing.T) {
	if !fips140.Enabled() || fips140.Enforced() {
		t.Skip("requires GODEBUG=fips140=on")
	}
	for _, k := range []KEM{MLKEM512(), XWing()} {
		t.Run(k.Name(), func(t *testing.T) {
			sk := generateFIPSContractKey(t, k)
			psk := PSK{Key: bytes.Repeat([]byte{0x31}, 32), ID: []byte("native PSK")}
			defer psk.Destroy()
			verifyPSKRoundTrip(t, sk, HKDFSHA256(), psk)
		})
	}
}

func TestHPKERecipientErrorPrecedence(t *testing.T) {
	testHPKERecipientErrorPrecedence(t)
}

func newFIPSContractPrivateKEM(t *testing.T) KEM {
	t.Helper()
	kem, err := NewPrivateKEM(privateMLKEMDescriptor(0xFF00, pqc.Security{}))
	if err != nil {
		t.Fatal(err)
	}
	return kem
}

func privateMLKEMDescriptor(id uint16, sec pqc.Security) KEMDesc {
	return KEMDesc{
		ID: id, Name: "private ML-KEM-768", Security: sec,
		PublicKeySize: stdmlkem.EncapsulationKeySize768, PrivateKeySize: stdmlkem.SeedSize,
		EncSize: stdmlkem.CiphertextSize768, SharedSecretSize: stdmlkem.SharedKeySize,
		GenerateKey:   func() (crypto.Decapsulator, error) { return stdmlkem.GenerateKey768() },
		NewPrivateKey: func(b []byte) (crypto.Decapsulator, error) { return stdmlkem.NewDecapsulationKey768(b) },
		NewPublicKey:  func(b []byte) (crypto.Encapsulator, error) { return stdmlkem.NewEncapsulationKey768(b) },
	}
}

func testFIPS140OnlySuites(t *testing.T) {
	kems := []struct {
		kem       KEM
		delegated bool
	}{
		{MLKEM768(), true},
		{MLKEM1024(), true},
		{MLKEM768P256(), true},
		{MLKEM1024P384(), true},
		{newFIPSContractPrivateKEM(t), false},
	}
	kdfs := []struct {
		kdf       KDF
		delegated bool
	}{
		{HKDFSHA256(), true},
		{HKDFSHA384(), true},
		{HKDFSHA512(), true},
		{SHAKE128(), true},
		{SHAKE256(), true},
		{TurboSHAKE128(), false},
		{TurboSHAKE256(), false},
	}
	for _, kem := range kems {
		sk := generateFIPSContractKey(t, kem.kem)
		for _, kdf := range kdfs {
			for _, aead := range []AEAD{AES128GCM(), AES256GCM(), ChaCha20Poly1305(), ExportOnly()} {
				name := fmt.Sprintf("%s/%04x/%04x", kem.kem.Name(), kdf.kdf.ID(), aead.ID())
				t.Run(name, func(t *testing.T) {
					delegated := kem.delegated && kdf.delegated && aead != ChaCha20Poly1305()
					t.Run("base", func(t *testing.T) {
						testFIPS140OnlyBase(t, sk, fipsBaseCase{kdf.kdf, aead, delegated})
					})
					t.Run("psk", func(t *testing.T) {
						testFIPS140OnlyPSK(t, sk, kdf.kdf, aead)
					})
				})
			}
		}
	}
}

func generateFIPSContractKey(t *testing.T, kem KEM) PrivateKey {
	t.Helper()
	sk, err := kem.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(sk.Destroy)
	return sk
}

type fipsBaseCase struct {
	kdf       KDF
	aead      AEAD
	delegated bool
}

func testFIPS140OnlyBase(t *testing.T, sk PrivateKey, tc fipsBaseCase) {
	t.Helper()
	kdf, aead := tc.kdf, tc.aead
	enc, sender, err := NewSender(sk.PublicKey(), kdf, aead, nil)
	if !tc.delegated && aead != ExportOnly() {
		requireHPKEError(t, "NewSender", err, pqc.ErrUnsupportedSuite)
		_, err = NewRecipient(nil, sk, kdf, aead, nil)
		requireHPKEError(t, "NewRecipient", err, pqc.ErrUnsupportedSuite)
		_, err = Open(sk, kdf, aead, nil, nil)
		requireHPKEError(t, "Open", err, pqc.ErrUnsupportedSuite)
		return
	}
	if err != nil {
		t.Fatalf("NewSender: %v", err)
	}
	defer sender.Destroy()
	rec, err := NewRecipient(enc, sk, kdf, aead, nil)
	if err != nil {
		t.Fatalf("NewRecipient: %v", err)
	}
	defer rec.Destroy()
	if tc.delegated {
		assertFIPSDelegated(t, sender.Security(), rec.Security())
	}
	assertExportEqual(t, [2]exportFn{sender.Export, rec.Export}, "strict FIPS exporter", 32)
	if aead != ExportOnly() {
		verifyFIPS140OnlySealOpen(t, sender, rec)
	}
}

func assertFIPSDelegated(t *testing.T, sender, recipient pqc.Security) {
	t.Helper()
	if sender.FIPS != pqc.FIPSDelegated || recipient.FIPS != pqc.FIPSDelegated {
		t.Fatalf("delegated metadata: sender=%v, recipient=%v", sender.FIPS, recipient.FIPS)
	}
}

func verifyFIPS140OnlySealOpen(t *testing.T, sender *Sender, recipient *Recipient) {
	t.Helper()
	msg, aad := []byte("strict FIPS payload"), []byte("aad")
	ct, err := sender.Seal(aad, msg)
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	got, err := recipient.Open(aad, ct)
	if err != nil || !bytes.Equal(got, msg) {
		t.Fatalf("Open = (%q, %v), want %q", got, err, msg)
	}
}

func testFIPS140OnlyPSK(t *testing.T, sk PrivateKey, kdf KDF, aead AEAD) {
	t.Helper()
	if aead != ExportOnly() {
		// Both the AEAD and the absent PSK would cause failure. Suite rejection
		// must not reveal whether the PSK or encapsulation passes validation.
		_, _, err := NewSenderPSK(sk.PublicKey(), kdf, aead, PSK{}, nil)
		requireHPKEError(t, "NewSenderPSK", err, pqc.ErrUnsupportedSuite)
		_, err = NewRecipientPSK(nil, sk, kdf, aead, PSK{}, nil)
		requireHPKEError(t, "NewRecipientPSK", err, pqc.ErrUnsupportedSuite)
		_, err = OpenPSK(sk, kdf, aead, PSK{}, nil, nil)
		requireHPKEError(t, "OpenPSK", err, pqc.ErrUnsupportedSuite)
		return
	}
	psk := PSK{Key: bytes.Repeat([]byte{0x42}, 32), ID: []byte("strict FIPS PSK")}
	defer psk.Destroy()
	enc, sender, err := NewSenderPSK(sk.PublicKey(), kdf, aead, psk, nil)
	if err != nil {
		t.Fatalf("NewSenderPSK: %v", err)
	}
	defer sender.Destroy()
	rec, err := NewRecipientPSK(enc, sk, kdf, aead, psk, nil)
	if err != nil {
		t.Fatalf("NewRecipientPSK: %v", err)
	}
	defer rec.Destroy()
	assertExportEqual(t, [2]exportFn{sender.Export, rec.Export}, "strict FIPS PSK exporter", 32)
}

func testFIPS140OnlyXWing(t *testing.T) {
	kem := XWing()
	_, err := kem.GenerateKey()
	requireHPKEError(t, "GenerateKey", err, pqc.ErrUnsupportedSuite)
	requireHPKEError(t, "GenerateKey policy", err, pqc.ErrPolicyViolation)
	for _, n := range []int{0, kem.PrivateKeySize()} {
		input := make([]byte, n)
		_, err = kem.DeriveKeyPair(input)
		requireHPKEError(t, "DeriveKeyPair", err, pqc.ErrUnsupportedSuite)
		_, err = kem.NewPrivateKey(input)
		requireHPKEError(t, "NewPrivateKey", err, pqc.ErrUnsupportedSuite)
	}
	for _, n := range []int{0, kem.PublicKeySize()} {
		_, err = kem.NewPublicKey(make([]byte, n))
		requireHPKEError(t, "NewPublicKey", err, pqc.ErrUnsupportedSuite)
	}
}

func testFIPS140OnlyMLKEM512(t *testing.T) {
	t.Helper()
	k := MLKEM512()
	_, err := k.GenerateKey()
	requireHPKEError(t, "GenerateKey", err, pqc.ErrPolicyViolation)
	_, err = k.NewPrivateKey(make([]byte, k.PrivateKeySize()))
	requireHPKEError(t, "NewPrivateKey", err, pqc.ErrPolicyViolation)
	_, err = k.DeriveKeyPair(make([]byte, k.PrivateKeySize()))
	requireHPKEError(t, "DeriveKeyPair", err, pqc.ErrPolicyViolation)
}

func testFIPS140OnlyInvalidCurvePoint(t *testing.T) {
	kem := MLKEM768P256()
	sk := generateFIPSContractKey(t, kem)
	enc := make([]byte, kem.EncSize())
	enc[mlkem.MLKEM768().CiphertextSize()] = 0x04 // Uncompressed SEC 1 encoding of (0, 0), not on P-256.
	_, err := NewRecipient(enc, sk, HKDFSHA256(), AES256GCM(), nil)
	requireHPKEError(t, "NewRecipient", err, pqc.ErrInvalidCiphertext)
	_, err = Open(sk, HKDFSHA256(), AES256GCM(), nil, enc)
	requireHPKEError(t, "Open", err, pqc.ErrInvalidCiphertext)
}

func testHPKERecipientErrorPrecedence(t *testing.T) {
	kem := MLKEM768()
	sk := generateFIPSContractKey(t, kem)
	for _, alg := range []struct {
		kdf  KDF
		aead AEAD
	}{
		{kdfAlgorithm{id: 0xFFFF}, AES256GCM()},
		{HKDFSHA256(), aeadAlgorithm{id: 0xFFFE}},
	} {
		_, err := Open(sk, alg.kdf, alg.aead, nil, nil)
		requireHPKEError(t, "Open", err, pqc.ErrUnsupportedSuite)
		_, err = OpenPSK(sk, alg.kdf, alg.aead, PSK{}, nil, nil)
		requireHPKEError(t, "OpenPSK", err, pqc.ErrUnsupportedSuite)
	}
	sk.Destroy()
	for _, bad := range []struct {
		sk   PrivateKey
		want error
	}{
		{sk, pqc.ErrKeyDestroyed}, {nil, pqc.ErrInvalidKey}, {new(privateKey), pqc.ErrInvalidKey},
	} {
		for _, kdf := range []KDF{HKDFSHA256(), nil} {
			aead := ChaCha20Poly1305()
			_, err := NewRecipient(nil, bad.sk, kdf, aead, nil)
			requireHPKEError(t, "NewRecipient", err, bad.want)
			_, err = NewRecipientPSK(nil, bad.sk, kdf, aead, PSK{}, nil)
			requireHPKEError(t, "NewRecipientPSK", err, bad.want)
			_, err = Open(bad.sk, kdf, aead, nil, nil)
			requireHPKEError(t, "Open", err, bad.want)
			_, err = OpenPSK(bad.sk, kdf, aead, PSK{}, nil, nil)
			requireHPKEError(t, "OpenPSK", err, bad.want)
		}
	}
}

func requireHPKEError(t *testing.T, op string, got, want error) {
	t.Helper()
	if !errors.Is(got, want) {
		t.Fatalf("%s = %v, want %v", op, got, want)
	}
}
