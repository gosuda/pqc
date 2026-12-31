//go:build pqckat

package hpke

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/mlkem"
)

func TestSenderWithSeedForKATValidation(t *testing.T) {
	if fips140.Enforced() {
		t.Skip("requires deterministic encapsulation")
	}
	pk := katRecipientKey(t, MLKEM512()).PublicKey()
	xwingPK := katRecipientKey(t, XWing()).PublicKey()
	p256PK := katRecipientKey(t, MLKEM768P256()).PublicKey()
	privateDesc := pk.kem.desc
	privateDesc.ID = 0xFF00
	privateKEM, err := NewPrivateKEM(privateDesc)
	if err != nil {
		t.Fatal(err)
	}
	seed := make([]byte, mlkem.EncapsulationSeedSize)
	kdf, aead := HKDFSHA256(), AES128GCM()
	for _, tc := range []struct {
		name string
		pk   *PublicKey
		kdf  KDF
		aead AEAD
		seed []byte
		want error
	}{
		{"nil key before suite", nil, KDF{}, AEAD{}, nil, pqc.ErrInvalidKey},
		{"zero key", &PublicKey{}, kdf, aead, seed, pqc.ErrInvalidKey},
		{"bad KDF before seed", pk, KDF{}, aead, nil, pqc.ErrUnsupportedSuite},
		{"bad AEAD before seed", pk, kdf, AEAD{}, nil, pqc.ErrUnsupportedSuite},
		{"X-Wing", xwingPK, kdf, aead, seed, pqc.ErrUnsupportedSuite},
		{"ML-KEM-768+P256", p256PK, kdf, aead, seed, pqc.ErrUnsupportedSuite},
		{"private ML-KEM", &PublicKey{kem: privateKEM, enc: pk.enc}, kdf, aead, seed, pqc.ErrUnsupportedSuite},
		{"ML-KEM ID with hybrid key", &PublicKey{kem: pk.kem, enc: xwingPK.enc}, kdf, aead, seed, pqc.ErrUnsupportedSuite},
		{"short seed", pk, kdf, aead, seed[:len(seed)-1], pqc.ErrInvalidInput},
		{"long seed", pk, kdf, aead, make([]byte, len(seed)+1), pqc.ErrInvalidInput},
	} {
		t.Run(tc.name, func(t *testing.T) {
			enc, sender, err := NewSenderWithSeedForKAT(tc.pk, tc.kdf, tc.aead, nil, tc.seed)
			if !errors.Is(err, tc.want) || sender != nil || enc != nil {
				t.Fatalf("NewSenderWithSeedForKAT returned enc length %d, sender present %t, error %v; want nil outputs and %v", len(enc), sender != nil, err, tc.want)
			}
		})
	}
}

func TestFIPS140OnlyContractPQCKAT(t *testing.T) {
	if !fips140.Enforced() {
		t.Skip("requires GODEBUG=fips140=only")
	}
	seed := make([]byte, mlkem.EncapsulationSeedSize)
	for _, kem := range []KEM{MLKEM512(), MLKEM768(), MLKEM1024()} {
		t.Run(kem.desc.Name, func(t *testing.T) {
			pk := katRecipientKey(t, kem).PublicKey()
			for _, aead := range []AEAD{AES128GCM(), ExportOnly()} {
				for _, ikm := range [][]byte{seed, seed[:len(seed)-1]} {
					enc, sender, err := NewSenderWithSeedForKAT(pk, HKDFSHA256(), aead, nil, ikm)
					if !errors.Is(err, pqc.ErrUnsupportedSuite) || enc != nil || sender != nil {
						t.Fatalf("AEAD %#x, seed length %d: got enc length %d, sender present %t, error %v; want nil outputs and ErrUnsupportedSuite", aead.ID(), len(ikm), len(enc), sender != nil, err)
					}
				}
			}
		})
	}
}

func TestSenderWithSeedForKATInteroperability(t *testing.T) {
	if fips140.Enforced() {
		t.Skip("requires deterministic encapsulation")
	}
	for _, kem := range []KEM{MLKEM512(), MLKEM768(), MLKEM1024()} {
		t.Run(kem.desc.Name, func(t *testing.T) {
			sk := katRecipientKey(t, kem)
			kdf, aead := HKDFSHA256(), AES128GCM()
			info, aad, pt := []byte("application"), []byte("metadata"), []byte("payload")
			seed := bytes.Repeat([]byte{0xA5}, mlkem.EncapsulationSeedSize)
			enc, sender, err := NewSenderWithSeedForKAT(sk.PublicKey(), kdf, aead, info, seed)
			if err != nil {
				t.Fatal(err)
			}
			defer sender.Destroy()
			if !bytes.Equal(seed, bytes.Repeat([]byte{0xA5}, len(seed))) {
				t.Fatal("encapsulation modified caller's seed")
			}
			ct, err := sender.Seal(aad, pt)
			if err != nil {
				t.Fatal(err)
			}
			recipient, err := NewRecipient(enc, sk, kdf, aead, info)
			if err != nil {
				t.Fatal(err)
			}
			defer recipient.Destroy()
			wantStdlib := fips140.Enabled() && kem.desc.ID != pqc.KEMIDMLKEM512
			if recipient.usesStdlib() != wantStdlib {
				t.Fatalf("recipient uses stdlib = %t, want %t", recipient.usesStdlib(), wantStdlib)
			}
			got, err := recipient.Open(aad, ct)
			if err != nil || !bytes.Equal(got, pt) {
				t.Fatalf("Open = %x, %v; want %x", got, err, pt)
			}
		})
	}
}

func katRecipientKey(t *testing.T, kem KEM) *PrivateKey {
	t.Helper()
	sk, err := kem.NewPrivateKey(make([]byte, kem.PrivateKeySize()))
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(sk.Destroy)
	return sk
}
