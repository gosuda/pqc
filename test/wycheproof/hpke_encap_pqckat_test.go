//go:build pqckat

package wycheproof

import (
	"bytes"
	"errors"
	"slices"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/hpke"
)

func TestHPKEEncap(t *testing.T) {
	for _, fixture := range hpkeFixtures() {
		runVectors(t, vectorFile{fixture.prefix + "_encap_test.json", fixture.encap}, hpkeCases[hpkeSingleCase],
			func(t *testing.T, g *hpkeGroup[hpkeSingleCase], tc *hpkeSingleCase) {
				a := g.algorithms(t, fixture.kemID)
				if tc.Result == "invalid" {
					pk, err := a.kem.NewPublicKey(tc.PKRm)
					if !errors.Is(err, pqc.ErrInvalidKey) || pk != nil {
						t.Fatalf("NewPublicKey returned key present %t, error %v; want nil, ErrInvalidKey", pk != nil, err)
					}
					return
				}
				checkHPKEEncap(t, a, tc)
			})
	}
}

func TestHPKEDecryptReencapsulation(t *testing.T) {
	for _, fixture := range hpkeFixtures() {
		var reproduced int
		full := runVectors(t, vectorFile{fixture.prefix + "_decrypt_test.json", fixture.decrypt}, hpkeCases[hpkeSingleCase],
			func(t *testing.T, g *hpkeGroup[hpkeSingleCase], tc *hpkeSingleCase) {
				if tc.Result != "valid" {
					return
				}
				if hpkeUsesRejectionSecret(tc.Flags) {
					// No ikmE generates a ciphertext sealed under the rejection secret.
					if tc.IKME != nil {
						t.Fatal("implicit-rejection vector unexpectedly contains ikmE")
					}
					return
				}
				checkHPKEEncap(t, g.algorithms(t, fixture.kemID), tc)
				reproduced++
			})
		if full && reproduced != fixture.reproducible {
			t.Errorf("%s decrypt re-encapsulation: reproduced %d cases, want %d", fixture.prefix, reproduced, fixture.reproducible)
		}
	}
}

func checkHPKEEncap(t *testing.T, a hpkeAlgorithms, tc *hpkeSingleCase) {
	t.Helper()
	pk, err := a.kem.NewPublicKey(tc.PKRm)
	if err != nil {
		t.Fatalf("NewPublicKey: %v", err)
	}
	enc, sender, err := hpke.NewSenderWithSeedForKAT(pk, a.kdf, a.aead, tc.Info, tc.IKME)
	if err != nil {
		t.Fatalf("NewSenderWithSeedForKAT: %v", err)
	}
	defer sender.Destroy()
	if !bytes.Equal(enc, tc.Enc) {
		t.Fatal("enc does not match fixture")
	}
	ct, err := sender.Seal(tc.AAD, tc.PT)
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	if !bytes.Equal(ct, tc.CT) {
		t.Fatal("ciphertext does not match fixture")
	}
	// The all-zero key is a canonical FIPS 203 encoding but has no skRm fixture.
	if tc.SKRm == nil && slices.Contains(tc.Flags, "PublicKeyAllZero") {
		return
	}
	sk := hpkePrivateKey(t, a.kem, tc.SKRm)
	r, err := hpke.NewRecipient(enc, sk, a.kdf, a.aead, tc.Info)
	if err != nil {
		t.Fatalf("NewRecipient: %v", err)
	}
	defer r.Destroy()
	checkHPKEOpen(t, r, hpkeMessage{AAD: tc.AAD, CT: ct, PT: tc.PT}, true)
}
