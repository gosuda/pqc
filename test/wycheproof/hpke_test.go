package wycheproof

import (
	"bytes"
	"errors"
	"slices"
	"strconv"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/hpke"
)

type hpkeFixture struct {
	prefix                       string
	kemID                        uint16
	decrypt, encap, reproducible int
}

func hpkeFixtures() [3]hpkeFixture {
	return [3]hpkeFixture{
		{"hpke_mlkem512", pqc.KEMIDMLKEM512, 43, 14, 11},
		{"hpke_mlkem768", pqc.KEMIDMLKEM768, 88, 18, 22},
		{"hpke_mlkem1024", pqc.KEMIDMLKEM1024, 45, 22, 11},
	}
}

type hpkeGroup[T any] struct {
	KEMID  uint16 `json:"kemId"`
	KDFID  uint16 `json:"kdfId"`
	AEADID uint16 `json:"aeadId"`
	Tests  []T
}

func hpkeCases[T any](g *hpkeGroup[T]) []T { return g.Tests }

type hpkeAlgorithms struct {
	kem  hpke.KEM
	kdf  hpke.KDF
	aead hpke.AEAD
}

func (g *hpkeGroup[T]) algorithms(t *testing.T, kemID uint16) hpkeAlgorithms {
	t.Helper()
	if g.KEMID != kemID {
		t.Fatalf("KEM ID %#x, want %#x", g.KEMID, kemID)
	}
	kem, err := hpke.NewKEM(g.KEMID)
	if err != nil {
		t.Fatal(err)
	}
	kdf, err := hpke.NewKDF(g.KDFID)
	if err != nil {
		t.Fatal(err)
	}
	aead, err := hpke.NewAEAD(g.AEADID)
	if err != nil {
		t.Fatal(err)
	}
	return hpkeAlgorithms{kem, kdf, aead}
}

type hpkeMessage struct {
	AAD hexBytes
	CT  hexBytes
	PT  hexBytes
}

type hpkeSingleCase struct {
	testCase
	hpkeMessage
	SKRm hexBytes `json:"skRm"`
	PKRm hexBytes `json:"pkRm"`
	IKME hexBytes `json:"ikmE"`
	Info hexBytes
	Enc  hexBytes
}

func hpkeUsesRejectionSecret(flags []string) bool {
	return slices.Contains(flags, "ImplicitRejection") || slices.Contains(flags, "Strcmp") || slices.Contains(flags, "MalleableCiphertext")
}

func TestHPKEDecrypt(t *testing.T) {
	for _, fixture := range hpkeFixtures() {
		runVectors(t, vectorFile{fixture.prefix + "_decrypt_test.json", fixture.decrypt}, hpkeCases[hpkeSingleCase],
			func(t *testing.T, g *hpkeGroup[hpkeSingleCase], tc *hpkeSingleCase) {
				a := g.algorithms(t, fixture.kemID)
				sk := hpkePrivateKey(t, a.kem, tc.SKRm)
				r, err := hpke.NewRecipient(tc.Enc, sk, a.kdf, a.aead, tc.Info)
				if tc.Result == "invalid" && slices.Contains(tc.Flags, "WrongLengthEnc") {
					if !errors.Is(err, pqc.ErrInvalidCiphertext) {
						t.Fatalf("NewRecipient = %v, want ErrInvalidCiphertext", err)
					}
					return
				}
				if err != nil {
					t.Fatalf("NewRecipient: %v", err)
				}
				defer r.Destroy()
				if hpkeUsesRejectionSecret(tc.Flags) {
					// The pinned valid vectors seal under the implicit-rejection secret.
					// A tampered tag must fail without consuming the sequence number.
					bad := tc.hpkeMessage
					bad.CT = bytes.Clone(bad.CT)
					bad.CT[len(bad.CT)-1] ^= 1
					checkHPKEOpen(t, r, bad, false)
				}
				// The runner allows only LongInfo as acceptable for these files.
				checkHPKEOpen(t, r, tc.hpkeMessage, tc.Result != "invalid")
			})
	}
}

type hpkeSequenceCase struct {
	testCase
	SKRm        hexBytes `json:"skRm"`
	Info        hexBytes
	Enc         hexBytes
	Decryptions []struct {
		hpkeMessage
		Result string
	}
}

func TestHPKESequence(t *testing.T) {
	for _, fixture := range hpkeFixtures() {
		runVectors(t, vectorFile{fixture.prefix + "_sequence_test.json", 7}, hpkeCases[hpkeSequenceCase],
			func(t *testing.T, g *hpkeGroup[hpkeSequenceCase], tc *hpkeSequenceCase) {
				if tc.Result != "valid" || len(tc.Decryptions) == 0 {
					t.Fatalf("invalid sequence fixture: result %q, %d decryptions", tc.Result, len(tc.Decryptions))
				}
				a := g.algorithms(t, fixture.kemID)
				sk := hpkePrivateKey(t, a.kem, tc.SKRm)
				r, err := hpke.NewRecipient(tc.Enc, sk, a.kdf, a.aead, tc.Info)
				if err != nil {
					t.Fatalf("NewRecipient: %v", err)
				}
				defer r.Destroy()
				for i, msg := range tc.Decryptions {
					t.Run(strconv.Itoa(i), func(t *testing.T) {
						switch msg.Result {
						case "valid":
							checkHPKEOpen(t, r, msg.hpkeMessage, true)
						case "invalid":
							checkHPKEOpen(t, r, msg.hpkeMessage, false)
						default:
							t.Fatalf("unknown decryption result %q", msg.Result)
						}
					})
				}
			})
	}
}

func hpkePrivateKey(t *testing.T, kem hpke.KEM, seed []byte) *hpke.PrivateKey {
	t.Helper()
	sk, err := kem.NewPrivateKey(seed)
	if err != nil {
		t.Fatalf("NewPrivateKey: %v", err)
	}
	t.Cleanup(sk.Destroy)
	return sk
}

func checkHPKEOpen(t *testing.T, r *hpke.Recipient, msg hpkeMessage, accept bool) {
	t.Helper()
	pt, err := r.Open(msg.AAD, msg.CT)
	if !accept {
		if !errors.Is(err, pqc.ErrOpenFailed) || pt != nil {
			t.Fatalf("Open = %x, %v; want nil, ErrOpenFailed", pt, err)
		}
		return
	}
	if err != nil || !bytes.Equal(pt, msg.PT) {
		t.Fatalf("Open = %x, %v; want %x", pt, err, msg.PT)
	}
}
