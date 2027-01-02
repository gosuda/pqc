package wycheproof

import (
	"bytes"
	"errors"
	"slices"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/ed448"
	"gosuda.org/pqc/curve/x448"
	"gosuda.org/pqc/x509key"
)

type x448Case[Wire hexBytes | string] struct {
	testCase
	Private Wire
	Public  Wire
	Shared  hexBytes
}

type x448Group[Wire hexBytes | string] struct {
	Tests []x448Case[Wire]
}

func TestX448Vectors(t *testing.T) {
	runX448[hexBytes](t, vectorFile{"x448_test.json", 510}, x448.ImportSeed, x448.ImportPublicKey)
}

func TestX448ASNVectors(t *testing.T) {
	runX448[hexBytes](t, vectorFile{"x448_asn_test.json", 529},
		x509key.X448().ParsePKCS8, x509key.X448().ParseSPKI)
}

func TestX448PEMVectors(t *testing.T) {
	runX448[string](t, vectorFile{"x448_pem_test.json", 510},
		x509key.X448().ParsePrivatePEM, x509key.X448().ParsePublicPEM)
}

func runX448[Wire hexBytes | string](t *testing.T, file vectorFile,
	loadPrivate func([]byte) (*x448.PrivateKey, error), loadPublic func([]byte) (*x448.PublicKey, error),
) {
	t.Helper()
	runVectors(t, file, func(g *x448Group[Wire]) []x448Case[Wire] { return g.Tests },
		func(t *testing.T, _ *x448Group[Wire], tc *x448Case[Wire]) {
			sk, err := loadPrivate([]byte(tc.Private))
			if tc.Result == "invalid" && slices.Contains(tc.Flags, "MissingOctetString") {
				if err == nil {
					sk.Destroy()
					t.Fatal("accepted a PKCS#8 private key missing its inner octet string")
				}
				return
			}
			if err != nil {
				t.Fatalf("load private key: %v", err)
			}
			defer sk.Destroy()

			pk, err := loadPublic([]byte(tc.Public))
			if err != nil {
				if tc.Result == "invalid" {
					return
				}
				t.Fatalf("load public key: %v", err)
			}
			checkX448Secret(t, tc, sk, pk)
		})
}

func checkX448Secret[Wire hexBytes | string](t *testing.T, tc *x448Case[Wire], sk *x448.PrivateKey, pk *x448.PublicKey) {
	t.Helper()
	shared, err := sk.ECDH(pk)
	switch {
	case tc.Result == "acceptable" && slices.Contains(tc.Flags, "ZeroSharedSecret"):
		if !errors.Is(err, pqc.ErrInvalidKey) || shared != nil {
			t.Fatalf("ECDH with zero shared secret = (%x, %v), want (nil, ErrInvalidKey)", shared, err)
		}
	case tc.Result == "invalid":
		if err == nil {
			t.Fatal("ECDH accepted an invalid vector")
		}
	default:
		if err != nil || !bytes.Equal(shared, tc.Shared) {
			t.Fatalf("ECDH = (%x, %v), want (%x, nil)", shared, err, tc.Shared)
		}
	}
}

type ed448Case struct {
	testCase
	Msg hexBytes
	Sig hexBytes
}

type ed448Group struct {
	PublicKey struct {
		PK hexBytes
	}
	PublicKeyDER hexBytes
	PublicKeyPEM string
	Tests        []ed448Case
}

func TestEd448Vectors(t *testing.T) {
	parseDER := x509key.Ed448().ParseSPKI
	parsePEM := x509key.Ed448().ParsePublicPEM
	runVectors(t, vectorFile{"ed448_test.json", 87}, func(g *ed448Group) []ed448Case { return g.Tests },
		func(t *testing.T, g *ed448Group, tc *ed448Case) {
			pk, err := ed448.ImportPublicKey(g.PublicKey.PK)
			if err != nil {
				t.Fatalf("load raw Ed448 public key: %v", err)
			}
			der, err := parseDER(g.PublicKeyDER)
			if err != nil || !pk.Equal(der) {
				t.Fatalf("DER public key differs from raw Ed448 key (parse error: %v)", err)
			}
			pem, err := parsePEM([]byte(g.PublicKeyPEM))
			if err != nil || !pk.Equal(pem) {
				t.Fatalf("PEM public key differs from raw Ed448 key (parse error: %v)", err)
			}
			want := tc.Result == "valid"
			if got := pk.Verify(tc.Msg, tc.Sig) == nil; got != want {
				t.Fatalf("Verify = %t, want %t", got, want)
			}
		})
}
