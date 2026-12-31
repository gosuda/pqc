package wycheproof

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"slices"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/mldsa"
	"gosuda.org/pqc/x509key"
)

type mldsaVerifyCase struct {
	testCase
	Ctx hexBytes
	Msg hexBytes
	Sig hexBytes
}

type mldsaVerifyGroup struct {
	PublicKey    hexBytes
	PublicKeyDER hexBytes `json:"publicKeyDer"`
	Tests        []mldsaVerifyCase
}

type mldsaSignCase struct {
	testCase
	Ctx hexBytes
	Msg *hexBytes
	Mu  hexBytes
	Rnd hexBytes
	Sig hexBytes
}

type mldsaSignGroup struct {
	PublicKey       *hexBytes
	PrivateSeed     hexBytes
	PrivateKey      hexBytes
	PrivateKeyPKCS8 hexBytes `json:"privateKeyPkcs8"`
	Tests           []mldsaSignCase
}

func TestMLDSA(t *testing.T) {
	for _, suite := range []struct {
		params   mldsa.Parameters
		verify   vectorFile
		signSeed vectorFile
		signRaw  vectorFile
	}{
		{mldsa.MLDSA44(), vectorFile{"mldsa_44_verify_test.json", 180}, vectorFile{"mldsa_44_sign_seed_test.json", 86}, vectorFile{"mldsa_44_sign_noseed_test.json", 73}},
		{mldsa.MLDSA65(), vectorFile{"mldsa_65_verify_test.json", 210}, vectorFile{"mldsa_65_sign_seed_test.json", 105}, vectorFile{"mldsa_65_sign_noseed_test.json", 78}},
		{mldsa.MLDSA87(), vectorFile{"mldsa_87_verify_test.json", 241}, vectorFile{"mldsa_87_sign_seed_test.json", 96}, vectorFile{"mldsa_87_sign_noseed_test.json", 69}},
	} {
		p := suite.params
		runVectors(t, suite.verify, func(g *mldsaVerifyGroup) []mldsaVerifyCase { return g.Tests }, func(t *testing.T, g *mldsaVerifyGroup, tc *mldsaVerifyCase) {
			checkMLDSAVerify(t, p, g, tc)
		})
		runMLDSASignVectors(t, suite.signSeed, p, false)
		runMLDSASignVectors(t, suite.signRaw, p, true)
	}
}

func checkMLDSAVerify(t *testing.T, p mldsa.Parameters, g *mldsaVerifyGroup, tc *mldsaVerifyCase) {
	t.Helper()
	badKey := tc.Result == "invalid" && slices.Contains(tc.Flags, "IncorrectPublicKeyLength")
	pk := parseMLDSAVerifyKey(t, p, g, badKey)
	if badKey {
		return
	}
	var wantErr error
	if tc.Result == "invalid" {
		wantErr = pqc.ErrInvalidSignature
		if len(tc.Ctx) > pqc.MaxContextLength {
			wantErr = pqc.ErrContextTooLong
		}
	}
	if err := mldsa.Verify(pk, tc.Msg, tc.Sig, &pqc.SignOptions{Context: string(tc.Ctx)}); !errors.Is(err, wantErr) {
		t.Fatalf("Verify: got %v, want %v", err, wantErr)
	}
}

func parseMLDSAVerifyKey(t *testing.T, p mldsa.Parameters, g *mldsaVerifyGroup, invalid bool) *mldsa.PublicKey {
	t.Helper()
	pk, err := mldsa.NewPublicKey(p, g.PublicKey)
	parsed, parseErr := x509key.ParsePKIXPublicKey(g.PublicKeyDER)
	if invalid {
		if !errors.Is(err, pqc.ErrInvalidKey) || parseErr == nil {
			t.Fatalf("incorrect public key length: NewPublicKey = %v, ParsePKIXPublicKey = %v", err, parseErr)
		}
		return nil
	}
	if err != nil {
		t.Fatalf("NewPublicKey: %v", err)
	}
	if parseErr != nil {
		t.Fatalf("ParsePKIXPublicKey: %v", parseErr)
	}
	derPK, ok := parsed.(*mldsa.PublicKey)
	if !ok || !pk.Equal(derPK) {
		t.Fatalf("parsed DER public key (%T) differs from raw key", parsed)
	}
	return derPK
}

func runMLDSASignVectors(t *testing.T, file vectorFile, p mldsa.Parameters, expanded bool) {
	t.Helper()
	stdlib := fips140.Enabled() && p.Security().FIPS == pqc.FIPSOnly
	runVectors(t, file, func(g *mldsaSignGroup) []mldsaSignCase { return g.Tests }, func(t *testing.T, g *mldsaSignGroup, tc *mldsaSignCase) {
		var sk *mldsa.PrivateKey
		var err error
		if expanded {
			sk, err = mldsa.NewPrivateKeyFromExpanded(p, g.PrivateKey)
		} else {
			sk, err = mldsa.NewPrivateKey(p, g.PrivateSeed)
		}
		if tc.Result == "invalid" && (slices.Contains(tc.Flags, "IncorrectPrivateKeyLength") || slices.Contains(tc.Flags, "InvalidPrivateKey")) {
			if !errors.Is(err, pqc.ErrInvalidKey) {
				t.Fatalf("private key construction: got %v, want %v", err, pqc.ErrInvalidKey)
			}
			return
		}
		if err != nil {
			t.Fatalf("private key construction: %v", err)
		}
		defer sk.Destroy()
		checkMLDSASignKey(t, sk, g)
		checkMLDSASign(t, sk, tc, stdlib && (expanded || len(tc.Rnd) != 0))
	})
}

func checkMLDSASignKey(t *testing.T, sk *mldsa.PrivateKey, g *mldsaSignGroup) {
	t.Helper()
	if g.PublicKey == nil || !bytes.Equal(sk.PublicKey().Bytes(), *g.PublicKey) {
		t.Fatal("derived verification key differs from vector")
	}
	if len(g.PrivateKeyPKCS8) == 0 {
		return
	}
	parsed, err := x509key.ParsePKCS8PrivateKey(g.PrivateKeyPKCS8)
	if err != nil {
		t.Fatalf("ParsePKCS8PrivateKey: %v", err)
	}
	derSK, ok := parsed.(*mldsa.PrivateKey)
	if !ok {
		t.Fatalf("ParsePKCS8PrivateKey returned %T, want *mldsa.PrivateKey", parsed)
	}
	defer derSK.Destroy()
	if !sk.Equal(derSK) {
		t.Fatal("parsed PKCS#8 private key differs from raw key")
	}
}

func mldsaSignInput(t *testing.T, tc *mldsaSignCase) ([]byte, *pqc.SignOptions) {
	t.Helper()
	opts := &pqc.SignOptions{Context: string(tc.Ctx)}
	if tc.Msg != nil {
		// A pure-mode vector can include its computed mu for reference.
		return *tc.Msg, opts
	}
	if len(tc.Mu) == 0 {
		t.Fatal("missing both msg and mu")
	}
	opts.ExternalMu = true
	return tc.Mu, opts
}

func mldsaSignError(t *testing.T, tc *mldsaSignCase, externalMu, fipsRestricted bool) error {
	t.Helper()
	switch {
	case externalMu && len(tc.Ctx) != 0:
		if tc.Result == "valid" {
			t.Fatal("ExternalMu and context cannot be combined")
		}
		return pqc.ErrInvalidInput
	case tc.Result == "invalid" && len(tc.Ctx) > pqc.MaxContextLength:
		return pqc.ErrContextTooLong
	case fipsRestricted:
		return pqc.ErrUnsupportedSuite
	default:
		return nil
	}
}

func checkMLDSASign(t *testing.T, sk *mldsa.PrivateKey, tc *mldsaSignCase, fipsRestricted bool) {
	t.Helper()
	input, opts := mldsaSignInput(t, tc)
	wantErr := mldsaSignError(t, tc, opts.ExternalMu, fipsRestricted)
	var sig []byte
	var err error
	switch len(tc.Rnd) {
	case 0:
		sig, err = sk.SignDeterministic(input, opts)
	case 32:
		sig, err = sk.Sign(bytes.NewReader(tc.Rnd), input, opts)
	default:
		t.Fatalf("unexpected rnd length: %d", len(tc.Rnd))
	}
	if !errors.Is(err, wantErr) {
		t.Fatalf("signing: got %v, want %v", err, wantErr)
	}
	if wantErr == nil {
		if tc.Result == "invalid" {
			t.Fatal("signing accepted an invalid vector")
		}
		if !bytes.Equal(sig, tc.Sig) {
			t.Fatal("generated signature differs from vector")
		}
	}
}
