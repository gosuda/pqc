package wycheproof

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/mlkem"
)

type mlkemGroup[T any] struct {
	Tests []T
}

func mlkemCases[T any](g *mlkemGroup[T]) []T { return g.Tests }

type mlkemDecapsCase struct {
	testCase
	Seed hexBytes
	DK   hexBytes
	EK   hexBytes
	C    hexBytes
	K    hexBytes
}

type mlkemKeygenCase struct {
	testCase
	Seed hexBytes
	DK   hexBytes
	EK   hexBytes
}

func TestMLKEM(t *testing.T) {
	for _, suite := range []struct {
		params mlkem.Parameters
		decaps vectorFile
		keygen vectorFile
		semi   vectorFile
	}{
		{mlkem.MLKEM512(), vectorFile{"mlkem_512_test.json", 200}, vectorFile{"mlkem_512_keygen_seed_test.json", 100}, vectorFile{"mlkem_512_semi_expanded_decaps_test.json", 9}},
		{mlkem.MLKEM768(), vectorFile{"mlkem_768_test.json", 201}, vectorFile{"mlkem_768_keygen_seed_test.json", 100}, vectorFile{"mlkem_768_semi_expanded_decaps_test.json", 9}},
		{mlkem.MLKEM1024(), vectorFile{"mlkem_1024_test.json", 202}, vectorFile{"mlkem_1024_keygen_seed_test.json", 100}, vectorFile{"mlkem_1024_semi_expanded_decaps_test.json", 9}},
	} {
		p := suite.params
		runVectors(t, suite.decaps, mlkemCases[mlkemDecapsCase], func(t *testing.T, _ *mlkemGroup[mlkemDecapsCase], tc *mlkemDecapsCase) {
			sk, err := p.ImportSeed(tc.Seed)
			if checkMLKEMDecapsKey(t, err, tc.Result == "invalid" && len(tc.Seed) != mlkem.SeedSize) {
				checkMLKEMDecaps(t, sk, tc)
			}
		})
		runVectors(t, suite.keygen, mlkemCases[mlkemKeygenCase], func(t *testing.T, _ *mlkemGroup[mlkemKeygenCase], tc *mlkemKeygenCase) {
			checkMLKEMKeygen(t, p, tc)
		})
		runVectors(t, suite.semi, mlkemCases[mlkemDecapsCase], func(t *testing.T, _ *mlkemGroup[mlkemDecapsCase], tc *mlkemDecapsCase) {
			sk, err := p.ImportExpandedKey(tc.DK)
			if mlkemUsesStdlib(p) {
				if sk != nil || !errors.Is(err, pqc.ErrUnsupportedSuite) {
					t.Fatalf("delegated expanded import: %v", err)
				}
				return
			}
			if checkMLKEMDecapsKey(t, err, tc.Result == "invalid" && len(tc.C) == p.CiphertextSize()) {
				checkMLKEMDecaps(t, sk, tc)
			}
		})
	}
}

func mlkemUsesStdlib(p mlkem.Parameters) bool {
	return fips140.Enabled() && p != mlkem.MLKEM512()
}

func checkMLKEMDecapsKey(t *testing.T, err error, invalid bool) bool {
	t.Helper()
	var wantErr error
	if invalid {
		wantErr = pqc.ErrInvalidKey
	}
	if !errors.Is(err, wantErr) {
		t.Fatalf("private key construction: got %v, want %v", err, wantErr)
	}
	return !invalid
}

func checkMLKEMDecaps(t *testing.T, sk *mlkem.PrivateKey, tc *mlkemDecapsCase) {
	t.Helper()
	defer sk.Destroy()
	pk, err := sk.Parameters().ImportPublicKey(tc.EK)
	if err != nil {
		t.Fatalf("NewPublicKey: %v", err)
	}
	if !sk.PublicKey().Equal(pk) {
		t.Fatal("derived encapsulation key differs from vector")
	}
	var wantErr error
	if tc.Result == "invalid" {
		wantErr = pqc.ErrInvalidCiphertext
	}
	k, err := sk.Decapsulate(tc.C)
	if !errors.Is(err, wantErr) {
		t.Fatalf("Decapsulate: got %v, want %v", err, wantErr)
	}
	if wantErr == nil && !bytes.Equal(k, tc.K) {
		t.Fatal("decapsulated shared key differs from vector")
	}
}

func checkMLKEMKeygen(t *testing.T, p mlkem.Parameters, tc *mlkemKeygenCase) {
	t.Helper()
	sk, err := p.ImportSeed(tc.Seed)
	if tc.Result == "invalid" {
		if err == nil {
			sk.Destroy()
			t.Fatal("NewPrivateKey accepted an invalid seed")
		}
		return
	}
	if err != nil {
		t.Fatalf("NewPrivateKey: %v", err)
	}
	defer sk.Destroy()
	if !bytes.Equal(exportPublic(t, sk.PublicKey()), tc.EK) {
		t.Fatal("generated encapsulation key differs from vector")
	}
	checkMLKEMExpanded(t, sk, tc.DK)
}

func checkMLKEMExpanded(t *testing.T, sk *mlkem.PrivateKey, wantDK []byte) {
	t.Helper()
	p := sk.Parameters()
	dk, err := sk.ExportExpanded()
	if !mlkemUsesStdlib(p) {
		if err != nil {
			t.Fatalf("ExpandedBytes: %v", err)
		}
		if !bytes.Equal(dk, wantDK) {
			t.Fatal("generated decapsulation key differs from vector")
		}
		return
	}
	if !errors.Is(err, pqc.ErrKeyNotExportable) {
		t.Fatalf("delegated ExportExpanded: %v", err)
	}
	if expanded, err := p.ImportExpandedKey(wantDK); expanded != nil || !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("delegated expanded import: %v", err)
	}
}

func exportPublic(t testing.TB, pk interface{ ExportRaw() ([]byte, error) }) []byte {
	t.Helper()
	raw, err := pk.ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	return raw
}
