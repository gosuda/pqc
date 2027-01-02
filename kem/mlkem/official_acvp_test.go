//go:build pqckat

package mlkem

import (
	"bytes"
	"errors"
	"fmt"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/acvptest"
)

type kemACVPGroup struct {
	ID                                          int `json:"tgId"`
	ParameterSet, Function, KeyFormat, TestType string
	Tests                                       []kemACVPCase
}

type kemACVPCase struct {
	ID                    int `json:"tcId"`
	C, D, DK, EK, K, M, Z acvptest.Hex
	TestPassed            *bool
	Reason                string
}

func TestOfficialMLKEM(t *testing.T) {
	t.Parallel()
	for _, suite := range []struct {
		name          string
		groups, cases int
	}{
		{"ML-KEM-keyGen-FIPS203.json", 3, 75},
		{"ML-KEM-encapDecap-FIPS203.json", 12, 165},
		{"ML-KEM-encapDecap-FIPS203-tr1.json", 15, 261},
	} {
		t.Run(suite.name, func(t *testing.T) {
			t.Parallel()
			runKEMACVPSuite(t, suite.name, suite.groups, suite.cases)
		})
	}
}

func runKEMACVPSuite(t *testing.T, name string, groups, cases int) {
	t.Helper()
	loaded := acvptest.Load[kemACVPGroup](t, name)
	if len(loaded) != groups {
		t.Fatalf("got %d groups, want %d", len(loaded), groups)
	}
	seen := make(map[[3]string]bool, groups)
	next := 1
	for i, group := range loaded {
		key := [3]string{group.ParameterSet, group.Function, group.KeyFormat}
		if group.ID != i+1 || seen[key] {
			t.Fatalf("unexpected or duplicate group %d: %v", group.ID, key)
		}
		seen[key] = true
		for _, tc := range group.Tests {
			if tc.ID != next {
				t.Fatalf("group %d: tcId = %d, want %d", group.ID, tc.ID, next)
			}
			next++
		}
		t.Run(fmt.Sprintf("tg%d/%s/%s", group.ID, group.ParameterSet, group.Function), func(t *testing.T) {
			t.Parallel()
			runKEMACVPGroup(t, name, group)
		})
	}
	if next-1 != cases {
		t.Fatalf("got %d cases, want %d", next-1, cases)
	}
	t.Logf("%d cases", next-1)
}

func kemACVPParams(t *testing.T, name string) Parameters {
	t.Helper()
	switch name {
	case "ML-KEM-512":
		return MLKEM512()
	case "ML-KEM-768":
		return MLKEM768()
	case "ML-KEM-1024":
		return MLKEM1024()
	default:
		t.Fatalf("unknown parameter set %q", name)
		return Parameters{}
	}
}

type kemACVPShape struct {
	count, positive int
	testType        string
}

func kemACVPGroupShape(name string, group kemACVPGroup) kemACVPShape {
	if name == "ML-KEM-encapDecap-FIPS203-tr1.json" {
		return kemACVPTrialShape(group)
	}
	switch [3]string{name, group.Function, group.KeyFormat} {
	case [3]string{"ML-KEM-keyGen-FIPS203.json", "", ""},
		[3]string{"ML-KEM-encapDecap-FIPS203.json", "encapsulation", ""}:
		return kemACVPShape{25, 25, "AFT"}
	case [3]string{"ML-KEM-encapDecap-FIPS203.json", "decapsulation", ""},
		[3]string{"ML-KEM-encapDecap-FIPS203.json", "encapsulationKeyCheck", ""},
		[3]string{"ML-KEM-encapDecap-FIPS203.json", "decapsulationKeyCheck", ""}:
		return kemACVPShape{10, 5, "VAL"}
	default:
		return kemACVPShape{}
	}
}

func kemACVPTrialShape(group kemACVPGroup) kemACVPShape {
	switch [2]string{group.Function, group.KeyFormat} {
	case [2]string{"encapsulation", "none"}:
		return kemACVPShape{25, 25, "AFT"}
	case [2]string{"decapsulation", "seed"}:
		return kemACVPShape{15, 5, "VAL"}
	case [2]string{"decapsulation", "expanded"}:
		return kemACVPShape{27, 5, "VAL"}
	case [2]string{"encapsulationKeyCheck", "none"}, [2]string{"decapsulationKeyCheck", "expanded"}:
		return kemACVPShape{10, 5, "VAL"}
	default:
		return kemACVPShape{}
	}
}

func runKEMACVPGroup(t *testing.T, name string, group kemACVPGroup) {
	t.Helper()
	p := kemACVPParams(t, group.ParameterSet)
	shape := kemACVPGroupShape(name, group)
	if shape.count == 0 || len(group.Tests) != shape.count || group.TestType != shape.testType {
		t.Fatalf("unexpected %s/%s group: got %d %s cases, want %d %s", group.Function, group.KeyFormat,
			len(group.Tests), group.TestType, shape.count, shape.testType)
	}
	positive := 0
	for _, tc := range group.Tests {
		t.Run(fmt.Sprintf("tc%d", tc.ID), func(t *testing.T) {
			if runKEMACVPCase(t, p, group, tc) {
				positive++
			}
		})
	}
	if positive != shape.positive {
		t.Fatalf("ran %d positive cases, want %d (of %d total)", positive, shape.positive, shape.count)
	}
}

func runKEMACVPCase(t *testing.T, p Parameters, group kemACVPGroup, tc kemACVPCase) bool {
	t.Helper()
	switch group.Function {
	case "":
		checkKEMACVPKeyGen(t, p, tc)
	case "encapsulation":
		checkKEMACVPEncap(t, p, tc)
	case "decapsulation":
		checkKEMACVPDecap(t, p, group.KeyFormat, tc)
		return tc.Reason == "valid decapsulation"
	case "encapsulationKeyCheck":
		_, err := p.ImportPublicKey(tc.EK)
		return checkKEMACVPKeyResult(t, tc, err)
	case "decapsulationKeyCheck":
		return checkKEMACVPKeyResult(t, tc, p.ValidateExpandedKeyForKAT(tc.DK))
	}
	return true
}

func kemACVPSeed(t *testing.T, tc kemACVPCase) [64]byte {
	t.Helper()
	if len(tc.D) != 32 || len(tc.Z) != 32 {
		t.Fatal("invalid d or z length")
	}
	var seed [64]byte
	copy(seed[:32], tc.D)
	copy(seed[32:], tc.Z)
	return seed
}

func checkKEMACVPKeyGen(t *testing.T, p Parameters, tc kemACVPCase) {
	t.Helper()
	seed := kemACVPSeed(t, tc)
	sk, err := p.ImportSeed(seed[:])
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	checkKEMACVPKeyBytes(t, sk, tc)
}

func checkKEMACVPKeyBytes(t *testing.T, sk *PrivateKey, tc kemACVPCase) {
	t.Helper()
	if ek, err := sk.PublicKey().ExportRaw(); err != nil || !bytes.Equal(ek, tc.EK) {
		t.Fatalf("encapsulation key mismatch: %v", err)
	}
	dk, err := sk.ExportExpanded()
	if err != nil || !bytes.Equal(dk, tc.DK) {
		t.Fatalf("expanded decapsulation key mismatch: %v", err)
	}
}

func checkKEMACVPEncap(t *testing.T, p Parameters, tc kemACVPCase) {
	t.Helper()
	pk, err := p.ImportPublicKey(tc.EK)
	if err != nil {
		t.Fatal(err)
	}
	k, ct, err := pk.EncapsulateWithSeedForKAT(tc.M)
	if err != nil || !bytes.Equal(ct, tc.C) || !bytes.Equal(k, tc.K) {
		t.Fatalf("encapsulation ciphertext or shared secret mismatch: %v", err)
	}
}

func kemACVPDecapKey(t *testing.T, p Parameters, format string, tc kemACVPCase) *PrivateKey {
	t.Helper()
	if format == "seed" {
		seed := kemACVPSeed(t, tc)
		sk, err := p.ImportSeed(seed[:])
		if err != nil {
			t.Fatal(err)
		}
		t.Cleanup(sk.Destroy)
		checkKEMACVPKeyBytes(t, sk, tc)
		return sk
	}
	sk, err := p.ImportExpandedKey(tc.DK)
	if err != nil {
		if format != "expanded" || !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatal(err)
		}
		checkAlteredACVPKey(t, p, tc)
		return nil
	}
	t.Cleanup(sk.Destroy)
	return sk
}

func checkKEMACVPDecap(t *testing.T, p Parameters, format string, tc kemACVPCase) {
	t.Helper()
	if tc.TestPassed != nil && *tc.TestPassed != (tc.Reason == "valid decapsulation") {
		t.Fatalf("testPassed disagrees with decapsulation reason %q", tc.Reason)
	}
	sk := kemACVPDecapKey(t, p, format, tc)
	if sk == nil {
		return
	}
	// Invalid ciphertexts also carry a shared key: the implicit-rejection output.
	k, err := sk.Decapsulate(tc.C)
	if err != nil || !bytes.Equal(k, tc.K) {
		t.Fatalf("decapsulation shared secret mismatch (%s): %v", tc.Reason, err)
	}
}

func checkKEMACVPKeyResult(t *testing.T, tc kemACVPCase, err error) bool {
	t.Helper()
	if tc.TestPassed == nil {
		t.Fatal("missing testPassed")
	}
	if *tc.TestPassed {
		if err != nil {
			t.Fatalf("key rejected (%s): %v", tc.Reason, err)
		}
	} else if !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("key check returned %v, want ErrInvalidKey (%s)", err, tc.Reason)
	}
	return *tc.TestPassed
}

// Some tr1 negative cases deliberately alter the expanded key as well as the
// ciphertext. Check the exact implicit-rejection bytes without publishing a
// key that failed the operational consistency check.
func checkAlteredACVPKey(t *testing.T, p Parameters, tc kemACVPCase) {
	t.Helper()
	if tc.Reason == "valid decapsulation" || len(tc.C) != p.CiphertextSize() {
		t.Fatalf("unexpected expanded key rejection: %s", tc.Reason)
	}
	if err := p.ValidateExpandedKeyForKAT(tc.DK); err != nil {
		t.Fatal(err)
	}
	seed := kemACVPSeed(t, tc)
	original, err := p.ImportSeed(seed[:])
	if err != nil {
		t.Fatal(err)
	}
	defer original.Destroy()
	encoded, err := original.ExportExpanded()
	if err != nil {
		t.Fatal(err)
	}
	defer clear(encoded)
	if bytes.Equal(encoded, tc.DK) {
		t.Fatal("operational import rejected an unmodified seed-derived key")
	}
	var got [SharedKeySize]byte
	decapsulateLocal(paramTable[p.id], tc.DK, tc.C, got[:])
	if !bytes.Equal(got[:], tc.K) {
		t.Fatalf("raw decapsulation mismatch: %s", tc.Reason)
	}
}
