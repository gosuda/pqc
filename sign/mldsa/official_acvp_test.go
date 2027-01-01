//go:build pqckat

package mldsa

import (
	"bytes"
	"crypto/sha3"
	"errors"
	"fmt"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/acvptest"
)

type dsaACVPGroup struct {
	ID                                            int `json:"tgId"`
	ParameterSet, KeyFormat, TestType, CornerCase string
	SignatureInterface, PreHash                   string
	Deterministic                                 *bool
	ExternalMu                                    bool
	Tests                                         []dsaACVPCase
}

type dsaACVPCase struct {
	ID                                                 int `json:"tcId"`
	Context, Message, Mu, PK, Rnd, Seed, Signature, SK acvptest.Hex
	HashAlg, Reason                                    string
	TestPassed                                         *bool
}

type dsaACVPOperation uint8

const (
	dsaACVPKeyGen dsaACVPOperation = iota
	dsaACVPSigGen
	dsaACVPSigGenTrial
	dsaACVPSigVer
)

type dsaACVPSuite struct {
	name                    string
	op                      dsaACVPOperation
	groups, cases, perGroup int
}

func TestOfficialMLDSA(t *testing.T) {
	t.Parallel()
	for _, suite := range []dsaACVPSuite{
		{"ML-DSA-keyGen-FIPS204.json", dsaACVPKeyGen, 3, 75, 25},
		{"ML-DSA-sigGen-FIPS204.json", dsaACVPSigGen, 24, 360, 15},
		{"ML-DSA-sigGen-FIPS204-tr1.json", dsaACVPSigGenTrial, 48, 720, 15},
		{"ML-DSA-sigVer-FIPS204.json", dsaACVPSigVer, 12, 180, 15},
	} {
		t.Run(suite.name, func(t *testing.T) {
			t.Parallel()
			runDSAACVPSuite(t, suite)
		})
	}
}

func runDSAACVPSuite(t *testing.T, suite dsaACVPSuite) {
	t.Helper()
	groups := acvptest.Load[dsaACVPGroup](t, suite.name)
	if len(groups) != suite.groups {
		t.Fatalf("got %d groups, want %d", len(groups), suite.groups)
	}
	seen := make(map[dsaACVPGroupKey]bool, suite.groups)
	next := 1
	for i, group := range groups {
		if group.ID != i+1 || len(group.Tests) != suite.perGroup || group.TestType != "AFT" {
			t.Fatalf("group %d: got %d %s cases, want group %d with %d AFT cases",
				group.ID, len(group.Tests), group.TestType, i+1, suite.perGroup)
		}
		key := dsaACVPGroupProfile(t, suite.op, group)
		if seen[key] {
			t.Fatalf("duplicate group %d: %+v", group.ID, key)
		}
		seen[key] = true
		checkDSAACVPCaseIDs(t, group, next)
		next += len(group.Tests)
		t.Run(fmt.Sprintf("tg%d/%s", group.ID, group.ParameterSet), func(t *testing.T) {
			t.Parallel()
			runDSAACVPGroup(t, suite.op, key, group.Tests)
		})
	}
	if next-1 != suite.cases {
		t.Fatalf("got %d cases, want %d", next-1, suite.cases)
	}
	t.Logf("%d cases", next-1)
}

func checkDSAACVPCaseIDs(t *testing.T, group dsaACVPGroup, first int) {
	t.Helper()
	for i, tc := range group.Tests {
		if want := first + i; tc.ID != want {
			t.Fatalf("group %d: tcId = %d, want %d", group.ID, tc.ID, want)
		}
	}
}

func dsaACVPParams(t *testing.T, name string) Parameters {
	t.Helper()
	switch name {
	case "ML-DSA-44":
		return MLDSA44()
	case "ML-DSA-65":
		return MLDSA65()
	case "ML-DSA-87":
		return MLDSA87()
	default:
		t.Fatalf("unknown parameter set %q", name)
		return Parameters{}
	}
}

type dsaACVPMode uint8

const (
	dsaACVPPure dsaACVPMode = iota + 1
	dsaACVPPreHash
	dsaACVPRawMessage
	dsaACVPExternalMu
)

func dsaACVPSignatureMode(t *testing.T, group dsaACVPGroup) dsaACVPMode {
	t.Helper()
	type spec struct {
		interfaceName, preHash string
		externalMu             bool
	}
	switch (spec{group.SignatureInterface, group.PreHash, group.ExternalMu}) {
	case spec{"external", "pure", false}:
		return dsaACVPPure
	case spec{"external", "preHash", false}:
		return dsaACVPPreHash
	case spec{"internal", "none", false}:
		return dsaACVPRawMessage
	case spec{"internal", "none", true}:
		return dsaACVPExternalMu
	default:
		t.Fatalf("unexpected signature interface %s/%s (externalMu=%t)",
			group.SignatureInterface, group.PreHash, group.ExternalMu)
		return 0
	}
}

type dsaACVPGroupKey struct {
	params              Parameters
	mode                dsaACVPMode
	seed, deterministic bool
}

func dsaACVPGroupProfile(t *testing.T, op dsaACVPOperation, group dsaACVPGroup) dsaACVPGroupKey {
	t.Helper()
	key := dsaACVPGroupKey{params: dsaACVPParams(t, group.ParameterSet)}
	if op != dsaACVPKeyGen {
		key.mode = dsaACVPSignatureMode(t, group)
	}
	if op == dsaACVPSigGen || op == dsaACVPSigGenTrial {
		if group.Deterministic == nil || group.CornerCase != "none" {
			t.Fatalf("unexpected signature generation group %d", group.ID)
		}
		key.deterministic = *group.Deterministic
	}
	key.seed = dsaACVPUsesSeed(t, op, group.KeyFormat)
	return key
}

func dsaACVPUsesSeed(t *testing.T, op dsaACVPOperation, format string) bool {
	t.Helper()
	if op == dsaACVPSigGenTrial {
		if format != "seed" && format != "expanded" {
			t.Fatalf("unexpected keyFormat %q", format)
		}
		return format == "seed"
	}
	if format != "" {
		t.Fatalf("unexpected keyFormat %q", format)
	}
	return false
}

func runDSAACVPGroup(t *testing.T, op dsaACVPOperation, key dsaACVPGroupKey, cases []dsaACVPCase) {
	t.Helper()
	positive := 0
	for _, tc := range cases {
		t.Run(fmt.Sprintf("tc%d", tc.ID), func(t *testing.T) {
			switch op {
			case dsaACVPKeyGen:
				checkDSAACVPKeyGen(t, key.params, tc)
			case dsaACVPSigVer:
				if checkDSAACVPSigVer(t, key, tc) {
					positive++
				}
			default:
				checkDSAACVPSigGen(t, key, tc)
			}
		})
	}
	if op == dsaACVPSigVer && positive != 3 {
		t.Fatalf("validated %d positive signature cases, want 3 of 15", positive)
	}
}

func checkDSAACVPKeyGen(t *testing.T, p Parameters, tc dsaACVPCase) {
	t.Helper()
	sk, err := NewPrivateKey(p, tc.Seed)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	checkDSAACVPKeyBytes(t, sk, tc)
}

func checkDSAACVPKeyBytes(t *testing.T, sk *PrivateKey, tc dsaACVPCase) {
	t.Helper()
	if !bytes.Equal(sk.PublicKey().Bytes(), tc.PK) {
		t.Fatal("public key mismatch")
	}
	expanded, err := sk.ExpandedBytes()
	if err != nil || !bytes.Equal(expanded, tc.SK) {
		t.Fatalf("expanded signing key mismatch: %v", err)
	}
}

func dsaACVPSigningKey(t *testing.T, key dsaACVPGroupKey, tc dsaACVPCase) *PrivateKey {
	t.Helper()
	var sk *PrivateKey
	var err error
	if key.seed {
		sk, err = NewPrivateKey(key.params, tc.Seed)
	} else {
		sk, err = NewPrivateKeyFromExpanded(key.params, tc.SK)
	}
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(sk.Destroy)
	checkDSAACVPKeyBytes(t, sk, tc)
	return sk
}

func checkDSAACVPSigGen(t *testing.T, key dsaACVPGroupKey, tc dsaACVPCase) {
	t.Helper()
	sk := dsaACVPSigningKey(t, key, tc)
	wantRnd := 32
	if key.deterministic {
		wantRnd = 0
	}
	if len(tc.Rnd) != wantRnd {
		t.Fatalf("rnd length = %d, want %d", len(tc.Rnd), wantRnd)
	}
	sig, err := signDSAACVP(t, sk, key, tc)
	if err != nil || !bytes.Equal(sig, tc.Signature) {
		t.Fatalf("signature mismatch: %v", err)
	}
}

func dsaACVPMessage(t *testing.T, mode dsaACVPMode, tc dsaACVPCase) ([]byte, *pqc.SignOptions) {
	t.Helper()
	if mode == dsaACVPExternalMu {
		return tc.Mu, &pqc.SignOptions{ExternalMu: true}
	}
	opts := &pqc.SignOptions{Context: string(tc.Context)}
	if mode == dsaACVPPreHash {
		opts.PreHash = acvptest.PreHash(t, tc.HashAlg)
		if opts.PreHash == pqc.PreHashNone {
			t.Fatal("missing hashAlg for preHash case")
		}
	}
	return tc.Message, opts
}

// The internal FIPS 204 interface takes M' as supplied, without the external
// mode/context prefix. Reuse the implementation's existing mu-level core.
func dsaACVPRawMu(tr *[MuSize]byte, message []byte) [MuSize]byte {
	var mu [MuSize]byte
	xof := sha3.NewSHAKE256()
	xof.Write(tr[:])
	xof.Write(message)
	xof.Read(mu[:])
	return mu
}

func signDSAACVP(t *testing.T, sk *PrivateKey, key dsaACVPGroupKey, tc dsaACVPCase) ([]byte, error) {
	t.Helper()
	if key.mode == dsaACVPRawMessage {
		return signDSAACVPRaw(sk, key, tc)
	}
	input, opts := dsaACVPMessage(t, key.mode, tc)
	if key.deterministic {
		return sk.SignDeterministic(input, opts)
	}
	return sk.SignMessage(bytes.NewReader(tc.Rnd), input, opts)
}

func signDSAACVPRaw(sk *PrivateKey, key dsaACVPGroupKey, tc dsaACVPCase) ([]byte, error) {
	spec, err := key.params.spec()
	if err != nil {
		return nil, err
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	mu := dsaACVPRawMu(&sk.expanded.tr, tc.Message)
	return sk.signMuCleanroomLocked(spec, bytes.NewReader(tc.Rnd), &mu, key.deterministic)
}

func checkDSAACVPSigVer(t *testing.T, key dsaACVPGroupKey, tc dsaACVPCase) bool {
	t.Helper()
	if tc.TestPassed == nil {
		t.Fatal("missing testPassed")
	}
	pk, err := NewPublicKey(key.params, tc.PK)
	if err != nil {
		t.Fatal(err)
	}
	err = verifyDSAACVP(t, pk, key.mode, tc)
	if *tc.TestPassed {
		if err != nil {
			t.Fatalf("valid signature rejected: %v", err)
		}
	} else if !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("verification returned %v, want ErrInvalidSignature (%s)", err, tc.Reason)
	}
	return *tc.TestPassed
}

func verifyDSAACVP(t *testing.T, pk *PublicKey, mode dsaACVPMode, tc dsaACVPCase) error {
	t.Helper()
	if mode == dsaACVPRawMessage {
		spec, err := pk.params.spec()
		if err != nil {
			return err
		}
		mu := dsaACVPRawMu(&pk.tr, tc.Message)
		return checkMuVerify(spec, pk, &mu, tc.Signature)
	}
	input, opts := dsaACVPMessage(t, mode, tc)
	return Verify(pk, input, tc.Signature, opts)
}
