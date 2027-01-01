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
	"gosuda.org/pqc/internal/prehash"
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
	sk, err := p.ImportSeed(tc.Seed)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	checkDSAACVPKeyBytes(t, sk, tc)
}

func checkDSAACVPKeyBytes(t *testing.T, sk *PrivateKey, tc dsaACVPCase) {
	t.Helper()
	pk, err := sk.PublicKey().ExportRaw()
	if err != nil || !bytes.Equal(pk, tc.PK) {
		t.Fatalf("public key mismatch: %v", err)
	}
	expanded, err := sk.ExportExpanded()
	if err != nil || !bytes.Equal(expanded, tc.SK) {
		t.Fatalf("expanded signing key mismatch: %v", err)
	}
}

func dsaACVPSigningKey(t *testing.T, key dsaACVPGroupKey, tc dsaACVPCase) *PrivateKey {
	t.Helper()
	var sk *PrivateKey
	var err error
	if key.seed {
		sk, err = key.params.ImportSeed(tc.Seed)
	} else {
		sk, err = key.params.ImportExpandedKey(tc.SK)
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

func dsaACVPDigest(t *testing.T, tc dsaACVPCase) pqc.Digest {
	t.Helper()
	ph := acvptest.PreHash(t, tc.HashAlg)
	var buf [64]byte
	sum, err := prehash.Sum(&buf, ph, tc.Message)
	if err != nil {
		t.Fatal(err)
	}
	digest, err := pqc.NewDigest(ph, sum)
	if err != nil {
		t.Fatal(err)
	}
	return digest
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

type acvpRandom []byte

func (r acvpRandom) GenerateRandom(dst []byte) error {
	if len(r) != len(dst) {
		return fmt.Errorf("unexpected entropy request: got %d, want %d", len(dst), len(r))
	}
	copy(dst, r)
	return nil
}

func signDSAACVP(t *testing.T, sk *PrivateKey, key dsaACVPGroupKey, tc dsaACVPCase) ([]byte, error) {
	t.Helper()
	opts := Options{}
	if !key.deterministic {
		opts.RNG = acvpRandom(tc.Rnd)
	}
	switch key.mode {
	case dsaACVPRawMessage:
		mu := dsaACVPRawMu(&sk.pub.tr, tc.Message)
		return signDSAACVPMu(sk, key, mu[:], opts)
	case dsaACVPExternalMu:
		return signDSAACVPMu(sk, key, tc.Mu, opts)
	case dsaACVPPreHash:
		digest := dsaACVPDigest(t, tc)
		opts.Context = string(tc.Context)
		if key.deterministic {
			return sk.SignDigestDeterministicWithOptions(digest, opts)
		}
		return sk.SignDigestWithOptions(digest, opts)
	default:
		opts.Context = string(tc.Context)
		if key.deterministic {
			return sk.SignDeterministicWithOptions(tc.Message, opts)
		}
		return sk.SignWithOptions(tc.Message, opts)
	}
}

func signDSAACVPMu(sk *PrivateKey, key dsaACVPGroupKey, mu []byte, opts Options) ([]byte, error) {
	if key.deterministic {
		return sk.SignExternalMuDeterministic(mu)
	}
	return sk.SignExternalMuWithOptions(mu, opts)
}

func checkDSAACVPSigVer(t *testing.T, key dsaACVPGroupKey, tc dsaACVPCase) bool {
	t.Helper()
	if tc.TestPassed == nil {
		t.Fatal("missing testPassed")
	}
	pk, err := key.params.ImportPublicKey(tc.PK)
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
	switch mode {
	case dsaACVPRawMessage:
		mu := dsaACVPRawMu(&pk.tr, tc.Message)
		return pk.VerifyExternalMu(mu[:], tc.Signature)
	case dsaACVPExternalMu:
		return pk.VerifyExternalMu(tc.Mu, tc.Signature)
	case dsaACVPPreHash:
		return pk.VerifyDigestContext(dsaACVPDigest(t, tc), tc.Signature, string(tc.Context))
	default:
		return pk.VerifyContext(tc.Message, tc.Signature, string(tc.Context))
	}
}
