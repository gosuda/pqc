//go:build pqckat

package slhdsa

import (
	"bytes"
	"errors"
	"fmt"
	"slices"
	"strings"
	"sync/atomic"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/acvptest"
)

type slhProjection struct {
	TgID                                      int `json:"tgId"`
	ParameterSet, SignatureInterface, PreHash string
	Deterministic                             bool
	Tests                                     []slhVector
}

type slhVector struct {
	TCID                                              int `json:"tcId"`
	Deferred                                          bool
	SKSeed, SKPrf, PKSeed, SK, PK                     acvptest.Hex
	Message, Context, AdditionalRandomness, Signature acvptest.Hex
	HashAlg                                           string
	TestPassed                                        *bool
}

type slhCorpus struct {
	mode, revision     string
	total, unsupported int
}

func TestOfficialSLHDSA(t *testing.T) {
	for _, c := range []slhCorpus{
		{"keyGen", "FIPS205", 120, 0},
		{"keyGen", "FIPS205-tr1", 150, 30},
		{"sigGen", "FIPS205", 624, 0},
		{"sigGen", "FIPS205-tr1", 936, 312},
		{"sigVer", "FIPS205", 504, 0},
		{"sigVer", "FIPS205-tr1", 756, 252},
	} {
		name := "SLH-DSA-" + c.mode + "-" + c.revision + ".json"
		t.Run(name, func(t *testing.T) {
			groups := acvptest.Load[slhProjection](t, name)
			checkSLHInventory(t, groups, c)
			var executed, accepted atomic.Int32
			t.Cleanup(func() {
				if int(executed.Load()) != c.total-c.unsupported || c.mode == "sigVer" && accepted.Load() != 72 {
					t.Fatalf("unexpected execution count %d or accepted signatures %d", executed.Load(), accepted.Load())
				}
				t.Logf("%d executed cases", executed.Load())
			})
			for i := range groups {
				g := &groups[i]
				if strings.HasSuffix(g.ParameterSet, "-24") {
					continue
				}
				p := slhVectorParams(t, g.ParameterSet)
				t.Run(fmt.Sprintf("%s/%d", g.ParameterSet, g.TgID), func(t *testing.T) {
					t.Parallel()
					for j := range g.Tests {
						g.checkVector(t, p, c.mode, &g.Tests[j])
						executed.Add(1)
						if c.mode == "sigVer" && *g.Tests[j].TestPassed {
							accepted.Add(1)
						}
					}
				})
			}
		})
	}
}

func checkSLHInventory(t *testing.T, groups []slhProjection, corpus slhCorpus) {
	t.Helper()
	seen := make(map[int]bool, corpus.total)
	omitted := 0
	for _, g := range groups {
		if len(g.Tests) == 0 {
			t.Fatalf("empty group %d", g.TgID)
		}
		if strings.HasSuffix(g.ParameterSet, "-24") {
			omitted += len(g.Tests)
		}
		g.register(t, seen, corpus.total)
	}
	if len(seen) != corpus.total || omitted != corpus.unsupported {
		t.Fatalf("corpus count %d, -24 exclusions %d, want %d/%d", len(seen), omitted, corpus.total, corpus.unsupported)
	}
	t.Logf("%d cases, %d unsupported tr1 -24 cases", len(seen)-omitted, omitted)
}

func (g *slhProjection) register(t *testing.T, seen map[int]bool, total int) {
	t.Helper()
	for i := range g.Tests {
		v := &g.Tests[i]
		if v.TCID < 1 || v.TCID > total || seen[v.TCID] || v.Deferred {
			t.Fatalf("bad tcId %d", v.TCID)
		}
		seen[v.TCID] = true
	}
}

func slhVectorParams(t *testing.T, name string) Parameters {
	t.Helper()
	for id := paramSHA2_128s; id <= paramSHAKE_256f; id++ {
		p := Parameters{id: id}
		if p.String() == name {
			return p
		}
	}
	t.Fatalf("unknown SLH-DSA parameter set %q", name)
	return Parameters{}
}

func (g *slhProjection) checkVector(t *testing.T, p Parameters, mode string, v *slhVector) {
	t.Helper()
	if mode == "keyGen" {
		v.checkKey(t, p)
		return
	}
	if mode == "sigGen" {
		got := g.signVector(t, p, v)
		if !bytes.Equal(got, v.Signature) {
			t.Fatalf("sigGen %d signature mismatch", v.TCID)
		}
		return
	}
	if v.TestPassed == nil || g.verifyVector(t, p, v) != *v.TestPassed {
		t.Fatalf("sigVer %d result mismatch", v.TCID)
	}
}

func (v *slhVector) checkKey(t *testing.T, p Parameters) {
	t.Helper()
	sk, err := NewPrivateKey(p, slices.Concat(v.SKSeed, v.SKPrf, v.PKSeed))
	if err != nil {
		t.Fatalf("keyGen %d: %v", v.TCID, err)
	}
	defer sk.Destroy()
	raw, err := sk.ExpandedBytes()
	if err != nil || !bytes.Equal(raw, v.SK) || !bytes.Equal(sk.PublicKey().Bytes(), v.PK) {
		t.Fatalf("keyGen %d mismatch: %v", v.TCID, err)
	}
}

func (g *slhProjection) options(t *testing.T, v *slhVector) *pqc.SignOptions {
	t.Helper()
	if g.SignatureInterface != "external" {
		t.Fatalf("unexpected interface %q", g.SignatureInterface)
	}
	ph := acvptest.PreHash(t, v.HashAlg)
	if (g.PreHash == "pure" && ph != pqc.PreHashNone) || (g.PreHash == "preHash" && ph == pqc.PreHashNone) {
		t.Fatalf("invalid hash for tcId %d", v.TCID)
	}
	return &pqc.SignOptions{Context: string(v.Context), PreHash: ph}
}

func (g *slhProjection) signVector(t *testing.T, p Parameters, v *slhVector) []byte {
	t.Helper()
	sk, err := NewPrivateKeyFromExpanded(p, v.SK)
	if err != nil {
		t.Fatalf("tcId %d: %v", v.TCID, err)
	}
	defer sk.Destroy()
	if !bytes.Equal(sk.PublicKey().Bytes(), v.PK) {
		t.Fatalf("tcId %d: wrong public key", v.TCID)
	}
	if g.SignatureInterface == "internal" {
		spec, _ := p.spec()
		opt := v.AdditionalRandomness
		if g.Deterministic {
			opt = v.PK[:spec.n]
		}
		if len(opt) != spec.n {
			t.Fatalf("tcId %d: wrong optRand size", v.TCID)
		}
		sig := make([]byte, spec.sigSize)
		signInternal(spec, slhSignArgs{sk: v.SK, optRand: opt, msg: v.Message}, sig)
		return sig
	}
	opts := g.options(t, v)
	var sig []byte
	if g.Deterministic {
		sig, err = sk.SignDeterministic(v.Message, opts)
	} else {
		sig, err = sk.SignMessage(bytes.NewReader(v.AdditionalRandomness), v.Message, opts)
	}
	if err != nil {
		t.Fatalf("sigGen tcId %d: %v", v.TCID, err)
	}
	return sig
}

func (g *slhProjection) verifyVector(t *testing.T, p Parameters, v *slhVector) bool {
	t.Helper()
	if g.SignatureInterface == "internal" {
		spec, _ := p.spec()
		return verifyInternal(spec, v.PK, v.Signature, [2][]byte{nil, v.Message})
	}
	pk, err := NewPublicKey(p, v.PK)
	if err != nil {
		t.Fatalf("tcId %d: %v", v.TCID, err)
	}
	err = Verify(pk, v.Message, v.Signature, g.options(t, v))
	if err != nil && !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("sigVer tcId %d: %v", v.TCID, err)
	}
	return err == nil
}
