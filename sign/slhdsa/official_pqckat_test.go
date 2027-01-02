//go:build pqckat

package slhdsa

import (
	"bytes"
	"errors"
	"fmt"
	"io"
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
	sk, err := p.ImportSeed(slices.Concat(v.SKSeed, v.SKPrf, v.PKSeed))
	if err != nil {
		t.Fatalf("keyGen %d: %v", v.TCID, err)
	}
	defer sk.Destroy()
	raw, err := sk.ExportExpanded()
	if err != nil || !bytes.Equal(raw, v.SK) {
		t.Fatalf("keyGen %d private key mismatch: %v", v.TCID, err)
	}
	pub, err := sk.PublicKey().ExportRaw()
	if err != nil || !bytes.Equal(pub, v.PK) {
		t.Fatalf("keyGen %d public key mismatch: %v", v.TCID, err)
	}
}

func (g *slhProjection) bindVector(t *testing.T, p Parameters, v *slhVector) Parameters {
	t.Helper()
	if g.SignatureInterface != "external" {
		t.Fatalf("unexpected interface %q", g.SignatureInterface)
	}
	ph := acvptest.PreHash(t, v.HashAlg)
	if (g.PreHash == "pure" && ph != pqc.PreHashNone) || (g.PreHash == "preHash" && ph == pqc.PreHashNone) {
		t.Fatalf("invalid hash for tcId %d", v.TCID)
	}
	p, err := p.WithPreHash(ph)
	if err != nil {
		t.Fatalf("tcId %d: %v", v.TCID, err)
	}
	return p
}

type vectorEntropy []byte

func (r vectorEntropy) GenerateRandom(dst []byte) error {
	if len(dst) != len(r) {
		return io.ErrUnexpectedEOF
	}
	copy(dst, r)
	return nil
}

func (g *slhProjection) signVector(t *testing.T, p Parameters, v *slhVector) []byte {
	t.Helper()
	if g.SignatureInterface != "internal" {
		p = g.bindVector(t, p, v)
	}
	sk, err := p.ImportExpandedKey(v.SK)
	if err != nil {
		t.Fatalf("tcId %d: %v", v.TCID, err)
	}
	defer sk.Destroy()
	pub, err := sk.PublicKey().ExportRaw()
	if err != nil || !bytes.Equal(pub, v.PK) {
		t.Fatalf("tcId %d: wrong public key: %v", v.TCID, err)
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
	opts := Options{Context: string(v.Context)}
	var sig []byte
	if g.Deterministic {
		sig, err = sk.SignDeterministicWithOptions(v.Message, opts)
	} else {
		opts.RNG = vectorEntropy(v.AdditionalRandomness)
		sig, err = sk.SignWithOptions(v.Message, opts)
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
	pk, err := g.bindVector(t, p, v).ImportPublicKey(v.PK)
	if err != nil {
		t.Fatalf("tcId %d: %v", v.TCID, err)
	}
	err = pk.VerifyContext(v.Message, v.Signature, string(v.Context))
	if err != nil && !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("sigVer tcId %d: %v", v.TCID, err)
	}
	return err == nil
}
