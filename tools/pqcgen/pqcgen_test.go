package main

import (
	"bytes"
	"os"
	"path/filepath"
	"testing"

	"gosuda.org/pqc/tools/pqcgen/emit"
	"gosuda.org/pqc/tools/pqcgen/ir"
)

func TestIRPreconditionsValidAndInvalid(t *testing.T) {
	for _, k := range buildMVPPhase0Kernels() {
		if err := ir.CheckPreconditions(k); err != nil {
			t.Fatalf("MVP kernel %s failed preconditions: %v", k.Name, err)
		}
	}

	invalidCases := []struct {
		name string
		k    ir.Kernel
	}{
		{
			name: "bad-arity",
			k: ir.Kernel{
				Name: "Bad", Package: "p",
				Params: []ir.Param{{Name: "a", Type: ir.TypeI32}},
				Body:   []ir.Inst{{Dst: "x", Op: ir.OpAdd, Type: ir.TypeI32, Args: []string{"a"}}},
			},
		},
		{
			name: "ashr-on-unsigned",
			k: ir.Kernel{
				Name: "Bad", Package: "p",
				Params: []ir.Param{{Name: "a", Type: ir.TypeU32}},
				Body:   []ir.Inst{{Dst: "x", Op: ir.OpAShr, Type: ir.TypeU32, Args: []string{"a"}, Imm: 1}},
			},
		},
		{
			name: "lshr-on-signed",
			k: ir.Kernel{
				Name: "Bad", Package: "p",
				Params: []ir.Param{{Name: "a", Type: ir.TypeI32}},
				Body:   []ir.Inst{{Dst: "x", Op: ir.OpLShr, Type: ir.TypeI32, Args: []string{"a"}, Imm: 1}},
			},
		},
		{
			name: "oob-load",
			k: ir.Kernel{
				Name: "Bad", Package: "p",
				Params: []ir.Param{{Name: "a", Type: ir.TypePtr8U64}},
				Body:   []ir.Inst{{Dst: "x", Op: ir.OpLoad, Type: ir.TypeU64, Args: []string{"a"}, Idx: 8}},
			},
		},
		{
			name: "bad-disjoint",
			k: ir.Kernel{
				Name: "Bad", Package: "p",
				Params:   []ir.Param{{Name: "a", Type: ir.TypeI32}, {Name: "b", Type: ir.TypeI32}},
				Disjoint: [][2]string{{"a", "b"}},
			},
		},
	}
	for _, tc := range invalidCases {
		if err := ir.CheckPreconditions(tc.k); err == nil {
			t.Fatalf("invalid kernel %s unexpectedly passed", tc.name)
		}
	}
}

func mustEmit(t *testing.T, label string, fn func() ([]byte, error)) []byte {
	t.Helper()
	src, err := fn()
	if err != nil {
		t.Fatalf("%s: %v", label, err)
	}
	return src
}

func assertFileMatches(t *testing.T, path string, want []byte) {
	t.Helper()
	got, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read %s: %v", path, err)
	}
	if !bytes.Equal(got, want) {
		t.Fatalf("%s is stale compared to pqcgen output", path)
	}
}

func mustLoadProtocolSpec(t *testing.T, repoRoot, filename string) ProtocolSpec {
	t.Helper()
	raw, err := os.ReadFile(filepath.Join(repoRoot, "spec", "protocol", filename))
	if err != nil {
		t.Fatalf("read %s: %v", filename, err)
	}
	spec, err := parseProtocolYAML(raw)
	if err != nil {
		t.Fatalf("parse %s: %v", filename, err)
	}
	return spec
}

func TestEmitterDeterminismAndFreshness(t *testing.T) {
	kernels := buildMVPPhase0Kernels()
	pure1 := mustEmit(t, "PureGo", func() ([]byte, error) { return emit.PureGo("kernels", kernels) })
	pure2 := mustEmit(t, "PureGo repeat", func() ([]byte, error) { return emit.PureGo("kernels", kernels) })
	if !bytes.Equal(pure1, pure2) {
		t.Fatal("PureGo emission is non-deterministic")
	}

	unsafeSrc := mustEmit(t, "UnsafeLE", func() ([]byte, error) { return emit.UnsafeLE("kernels", kernels) })
	fallbackSrc := mustEmit(t, "DispatchFallback", func() ([]byte, error) { return emit.DispatchFallback("kernels", kernels) })
	x448Pure := mustEmit(t, "PureGo x448", func() ([]byte, error) { return emit.PureGo("kernels", buildRootX448Kernels()) })

	repoRoot := filepath.Join("..", "..")
	checks := []struct {
		path string
		want []byte
	}{
		{filepath.Join(repoRoot, "internal", "kernels", "mvp_purego_gen.go"), pure1},
		{filepath.Join(repoRoot, "internal", "kernels", "mvp_unsafe_le_gen.go"), unsafeSrc},
		{filepath.Join(repoRoot, "internal", "kernels", "mvp_fallback_gen.go"), fallbackSrc},
		{filepath.Join(repoRoot, "internal", "kernels", "x448_purego_gen.go"), x448Pure},
		{filepath.Join(repoRoot, "internal", "keccak", "perm4x_arm64_gen.s"), emit.KeccakARM64SHA3Asm()},
		{filepath.Join(repoRoot, "internal", "keccak", "perm4x_amd64_gen.s"), emit.KeccakAMD64AVX2Asm()},
		{filepath.Join(repoRoot, "internal", "kernels", "ntt_arm64_gen.s"), emit.NTTARM64NEONAsm()},
		{filepath.Join(repoRoot, "internal", "kernels", "ntt_amd64_gen.s"), emit.NTTAMD64AVX2Asm()},
		{filepath.Join(repoRoot, "internal", "kernels", "x448_arm64_gen.s"), emit.X448ARM64Asm()},
		{filepath.Join(repoRoot, "internal", "kernels", "x448_amd64_gen.s"), emit.X448AMD64Asm()},
		{filepath.Join(repoRoot, "conservative", "internal", "kernels", "phase2_arm64_gen.s"), emit.Phase2ARM64Asm()},
		{filepath.Join(repoRoot, "conservative", "internal", "kernels", "phase2_amd64_gen.s"), emit.Phase2AMD64Asm()},
	}
	for _, c := range checks {
		assertFileMatches(t, c.path, c.want)
	}
	verifyIRFreshness(t, repoRoot, kernels)
	verifyProtocolFreshness(t, repoRoot)
}

func verifyProtocolFreshness(t *testing.T, repoRoot string) {
	t.Helper()
	iesSpec := mustLoadProtocolSpec(t, repoRoot, "cascade_ies.yml")
	pqsSpec := mustLoadProtocolSpec(t, repoRoot, "cascade_pqs.yml")

	wantIES := mustEmit(t, "CascadeIESGo", func() ([]byte, error) { return emit.CascadeIESGo(iesSpec.Domains) })
	wantPQS := mustEmit(t, "CascadePQSGo", func() ([]byte, error) { return emit.CascadePQSGo(pqsSpec.Domains) })
	assertFileMatches(t, filepath.Join(repoRoot, "internal", "cascade", "cascade_gen.go"), wantIES)
	assertFileMatches(t, filepath.Join(repoRoot, "exp", "cascade", "protocol_gen.go"), wantPQS)

	allScenarios := append(append([]string(nil), iesSpec.SecurityScenarios...), pqsSpec.SecurityScenarios...)
	arts, err := emit.ProVerifModels(allScenarios)
	if err != nil {
		t.Fatalf("ProVerifModels: %v", err)
	}
	assertFileMatches(t, filepath.Join(repoRoot, "verify", "proverif", "generated", "manifest.txt"), emit.ProVerifManifest(arts))
}

func verifyIRFreshness(t *testing.T, repoRoot string, kernels []ir.Kernel) {
	t.Helper()
	for _, k := range kernels {
		want, err := k.MarshalCanonical()
		if err != nil {
			t.Fatalf("marshal %s: %v", k.Name, err)
		}
		assertFileMatches(t, filepath.Join(repoRoot, "verify", "ir", k.Name+".ir.json"), want)
	}
}
