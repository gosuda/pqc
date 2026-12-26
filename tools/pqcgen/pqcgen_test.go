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

func TestEmitterDeterminismAndFreshness(t *testing.T) {
	kernels := buildMVPPhase0Kernels()
	pure1, err := emit.PureGo("kernels", kernels)
	if err != nil {
		t.Fatalf("PureGo: %v", err)
	}
	pure2, err := emit.PureGo("kernels", kernels)
	if err != nil {
		t.Fatalf("PureGo repeat: %v", err)
	}
	if !bytes.Equal(pure1, pure2) {
		t.Fatal("PureGo emission is non-deterministic")
	}

	unsafeSrc, err := emit.UnsafeLE("kernels", kernels)
	if err != nil {
		t.Fatalf("UnsafeLE: %v", err)
	}
	fallbackSrc, err := emit.DispatchFallback("kernels", kernels)
	if err != nil {
		t.Fatalf("DispatchFallback: %v", err)
	}

	x448Pure, err := emit.PureGo("kernels", buildRootX448Kernels())
	if err != nil {
		t.Fatalf("PureGo x448: %v", err)
	}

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
		got, err := os.ReadFile(c.path)
		if err != nil {
			t.Fatalf("read %s: %v", c.path, err)
		}
		if !bytes.Equal(got, c.want) {
			t.Fatalf("%s is stale compared to pqcgen output", c.path)
		}
	}
	verifyIRFreshness(t, repoRoot, kernels)
}

func verifyIRFreshness(t *testing.T, repoRoot string, kernels []ir.Kernel) {
	t.Helper()
	for _, k := range kernels {
		want, err := k.MarshalCanonical()
		if err != nil {
			t.Fatalf("marshal %s: %v", k.Name, err)
		}
		p := filepath.Join(repoRoot, "verify", "ir", k.Name+".ir.json")
		got, err := os.ReadFile(p)
		if err != nil {
			t.Fatalf("read %s: %v", p, err)
		}
		if !bytes.Equal(got, want) {
			t.Fatalf("%s is stale compared to pqcgen IR", p)
		}
	}
}
