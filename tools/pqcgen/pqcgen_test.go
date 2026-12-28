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
	for _, k := range append(buildPhase3RootKernels(), buildPhase3ConservativeKernels()...) {
		if err := ir.CheckPreconditions(k); err != nil {
			t.Fatalf("Phase 3 kernel %s failed preconditions: %v", k.Name, err)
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
		{
			name: "mul64-non-u64-arg",
			k: ir.Kernel{
				Name: "Bad", Package: "p",
				Params: []ir.Param{{Name: "a", Type: ir.TypeI64}, {Name: "b", Type: ir.TypeU64}},
				Body:   []ir.Inst{{Dst: "hi", Dst2: "lo", Op: ir.OpMul64, Type: ir.TypeU64, Args: []string{"a", "b"}}},
			},
		},
		{
			name: "mul64-dup-dst2",
			k: ir.Kernel{
				Name: "Bad", Package: "p",
				Params: []ir.Param{{Name: "a", Type: ir.TypeU64}, {Name: "b", Type: ir.TypeU64}},
				Body:   []ir.Inst{{Dst: "hi", Dst2: "hi", Op: ir.OpMul64, Type: ir.TypeU64, Args: []string{"a", "b"}}},
			},
		},
		{
			name: "mul64-redef-dst2",
			k: ir.Kernel{
				Name: "Bad", Package: "p",
				Params: []ir.Param{{Name: "a", Type: ir.TypeU64}, {Name: "b", Type: ir.TypeU64}},
				Body:   []ir.Inst{{Dst: "hi", Dst2: "a", Op: ir.OpMul64, Type: ir.TypeU64, Args: []string{"a", "b"}}},
			},
		},
		{
			name: "non-mul64-dst2",
			k: ir.Kernel{
				Name: "Bad", Package: "p",
				Params: []ir.Param{{Name: "a", Type: ir.TypeU64}, {Name: "b", Type: ir.TypeU64}},
				Body:   []ir.Inst{{Dst: "hi", Dst2: "lo", Op: ir.OpAdd, Type: ir.TypeU64, Args: []string{"a", "b"}}},
			},
		},
		{
			name: "blank-param",
			k: ir.Kernel{
				Name: "Bad", Package: "p",
				Params: []ir.Param{{Name: "_", Type: ir.TypeU64}},
			},
		},
		{
			name: "blank-dst",
			k: ir.Kernel{
				Name: "Bad", Package: "p",
				Params: []ir.Param{{Name: "a", Type: ir.TypeU64}, {Name: "b", Type: ir.TypeU64}},
				Body:   []ir.Inst{{Dst: "_", Op: ir.OpMul64, Type: ir.TypeU64, Args: []string{"a", "b"}}},
			},
		},
		{
			name: "blank-dst2",
			k: ir.Kernel{
				Name: "Bad", Package: "p",
				Params: []ir.Param{{Name: "a", Type: ir.TypeU64}, {Name: "b", Type: ir.TypeU64}},
				Body:   []ir.Inst{{Dst: "hi", Dst2: "_", Op: ir.OpMul64, Type: ir.TypeU64, Args: []string{"a", "b"}}},
			},
		},
	}
	for _, tc := range invalidCases {
		if err := ir.CheckPreconditions(tc.k); err == nil {
			t.Fatalf("invalid kernel %s unexpectedly passed", tc.name)
		}
	}
}

func TestOpMul64Emission(t *testing.T) {
	k := buildSNTRUPNTTMontMul()
	src, err := emit.PureGo("kernels", []ir.Kernel{k})
	if err != nil {
		t.Fatalf("emit PureGo(SNTRUPNTTMontMul): %v", err)
	}
	text := string(src)
	for _, want := range []string{
		`import "math/bits"`,
		"hi, lo := bits.Mul64(a, b)",
		"mHi, _ := bits.Mul64(m, p)",
	} {
		if !bytes.Contains(src, []byte(want)) {
			t.Fatalf("emitted PureGo missing %q:\n%s", want, text)
		}
	}

	kUnsafe := k
	kUnsafe.EmitUnsafe = true
	unsafeSrc, err := emit.UnsafeLE("kernels", []ir.Kernel{kUnsafe})
	if err != nil {
		t.Fatalf("emit UnsafeLE(EmitUnsafe+OpMul64): %v", err)
	}
	for _, want := range []string{`"math/bits"`, `"unsafe"`, "hi, lo := bits.Mul64(a, b)"} {
		if !bytes.Contains(unsafeSrc, []byte(want)) {
			t.Fatalf("emitted UnsafeLE missing %q:\n%s", want, string(unsafeSrc))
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
	p2Pure := mustEmit(t, "PureGo phase2", func() ([]byte, error) { return emit.PureGo("kernels", buildPhase2ConservativeKernels()) })
	p3All := append(buildPhase3RootKernels(), buildPhase3ConservativeKernels()...)
	p3Pure := mustEmit(t, "PureGo phase3", func() ([]byte, error) { return emit.PureGo("kernels", p3All) })

	repoRoot := filepath.Join("..", "..")
	checks := []struct {
		path string
		want []byte
	}{
		{filepath.Join(repoRoot, "internal", "kernels", "mvp_purego_gen.go"), pure1},
		{filepath.Join(repoRoot, "internal", "kernels", "mvp_unsafe_le_gen.go"), unsafeSrc},
		{filepath.Join(repoRoot, "internal", "kernels", "mvp_fallback_gen.go"), fallbackSrc},
		{filepath.Join(repoRoot, "internal", "kernels", "x448_purego_gen.go"), x448Pure},
		{filepath.Join(repoRoot, "internal", "kernels", "phase2_purego_gen.go"), p2Pure},
		{filepath.Join(repoRoot, "internal", "kernels", "phase3_gen.go"), p3Pure},
		{filepath.Join(repoRoot, "internal", "keccak", "perm4x_arm64_gen.s"), emit.KeccakARM64SHA3Asm()},
		{filepath.Join(repoRoot, "internal", "keccak", "perm4x_amd64_gen.s"), emit.KeccakAMD64AVX2Asm()},
		{filepath.Join(repoRoot, "internal", "kernels", "ntt_arm64_gen.s"), emit.NTTARM64NEONAsm()},
		{filepath.Join(repoRoot, "internal", "kernels", "ntt_amd64_gen.s"), emit.NTTAMD64AVX2Asm()},
		{filepath.Join(repoRoot, "internal", "kernels", "x448_arm64_gen.s"), emit.X448ARM64Asm()},
		{filepath.Join(repoRoot, "internal", "kernels", "x448_amd64_gen.s"), emit.X448AMD64Asm()},
		{filepath.Join(repoRoot, "internal", "kernels", "phase2_arm64_gen.s"), emit.Phase2ARM64Asm()},
		{filepath.Join(repoRoot, "internal", "kernels", "phase2_amd64_gen.s"), emit.Phase2AMD64Asm()},
		{filepath.Join(repoRoot, "aead", "aegis256", "aes_arm64_gen.s"), emit.AEGISARM64CryptoAsm()},
		{filepath.Join(repoRoot, "aead", "aegis256", "aes_amd64_gen.s"), emit.AEGISAMD64AESNIAsm()},
	}
	for _, c := range checks {
		assertFileMatches(t, c.path, c.want)
	}
	verifyIRFreshness(t, repoRoot, kernels)
	verifyProtocolFreshness(t, repoRoot)
}

func verifyProtocolFreshness(t *testing.T, repoRoot string) {
	t.Helper()
	loaded, err := loadAllProtocolSpecs(filepath.Join(repoRoot, "spec", "protocol"))
	if err != nil {
		t.Fatalf("loadAllProtocolSpecs: %v", err)
	}

	goFiles, err := emitAllProtocolGoFiles(loaded)
	if err != nil {
		t.Fatalf("emitAllProtocolGoFiles: %v", err)
	}
	for _, f := range goFiles {
		assertFileMatches(t, filepath.Join(repoRoot, f.relPath), f.data)
	}

	arts, err := emit.ProVerifModels(loaded.scenarios, loaded.domainSet())
	if err != nil {
		t.Fatalf("ProVerifModels: %v", err)
	}
	pvDir := filepath.Join(repoRoot, "verify", "proverif", "generated")
	for _, a := range arts {
		assertFileMatches(t, filepath.Join(pvDir, a.Filename), a.Content)
	}
	assertFileMatches(t, filepath.Join(pvDir, "manifest.txt"), emit.ProVerifManifest(arts))
	verifyCryptoVerifFreshness(t, repoRoot, loaded)
}

func verifyCryptoVerifFreshness(t *testing.T, repoRoot string, loaded loadedProtocolSet) {
	t.Helper()
	cvArts, err := emit.CryptoVerifModels(loaded.pqsSpec.Domains)
	if err != nil {
		t.Fatalf("CryptoVerifModels: %v", err)
	}
	cvDir := filepath.Join(repoRoot, "verify", "cryptoverif", "generated")
	for _, a := range cvArts {
		assertFileMatches(t, filepath.Join(cvDir, a.Filename), a.Content)
	}
	assertFileMatches(t, filepath.Join(cvDir, "manifest.txt"), emit.CryptoVerifManifest(cvArts))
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
