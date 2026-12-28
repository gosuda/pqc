package verify_test

import (
	"context"
	"os"
	"path/filepath"
	"testing"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"

	"gosuda.org/pqc/tools/pqctv/verify"
)

func TestBitopsConsManifest(t *testing.T) {
	repoRoot, err := filepath.Abs(filepath.Join("..", "..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	manifestPath := filepath.Join(repoRoot, "verify", "pqctv_cons_bitops.yml")
	rep, err := verify.VerifyManifestFile(context.Background(), repoRoot, manifestPath, verify.VerifyOptions{})
	if err != nil {
		t.Fatalf("VerifyManifestFile(pqctv_cons_bitops.yml) failed: %v", err)
	}
	if rep.CheckedKernels != 10 || rep.CheckedTargets != 5 || rep.EmittedQueries != 100 || rep.CHarnessIRPath != "" {
		t.Fatalf("unexpected conservative bitops report: %+v", rep)
	}
}

func TestBitopsConsConcreteOraclesAndSMT(t *testing.T) {
	repoRoot, err := filepath.Abs(filepath.Join("..", "..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	manifestPath := filepath.Join(repoRoot, "verify", "pqctv_cons_bitops.yml")
	m, err := verify.ParseManifest(manifestPath)
	if err != nil {
		t.Fatalf("ParseManifest: %v", err)
	}
	specSMTRaw, err := os.ReadFile(filepath.Join(repoRoot, m.SpecSMT))
	if err != nil {
		t.Fatalf("read spec_smt: %v", err)
	}
	ssaPkgs := loadConsBitopsSSAPkgs(t, repoRoot)

	for _, ks := range m.Kernels {
		fn := lookupRootBitopsFunc(t, ssaPkgs, ks)
		checkBitopsQuerySyntax(t, fn, ks, specSMTRaw)
	}
	sp := ssaPkgs["gosuda.org/pqc/conservative/internal/subtleext"]
	checkConsSubtleU8AndU16Oracles(t, sp)
	checkConsSubtleU32AndU64Oracles(t, sp)
	checkConsSubtleSelectOracles(t, sp)
	checkConsSubtleSignConvOracles(t, sp)
}

func loadConsBitopsSSAPkgs(t *testing.T, repoRoot string) map[string]*ssa.Package {
	t.Helper()
	cfg := &packages.Config{
		Mode: packages.NeedName | packages.NeedFiles | packages.NeedSyntax |
			packages.NeedTypes | packages.NeedTypesInfo | packages.NeedImports | packages.NeedDeps,
		Dir: repoRoot,
		Env: append(os.Environ(), "CGO_ENABLED=0", "GOOS=linux", "GOARCH=amd64"),
	}
	pkgs, err := packages.Load(cfg, "gosuda.org/pqc/conservative/internal/subtleext")
	if err != nil {
		t.Fatalf("packages.Load: %v", err)
	}
	for _, p := range pkgs {
		if len(p.Errors) > 0 {
			t.Fatalf("package %s error: %v", p.PkgPath, p.Errors[0])
		}
	}
	prog, ssaPkgs := ssautil.AllPackages(pkgs, ssa.SanityCheckFunctions)
	prog.Build()
	out := make(map[string]*ssa.Package, len(ssaPkgs))
	for _, sp := range ssaPkgs {
		if sp != nil && sp.Pkg != nil {
			out[sp.Pkg.Path()] = sp
		}
	}
	return out
}

func checkConsSubtleU8AndU16Oracles(t *testing.T, sp *ssa.Package) {
	t.Helper()
	fnZero := sp.Func("IsZeroU8")
	fnMask8 := sp.Func("SelectMaskU8")
	for v := range int64(256) {
		wantZ := int64(0)
		wantM := int64(0xFF)
		if v == 0 {
			wantZ = 1
			wantM = 0
		}
		if got := mustEvalSSA(t, fnZero, v); got != wantZ {
			t.Fatalf("IsZeroU8(%d) = %d, want %d", v, got, wantZ)
		}
		if got := mustEvalSSA(t, fnMask8, v); got != wantM {
			t.Fatalf("SelectMaskU8(%d) = %#x, want %#x", v, got, wantM)
		}
	}
	fnMask16 := sp.Func("SelectMaskU16")
	for _, v := range []int64{0, 1, 2, 0x7FFF, 0x8000, 0xFFFF} {
		wantM := int64(0xFFFF)
		if v == 0 {
			wantM = 0
		}
		if got := mustEvalSSA(t, fnMask16, v); got != wantM {
			t.Fatalf("SelectMaskU16(%#x) = %#x, want %#x", v, got, wantM)
		}
	}
}

func checkConsSubtleU32AndU64Oracles(t *testing.T, sp *ssa.Package) {
	t.Helper()
	fnNZ32 := sp.Func("IsNonZeroU32")
	fnMask32 := sp.Func("SelectMaskU32")
	for _, v := range []int64{0, 1, 2, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF} {
		wantNZ := int64(1)
		wantM := int64(0xFFFFFFFF)
		if v == 0 {
			wantNZ = 0
			wantM = 0
		}
		if got := mustEvalSSA(t, fnNZ32, v); got != wantNZ {
			t.Fatalf("IsNonZeroU32(%#x) = %d, want %d", v, got, wantNZ)
		}
		if got := mustEvalSSA(t, fnMask32, v); got != wantM {
			t.Fatalf("SelectMaskU32(%#x) = %#x, want %#x", v, got, wantM)
		}
	}
	fnNZ64 := sp.Func("IsNonZeroU64")
	for _, v := range []int64{0, 1, 2, 0x7FFFFFFFFFFFFFFF, -9223372036854775808, -1} {
		wantNZ := int64(1)
		if v == 0 {
			wantNZ = 0
		}
		if got := mustEvalSSA(t, fnNZ64, v); got != wantNZ {
			t.Fatalf("IsNonZeroU64(%#x) = %d, want %d", uint64(v), got, wantNZ)
		}
	}
}

func checkConsSubtleSelectOracles(t *testing.T, sp *ssa.Package) {
	t.Helper()
	checkSelectOracle(t, sp.Func("SelectI16"),
		[]int64{0, 1, 2, 0x8000, 0xFFFF},
		[][2]int64{{-32768, 32767}, {0, -1}, {1234, -5678}},
	)
	checkSelectOracle(t, sp.Func("SelectI32"),
		[]int64{0, 1, 2, 0x80000000, 0xFFFFFFFF},
		[][2]int64{{-2147483648, 2147483647}, {0, -1}, {999999, -888888}},
	)
}

func checkConsSubtleSignConvOracles(t *testing.T, sp *ssa.Package) {
	t.Helper()
	fnToI8 := sp.Func("ToI8")
	for u := range int64(256) {
		want := int64(int8(uint8(u)))
		if got := mustEvalSSA(t, fnToI8, u); got != want {
			t.Fatalf("ToI8(%#x) = %d, want %d", u, got, want)
		}
	}
	fnToI16 := sp.Func("ToI16")
	samples16 := []int64{0, 1, 2, 0x00FF, 0x0100, 0x7FFE, 0x7FFF, 0x8000, 0x8001, 0xFFFE, 0xFFFF}
	for _, u := range samples16 {
		want := int64(int16(uint16(u)))
		if got := mustEvalSSA(t, fnToI16, u); got != want {
			t.Fatalf("ToI16(%#x) = %d, want %d", u, got, want)
		}
	}
}
