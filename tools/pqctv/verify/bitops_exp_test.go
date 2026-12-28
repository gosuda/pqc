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

func TestBitopsExpManifest(t *testing.T) {
	repoRoot, err := filepath.Abs(filepath.Join("..", "..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	manifestPath := filepath.Join(repoRoot, "verify", "pqctv_exp_bitops.yml")
	rep, err := verify.VerifyManifestFile(context.Background(), repoRoot, manifestPath, verify.VerifyOptions{})
	if err != nil {
		t.Fatalf("VerifyManifestFile(pqctv_exp_bitops.yml) failed: %v", err)
	}
	if rep.CheckedKernels != 12 || rep.CheckedTargets != 5 || rep.EmittedQueries != 120 || rep.CHarnessIRPath != "" {
		t.Fatalf("unexpected exp bitops report: %+v", rep)
	}
}

func TestBitopsExpConcreteOraclesAndSMT(t *testing.T) {
	repoRoot, err := filepath.Abs(filepath.Join("..", "..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	manifestPath := filepath.Join(repoRoot, "verify", "pqctv_exp_bitops.yml")
	m, err := verify.ParseManifest(manifestPath)
	if err != nil {
		t.Fatalf("ParseManifest: %v", err)
	}
	specSMTRaw, err := os.ReadFile(filepath.Join(repoRoot, m.SpecSMT))
	if err != nil {
		t.Fatalf("read spec_smt: %v", err)
	}
	ssaPkgs := loadExpBitopsSSAPkgs(t, repoRoot)

	for _, ks := range m.Kernels {
		fn := lookupRootBitopsFunc(t, ssaPkgs, ks)
		checkBitopsQuerySyntax(t, fn, ks, specSMTRaw)
	}
	sp := ssaPkgs["gosuda.org/pqc/exp/internal/subtleext"]
	checkExpSubtleZeroAndNonZeroOracles(t, sp)
	checkExpSubtleSelectMaskOracles(t, sp)
	checkExpSubtleSelectOracles(t, sp)
	checkExpSubtleEqMaskOracles(t, sp)
}

func loadExpBitopsSSAPkgs(t *testing.T, repoRoot string) map[string]*ssa.Package {
	t.Helper()
	cfg := &packages.Config{
		Mode: packages.NeedName | packages.NeedFiles | packages.NeedSyntax |
			packages.NeedTypes | packages.NeedTypesInfo | packages.NeedImports | packages.NeedDeps,
		Dir: filepath.Join(repoRoot, "exp"),
		Env: append(os.Environ(), "CGO_ENABLED=0", "GOOS=linux", "GOARCH=amd64"),
	}
	pkgs, err := packages.Load(cfg, "gosuda.org/pqc/exp/internal/subtleext")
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

func checkExpSubtleZeroAndNonZeroOracles(t *testing.T, sp *ssa.Package) {
	t.Helper()
	fnZero := sp.Func("IsZeroU8")
	fnNZ8 := sp.Func("IsNonZeroU8")
	for v := range int64(256) {
		wantZ, wantNZ := int64(0), int64(1)
		if v == 0 {
			wantZ, wantNZ = 1, 0
		}
		if got := mustEvalSSA(t, fnZero, v); got != wantZ {
			t.Fatalf("IsZeroU8(%d) = %d, want %d", v, got, wantZ)
		}
		if got := mustEvalSSA(t, fnNZ8, v); got != wantNZ {
			t.Fatalf("IsNonZeroU8(%d) = %d, want %d", v, got, wantNZ)
		}
	}
	fnNZ32 := sp.Func("IsNonZeroU32")
	for _, v := range []int64{0, 1, 2, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF} {
		wantNZ := int64(1)
		if v == 0 {
			wantNZ = 0
		}
		if got := mustEvalSSA(t, fnNZ32, v); got != wantNZ {
			t.Fatalf("IsNonZeroU32(%#x) = %d, want %d", v, got, wantNZ)
		}
	}
}

func checkExpSubtleSelectMaskOracles(t *testing.T, sp *ssa.Package) {
	t.Helper()
	u8Vals := make([]int64, 256)
	for i := range int64(256) {
		u8Vals[i] = i
	}
	checkSelectMaskSamples(t, sp.Func("SelectMaskU8"), 0xFF, u8Vals)
	checkSelectMaskSamples(t, sp.Func("SelectMaskU16"), 0xFFFF, []int64{0, 1, 2, 0x7FFF, 0x8000, 0xFFFF})
	checkSelectMaskSamples(t, sp.Func("SelectMaskU32"), 0xFFFFFFFF, []int64{0, 1, 2, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF})
}

func checkSelectMaskSamples(t *testing.T, fn *ssa.Function, allOnes int64, vals []int64) {
	t.Helper()
	for _, v := range vals {
		want := allOnes
		if v == 0 {
			want = 0
		}
		if got := mustEvalSSA(t, fn, v); got != want {
			t.Fatalf("%s(%#x) = %#x, want %#x", fn.Name(), v, got, want)
		}
	}
}

func checkExpSubtleSelectOracles(t *testing.T, sp *ssa.Package) {
	t.Helper()
	checkSelectOracle(t, sp.Func("SelectU8"),
		[]int64{0, 1, 2, 0x80, 0xFF},
		[][2]int64{{0, 0xFF}, {0xA5, 0x5A}, {1, 2}},
	)
	checkSelectOracle(t, sp.Func("SelectU16"),
		[]int64{0, 1, 2, 0x8000, 0xFFFF},
		[][2]int64{{0, 0xFFFF}, {0x1234, 0xABCD}, {1, 2}},
	)
	checkSelectOracle(t, sp.Func("SelectI16"),
		[]int64{0, 1, 2, 0x8000, 0xFFFF},
		[][2]int64{{-32768, 32767}, {0, -1}, {1234, -5678}},
	)
	checkSelectOracle(t, sp.Func("SelectI32"),
		[]int64{0, 1, 2, 0x80000000, 0xFFFFFFFF},
		[][2]int64{{-2147483648, 2147483647}, {0, -1}, {999999, -888888}},
	)
}

func checkExpSubtleEqMaskOracles(t *testing.T, sp *ssa.Package) {
	t.Helper()
	checkEqMaskSamples(t, sp.Func("EqMaskU8"), 0xFF, []int64{0, 1, 2, 0x7F, 0x80, 0xA5, 0xFF})
	checkEqMaskSamples(t, sp.Func("EqMaskU16"), 0xFFFF, []int64{0, 1, 2, 0x00FF, 0x0100, 0x7FFF, 0x8000, 0xBEEF, 0xFFFF})
}

func checkEqMaskSamples(t *testing.T, fn *ssa.Function, allOnes int64, vals []int64) {
	t.Helper()
	for _, a := range vals {
		for _, b := range vals {
			want := int64(0)
			if a == b {
				want = allOnes
			}
			if got := mustEvalSSA(t, fn, a, b); got != want {
				t.Fatalf("%s(%#x, %#x) = %#x, want %#x", fn.Name(), a, b, got, want)
			}
		}
	}
}
