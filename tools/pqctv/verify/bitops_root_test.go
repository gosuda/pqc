package verify_test

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"

	"gosuda.org/pqc/tools/pqctv/verify"
)

func TestVerifyRootBitopsManifest(t *testing.T) {
	repoRoot, err := filepath.Abs(filepath.Join("..", "..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	manifestPath := filepath.Join(repoRoot, "verify", "pqctv_root_bitops.yml")
	rep, err := verify.VerifyManifestFile(context.Background(), repoRoot, manifestPath, verify.VerifyOptions{})
	if err != nil {
		t.Fatalf("VerifyManifestFile(pqctv_root_bitops.yml) failed: %v", err)
	}
	if rep.CheckedKernels != 45 || rep.CheckedTargets != 5 || rep.EmittedQueries != 450 || rep.CHarnessIRPath != "" {
		t.Fatalf("unexpected root bitops report: %+v", rep)
	}
}

func TestRootBitopsConcreteOraclesAndSMT(t *testing.T) {
	repoRoot, err := filepath.Abs(filepath.Join("..", "..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	manifestPath := filepath.Join(repoRoot, "verify", "pqctv_root_bitops.yml")
	m, err := verify.ParseManifest(manifestPath)
	if err != nil {
		t.Fatalf("ParseManifest: %v", err)
	}
	assertRootBitopsOracleBijection(t, m.Kernels)
	specSMTRaw, err := os.ReadFile(filepath.Join(repoRoot, m.SpecSMT))
	if err != nil {
		t.Fatalf("read spec_smt: %v", err)
	}
	ssaPkgs := loadRootBitopsSSAPkgs(t, repoRoot)

	for _, ks := range m.Kernels {
		fn := lookupRootBitopsFunc(t, ssaPkgs, ks)
		checkBitopsQuerySyntax(t, fn, ks, specSMTRaw)
	}
	checkSubtleextBitopsOracles(t, ssaPkgs["gosuda.org/pqc/internal/subtleext"])
	checkMLKEMBitopsOracles(t, ssaPkgs["gosuda.org/pqc/kem/mlkem"])
	checkMLDSABitopsOracles(t, ssaPkgs["gosuda.org/pqc/sign/mldsa"])
}

func assertRootBitopsOracleBijection(t *testing.T, kernels []verify.KernelSpec) {
	t.Helper()
	oracleSet := make(map[string]bool)
	for _, name := range verify.RootBitopsOracleNames() {
		oracleSet[name] = true
	}
	manifestSet := make(map[string]bool, len(kernels))
	for _, ks := range kernels {
		manifestSet[ks.Name] = true
		if !oracleSet[ks.Name] {
			t.Fatalf("manifest kernel %q has no registered concrete oracle in rootBitopsOracles", ks.Name)
		}
	}
	for name := range oracleSet {
		if !manifestSet[name] {
			t.Fatalf("dead oracle key %q in rootBitopsOracles has no matching kernel in verify/pqctv_root_bitops.yml", name)
		}
	}
}

func loadRootBitopsSSAPkgs(t *testing.T, repoRoot string) map[string]*ssa.Package {
	t.Helper()
	cfg := &packages.Config{
		Mode: packages.NeedName | packages.NeedFiles | packages.NeedSyntax |
			packages.NeedTypes | packages.NeedTypesInfo | packages.NeedImports | packages.NeedDeps,
		Dir: repoRoot,
		Env: append(os.Environ(), "CGO_ENABLED=0", "GOOS=linux", "GOARCH=amd64"),
	}
	pkgs, err := packages.Load(cfg,
		"gosuda.org/pqc/internal/subtleext",
		"gosuda.org/pqc/kem/mlkem",
		"gosuda.org/pqc/sign/mldsa",
	)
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

func lookupRootBitopsFunc(t *testing.T, ssaPkgs map[string]*ssa.Package, ks verify.KernelSpec) *ssa.Function {
	t.Helper()
	sp := ssaPkgs[ks.GoPkg]
	if sp == nil {
		t.Fatalf("missing SSA package %s", ks.GoPkg)
	}
	fn := sp.Func(ks.GoFunc)
	if fn == nil {
		t.Fatalf("missing SSA func %s.%s", ks.GoPkg, ks.GoFunc)
	}
	return fn
}

func checkBitopsQuerySyntax(t *testing.T, fn *ssa.Function, ks verify.KernelSpec, specSMTRaw []byte) {
	t.Helper()
	q, err := verify.EmitKernelSMT(fn, ks, specSMTRaw)
	if err != nil {
		t.Fatalf("EmitKernelSMT(%s): %v", ks.Name, err)
	}
	if !strings.Contains(q, "(define-fun "+ks.SMTSpec+" ") || !balancedParens(q) {
		t.Fatalf("malformed SMT query for %s", ks.Name)
	}
	q2, err := verify.EmitKernel2HypersafetySMT(fn, ks, verify.StandardTargets[2])
	if err != nil {
		t.Fatalf("EmitKernel2HypersafetySMT(%s): %v", ks.Name, err)
	}
	if !balancedParens(q2) {
		t.Fatalf("malformed 2-hypersafety SMT query for %s", ks.Name)
	}
}

func balancedParens(s string) bool {
	depth := 0
	for line := range strings.SplitSeq(s, "\n") {
		code, _, _ := strings.Cut(line, ";")
		var ok bool
		depth, ok = stepParenDepth(depth, code)
		if !ok {
			return false
		}
	}
	return depth == 0
}

func stepParenDepth(depth int, code string) (int, bool) {
	for i := range len(code) {
		if code[i] == '(' {
			depth++
		} else if code[i] == ')' {
			depth--
			if depth < 0 {
				return 0, false
			}
		}
	}
	return depth, true
}

func mustEvalSSA(t *testing.T, fn *ssa.Function, args ...int64) int64 {
	t.Helper()
	got, err := verify.EvalScalarSSA(fn, args...)
	if err != nil {
		t.Fatalf("EvalScalarSSA(%s, %v): %v", fn.Name(), args, err)
	}
	return got
}

func checkSubtleextBitopsOracles(t *testing.T, sp *ssa.Package) {
	t.Helper()
	checkSubtleextU8ZeroOracles(t, sp)
	checkSubtleextU32U64NonZeroOracles(t, sp)
	checkSubtleextSelectMaskOracles(t, sp)
	checkSubtleextSelectOracles(t, sp)
	checkSubtleextEqMaskAndSignConvOracles(t, sp)
}

func checkSubtleextU8ZeroOracles(t *testing.T, sp *ssa.Package) {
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
}

func checkSubtleextU32U64NonZeroOracles(t *testing.T, sp *ssa.Package) {
	t.Helper()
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

func checkSubtleextSelectMaskOracles(t *testing.T, sp *ssa.Package) {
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

func checkSubtleextSelectOracles(t *testing.T, sp *ssa.Package) {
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

func checkSubtleextEqMaskAndSignConvOracles(t *testing.T, sp *ssa.Package) {
	t.Helper()
	checkEqMaskSamples(t, sp.Func("EqMaskU8"), 0xFF, []int64{0, 1, 2, 0x7F, 0x80, 0xA5, 0xFF})
	checkEqMaskSamples(t, sp.Func("EqMaskU16"), 0xFFFF, []int64{0, 1, 2, 0x00FF, 0x0100, 0x7FFF, 0x8000, 0xBEEF, 0xFFFF})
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

func checkSelectOracle(t *testing.T, fn *ssa.Function, conds []int64, pairs [][2]int64) {
	t.Helper()
	for _, cond := range conds {
		for _, pair := range pairs {
			want := pair[0]
			if cond == 0 {
				want = pair[1]
			}
			if got := mustEvalSSA(t, fn, cond, pair[0], pair[1]); got != want {
				t.Fatalf("%s(%#x, %d, %d) = %d, want %d", fn.Name(), cond, pair[0], pair[1], got, want)
			}
		}
	}
}

func checkMLKEMBitopsOracles(t *testing.T, sp *ssa.Package) {
	t.Helper()
	checkMLKEMExtractAnd4Oracles(t, sp)
	checkMLKEMUnpack10And5Oracles(t, sp)
	checkMLKEMUnpack11Oracles(t, sp)
}

func checkMLKEMExtractAnd4Oracles(t *testing.T, sp *ssa.Package) {
	t.Helper()
	fnBit := sp.Func("extractBitU32")
	fnU4 := sp.Func("unpack4PairPacked")
	for b := range int64(256) {
		for j := range int64(8) {
			want := (b >> uint(j)) & 1
			if got := mustEvalSSA(t, fnBit, b, j); got != want {
				t.Fatalf("extractBitU32(%#x, %d) = %d, want %d", b, j, got, want)
			}
		}
		want4 := (b & 0x0F) | ((b >> 4) << 8)
		if got := mustEvalSSA(t, fnU4, b); got != want4 {
			t.Fatalf("unpack4PairPacked(%#x) = %#x, want %#x", b, got, want4)
		}
	}
}

func checkMLKEMUnpack10And5Oracles(t *testing.T, sp *ssa.Package) {
	t.Helper()
	samples5 := [][5]int64{
		{0, 0, 0, 0, 0},
		{0xFF, 0xFF, 0xFF, 0xFF, 0xFF},
		{0x12, 0x34, 0x56, 0x78, 0x9A},
		{0xA5, 0x5A, 0xC3, 0x3C, 0xF0},
	}
	for _, s := range samples5 {
		want10Lo := ((s[0] | (s[1] << 8)) & 1023) | ((((s[1] >> 2) | (s[2] << 6)) & 1023) << 16)
		want10Hi := (((s[2] >> 4) | (s[3] << 4)) & 1023) | ((((s[3] >> 6) | (s[4] << 2)) & 1023) << 16)
		if got := mustEvalSSA(t, sp.Func("unpack10PairLo"), s[0], s[1], s[2]); got != want10Lo {
			t.Fatalf("unpack10PairLo = %#x, want %#x", got, want10Lo)
		}
		if got := mustEvalSSA(t, sp.Func("unpack10PairHi"), s[2], s[3], s[4]); got != want10Hi {
			t.Fatalf("unpack10PairHi = %#x, want %#x", got, want10Hi)
		}
		w5 := [4]int64{
			(s[0] & 31) | ((((s[0] >> 5) | (s[1] << 3)) & 31) << 8),
			((s[1] >> 2) & 31) | ((((s[1] >> 7) | (s[2] << 1)) & 31) << 8),
			(((s[2] >> 4) | (s[3] << 4)) & 31) | (((s[3] >> 1) & 31) << 8),
			(((s[3] >> 6) | (s[4] << 2)) & 31) | ((s[4] >> 3) << 8),
		}
		args5 := [4][2]int64{{s[0], s[1]}, {s[1], s[2]}, {s[2], s[3]}, {s[3], s[4]}}
		names5 := [4]string{"unpack5Pair0", "unpack5Pair1", "unpack5Pair2", "unpack5Pair3"}
		for i, nm := range names5 {
			if got := mustEvalSSA(t, sp.Func(nm), args5[i][0], args5[i][1]); got != w5[i] {
				t.Fatalf("%s = %#x, want %#x", nm, got, w5[i])
			}
		}
	}
}

func checkMLKEMUnpack11Oracles(t *testing.T, sp *ssa.Package) {
	t.Helper()
	samples11 := [][11]int64{
		{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
		{0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF},
		{0x01, 0x23, 0x45, 0x67, 0x89, 0xAB, 0xCD, 0xEF, 0x10, 0x32, 0x54},
	}
	for _, b := range samples11 {
		c := [8]int64{
			(b[0] | b[1]<<8) & 2047,
			((b[1] >> 3) | b[2]<<5) & 2047,
			((b[2] >> 6) | b[3]<<2 | b[4]<<10) & 2047,
			((b[4] >> 1) | b[5]<<7) & 2047,
			((b[5] >> 4) | b[6]<<4) & 2047,
			((b[6] >> 7) | b[7]<<1 | b[8]<<9) & 2047,
			((b[8] >> 2) | b[9]<<6) & 2047,
			((b[9] >> 5) | b[10]<<3) & 2047,
		}
		if got := mustEvalSSA(t, sp.Func("unpack11Pair0"), b[0], b[1], b[2]); got != (c[0] | (c[1] << 16)) {
			t.Fatalf("unpack11Pair0 mismatch: %#x", got)
		}
		if got := mustEvalSSA(t, sp.Func("unpack11Pair1"), b[2], b[3], b[4], b[5]); got != (c[2] | (c[3] << 16)) {
			t.Fatalf("unpack11Pair1 mismatch: %#x", got)
		}
		if got := mustEvalSSA(t, sp.Func("unpack11Pair2"), b[5], b[6], b[7], b[8]); got != (c[4] | (c[5] << 16)) {
			t.Fatalf("unpack11Pair2 mismatch: %#x", got)
		}
		if got := mustEvalSSA(t, sp.Func("unpack11Pair3"), b[8], b[9], b[10]); got != (c[6] | (c[7] << 16)) {
			t.Fatalf("unpack11Pair3 mismatch: %#x", got)
		}
	}
}

func checkMLDSABitopsOracles(t *testing.T, sp *ssa.Package) {
	t.Helper()
	checkMLDSASampleAndT1Oracles(t, sp)
	checkMLDSA13AndEta2Oracles(t, sp)
	checkMLDSAZOracles(t, sp)
}

func checkMLDSASampleAndT1Oracles(t *testing.T, sp *ssa.Package) {
	t.Helper()
	fnLow := sp.Func("lowBitU64")
	for _, x := range []int64{0, 1, 2, 3, -2, -1} {
		if got := mustEvalSSA(t, fnLow, x); got != (x & 1) {
			t.Fatalf("lowBitU64(%d) = %d, want %d", x, got, x&1)
		}
	}
	fnNib := sp.Func("unpackNibblesPacked")
	for b := range int64(256) {
		want := (b & 0x0F) | ((b >> 4) << 8)
		if got := mustEvalSSA(t, fnNib, b); got != want {
			t.Fatalf("unpackNibblesPacked(%#x) = %#x, want %#x", b, got, want)
		}
	}
	s := [5]int64{0x31, 0x72, 0xB3, 0xF4, 0x55}
	wLo := ((s[0] | (s[1] << 8)) & 0x3FF) | ((((s[1] >> 2) | (s[2] << 6)) & 0x3FF) << 16)
	wHi := (((s[2] >> 4) | (s[3] << 4)) & 0x3FF) | ((((s[3] >> 6) | (s[4] << 2)) & 0x3FF) << 16)
	if got := mustEvalSSA(t, sp.Func("unpackT1PairLo"), s[0], s[1], s[2]); got != wLo {
		t.Fatalf("unpackT1PairLo = %#x, want %#x", got, wLo)
	}
	if got := mustEvalSSA(t, sp.Func("unpackT1PairHi"), s[2], s[3], s[4]); got != wHi {
		t.Fatalf("unpackT1PairHi = %#x, want %#x", got, wHi)
	}
}

func checkMLDSA13AndEta2Oracles(t *testing.T, sp *ssa.Package) {
	t.Helper()
	b := [13]int64{0x13, 0x27, 0x3B, 0x4F, 0x63, 0x77, 0x8B, 0x9F, 0xB3, 0xC7, 0xDB, 0xEF, 0xFE}
	v := [8]int64{
		(b[0] | b[1]<<8) & 0x1FFF,
		((b[1] >> 5) | b[2]<<3 | b[3]<<11) & 0x1FFF,
		((b[3] >> 2) | b[4]<<6) & 0x1FFF,
		((b[4] >> 7) | b[5]<<1 | b[6]<<9) & 0x1FFF,
		((b[6] >> 4) | b[7]<<4 | b[8]<<12) & 0x1FFF,
		((b[8] >> 1) | b[9]<<7) & 0x1FFF,
		((b[9] >> 6) | b[10]<<2 | b[11]<<10) & 0x1FFF,
		((b[11] >> 3) | b[12]<<5) & 0x1FFF,
	}
	if got := mustEvalSSA(t, sp.Func("unpack13Pair0"), b[0], b[1], b[2], b[3]); got != (v[0] | (v[1] << 16)) {
		t.Fatalf("unpack13Pair0 mismatch: %#x", got)
	}
	if got := mustEvalSSA(t, sp.Func("unpack13Pair1"), b[3], b[4], b[5], b[6]); got != (v[2] | (v[3] << 16)) {
		t.Fatalf("unpack13Pair1 mismatch: %#x", got)
	}
	if got := mustEvalSSA(t, sp.Func("unpack13Pair2"), b[6], b[7], b[8], b[9]); got != (v[4] | (v[5] << 16)) {
		t.Fatalf("unpack13Pair2 mismatch: %#x", got)
	}
	if got := mustEvalSSA(t, sp.Func("unpack13Pair3"), b[9], b[10], b[11], b[12]); got != (v[6] | (v[7] << 16)) {
		t.Fatalf("unpack13Pair3 mismatch: %#x", got)
	}
	e := [3]int64{0xD5, 0x9E, 0x73}
	ew := [4]int64{
		(e[0] & 7) | (((e[0] >> 3) & 7) << 8),
		(((e[0] >> 6) | (e[1] << 2)) & 7) | (((e[1] >> 1) & 7) << 8),
		((e[1] >> 4) & 7) | ((((e[1] >> 7) | (e[2] << 1)) & 7) << 8),
		((e[2] >> 2) & 7) | (((e[2] >> 5) & 7) << 8),
	}
	if got := mustEvalSSA(t, sp.Func("unpackEta2Pair0"), e[0]); got != ew[0] {
		t.Fatalf("unpackEta2Pair0 = %#x, want %#x", got, ew[0])
	}
	if got := mustEvalSSA(t, sp.Func("unpackEta2Pair1"), e[0], e[1]); got != ew[1] {
		t.Fatalf("unpackEta2Pair1 = %#x, want %#x", got, ew[1])
	}
	if got := mustEvalSSA(t, sp.Func("unpackEta2Pair2"), e[1], e[2]); got != ew[2] {
		t.Fatalf("unpackEta2Pair2 = %#x, want %#x", got, ew[2])
	}
	if got := mustEvalSSA(t, sp.Func("unpackEta2Pair3"), e[2]); got != ew[3] {
		t.Fatalf("unpackEta2Pair3 = %#x, want %#x", got, ew[3])
	}
}

func checkMLDSAZOracles(t *testing.T, sp *ssa.Package) {
	t.Helper()
	z := [9]int64{0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99}
	w18 := [4]int64{
		(z[0] | z[1]<<8 | z[2]<<16) & 0x3FFFF,
		((z[2] >> 2) | z[3]<<6 | z[4]<<14) & 0x3FFFF,
		((z[4] >> 4) | z[5]<<4 | z[6]<<12) & 0x3FFFF,
		((z[6] >> 6) | z[7]<<2 | z[8]<<10) & 0x3FFFF,
	}
	if got := mustEvalSSA(t, sp.Func("unpackZ18Lane0"), z[0], z[1], z[2]); got != w18[0] {
		t.Fatalf("unpackZ18Lane0 = %#x, want %#x", got, w18[0])
	}
	if got := mustEvalSSA(t, sp.Func("unpackZ18Lane1"), z[2], z[3], z[4]); got != w18[1] {
		t.Fatalf("unpackZ18Lane1 = %#x, want %#x", got, w18[1])
	}
	if got := mustEvalSSA(t, sp.Func("unpackZ18Lane2"), z[4], z[5], z[6]); got != w18[2] {
		t.Fatalf("unpackZ18Lane2 = %#x, want %#x", got, w18[2])
	}
	if got := mustEvalSSA(t, sp.Func("unpackZ18Lane3"), z[6], z[7], z[8]); got != w18[3] {
		t.Fatalf("unpackZ18Lane3 = %#x, want %#x", got, w18[3])
	}
	w20Lo := (z[0] | z[1]<<8 | z[2]<<16) & 0xFFFFF
	w20Hi := ((z[2] >> 4) | z[3]<<4 | z[4]<<12) & 0xFFFFF
	if got := mustEvalSSA(t, sp.Func("unpackZ20Lane0"), z[0], z[1], z[2]); got != w20Lo {
		t.Fatalf("unpackZ20Lane0 = %#x, want %#x", got, w20Lo)
	}
	if got := mustEvalSSA(t, sp.Func("unpackZ20Lane1"), z[2], z[3], z[4]); got != w20Hi {
		t.Fatalf("unpackZ20Lane1 = %#x, want %#x", got, w20Hi)
	}
}
