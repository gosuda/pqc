package verify

import (
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

func loadInternalFixtureFunc(t *testing.T, src, funcName string) *ssa.Function {
	t.Helper()
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module example.com/intfix\n\ngo 1.27.0\n"), 0o600); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}
	if err := os.WriteFile(filepath.Join(dir, "fix.go"), []byte(src), 0o600); err != nil {
		t.Fatalf("write fix.go: %v", err)
	}
	cfg := &packages.Config{
		Mode: packages.NeedName | packages.NeedFiles | packages.NeedSyntax |
			packages.NeedTypes | packages.NeedTypesInfo | packages.NeedImports | packages.NeedDeps,
		Dir: dir,
		Env: append(os.Environ(), "CGO_ENABLED=0", "GOOS=linux", "GOARCH=amd64"),
	}
	pkgs, err := packages.Load(cfg, ".")
	if err != nil || len(pkgs) == 0 || len(pkgs[0].Errors) > 0 {
		t.Fatalf("load internal fixture: err=%v pkgs=%+v", err, pkgs)
	}
	prog, ssaPkgs := ssautil.AllPackages(pkgs, ssa.SanityCheckFunctions)
	prog.Build()
	fn := ssaPkgs[0].Func(funcName)
	if fn == nil {
		t.Fatalf("function %s not found", funcName)
	}
	return fn
}

func findMul64Call(t *testing.T, fn *ssa.Function) *ssa.Call {
	t.Helper()
	for _, instr := range fn.Blocks[0].Instrs {
		if call, ok := instr.(*ssa.Call); ok && isMathBitsMul64Call(call) {
			return call
		}
	}
	t.Fatalf("no math/bits.Mul64 call found in %s", fn.Name())
	return nil
}

func TestInvalidMul64ExtractIndexRejectedFailClosed(t *testing.T) {
	fn := loadInternalFixtureFunc(t,
		"package intfix\nimport \"math/bits\"\nfunc M(a, b uint64) uint64 { hi, _ := bits.Mul64(a, b); return hi }",
		"M")
	call := findMul64Call(t, fn)

	for _, badIdx := range []int{-1, 2, 3} {
		badExt := &ssa.Extract{Tuple: call, Index: badIdx}

		exprs := map[ssa.Value]string{call: "(bvmul ((_ zero_extend 64) p_a) ((_ zero_extend 64) p_b))"}
		if _, err := lowerExtractSMT(badExt, exprs); err == nil {
			t.Fatalf("lowerExtractSMT unexpectedly accepted index %d", badIdx)
		}

		cp := newCT2Copy("s1", 64)
		cp.exprs[call] = "s1_v0"
		cp.widths[call] = 128
		if err := cp.lowerExtract(badExt); err == nil {
			t.Fatalf("ct2Copy.lowerExtract unexpectedly accepted index %d", badIdx)
		}

		st := &scalarSSAState{
			vals:   make(map[ssa.Value]int64),
			tuples: map[ssa.Value][2]uint64{call: {1, 2}},
		}
		if err := st.evalExtract(badExt); err == nil {
			t.Fatalf("scalarSSAState.evalExtract unexpectedly accepted index %d", badIdx)
		}

		an := &ssaAnalyzer{intervals: make(map[ssa.Value]bigInterval)}
		if err := an.verifyExtract(badExt); err == nil {
			t.Fatalf("ssaAnalyzer.verifyExtract unexpectedly accepted index %d", badIdx)
		}
	}

	nonMulFn := loadInternalFixtureFunc(t,
		"package intfix\nfunc pair(a, b uint64) (uint64, uint64) { return a, b }\nfunc use(a, b uint64) uint64 { x, _ := pair(a, b); return x }",
		"use")
	for _, instr := range nonMulFn.Blocks[0].Instrs {
		ext, ok := instr.(*ssa.Extract)
		if !ok {
			continue
		}
		an := &ssaAnalyzer{intervals: make(map[ssa.Value]bigInterval)}
		if err := an.verifyExtract(ext); err == nil {
			t.Fatalf("ssaAnalyzer.verifyExtract unexpectedly accepted non-Mul64 extract %v", ext)
		}
	}
}

func u64PairPreconds() []bigInterval {
	u64Max := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 64), big.NewInt(1))
	return []bigInterval{{lo: big.NewInt(0), hi: u64Max}, {lo: big.NewInt(0), hi: u64Max}}
}

func TestLLVMU128Mul64SMTInternal(t *testing.T) {
	const irText = `
define i64 @u128_mul64_hi(i64 noundef %0, i64 noundef %1) {
  %3 = zext i64 %0 to i128
  %4 = zext i64 %1 to i128
  %5 = mul nuw i128 %3, %4
  %6 = lshr i128 %5, 64
  %7 = trunc i128 %6 to i64
  ret i64 %7
}
`
	funcs, err := ParseLLVMFunctions(irText)
	if err != nil {
		t.Fatalf("ParseLLVMFunctions: %v", err)
	}
	ks := KernelSpec{Name: "test_u128", SMTSpec: "spec_u128"}
	specStub := []byte("(define-fun spec_u128 ((a (_ BitVec 64)) (b (_ BitVec 64))) (_ BitVec 64) a)\n")
	q, err := EmitLLVMKernelSMT(funcs["u128_mul64_hi"], ks, u64PairPreconds(), specStub)
	if err != nil {
		t.Fatalf("EmitLLVMKernelSMT(u128_mul64_hi): %v", err)
	}
	for _, needle := range []string{"((_ zero_extend 64) cp_0)", "((_ zero_extend 64) cp_1)", "(bvmul cv_0 cv_1)", "(bvlshr cv_2 (_ bv64 128))"} {
		if !strings.Contains(q, needle) {
			t.Fatalf("EmitLLVMKernelSMT(u128_mul64_hi) missing %q:\n%s", needle, q)
		}
	}
}

func TestLLVMZextMulNoOverflowGuardInternal(t *testing.T) {
	const irText = `
define i128 @zext64_mul_nuw(i64 noundef %0, i64 noundef %1) {
  %3 = zext i64 %0 to i128
  %4 = zext i64 %1 to i128
  %5 = mul nuw i128 %3, %4
  ret i128 %5
}
define i128 @zext80_mul_nuw(i80 noundef %0, i80 noundef %1) {
  %3 = zext i80 %0 to i128
  %4 = zext i80 %1 to i128
  %5 = mul nuw i128 %3, %4
  ret i128 %5
}
define i128 @zext64_mul_nuw_nsw(i64 noundef %0, i64 noundef %1) {
  %3 = zext i64 %0 to i128
  %4 = zext i64 %1 to i128
  %5 = mul nuw nsw i128 %3, %4
  ret i128 %5
}
`
	funcs, err := ParseLLVMFunctions(irText)
	if err != nil {
		t.Fatalf("ParseLLVMFunctions: %v", err)
	}
	pre := u64PairPreconds()
	ks := KernelSpec{Name: "test_u128", SMTSpec: "spec_u128"}
	assertLLVMUBMatches(t, llvmUBExpect{fn: funcs["zext64_mul_nuw"], ks: ks, pre: pre})
	assertLLVMUBMatches(t, llvmUBExpect{fn: funcs["zext80_mul_nuw"], ks: ks, pre: pre, want: "(_ zero_extend 128)"})
	assertLLVMUBMatches(t, llvmUBExpect{fn: funcs["zext64_mul_nuw_nsw"], ks: ks, pre: pre, want: "(_ sign_extend 128)", forbid: "(_ zero_extend 128)"})
}

type llvmUBExpect struct {
	fn     *LLVMFunc
	ks     KernelSpec
	pre    []bigInterval
	want   string
	forbid string
}

func assertLLVMUBMatches(t *testing.T, exp llvmUBExpect) {
	t.Helper()
	ub, err := EmitLLVMKernelUBSMT(exp.fn, exp.ks, exp.pre)
	if err != nil {
		t.Fatalf("EmitLLVMKernelUBSMT(%s): %v", exp.fn.Name, err)
	}
	if exp.want == "" && ub != "" {
		t.Fatalf("%s: expected empty UB query, got:\n%s", exp.fn.Name, ub)
	}
	if exp.want != "" && !strings.Contains(ub, exp.want) {
		t.Fatalf("%s: expected %q in UB query:\n%s", exp.fn.Name, exp.want, ub)
	}
	if exp.forbid != "" && strings.Contains(ub, exp.forbid) {
		t.Fatalf("%s: unexpected %q in UB query:\n%s", exp.fn.Name, exp.forbid, ub)
	}
}
