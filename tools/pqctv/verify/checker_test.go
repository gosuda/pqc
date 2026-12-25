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

func TestVerifyRepoMVP(t *testing.T) {
	repoRoot := filepath.Join("..", "..", "..")
	rep, err := verify.VerifyRepo(context.Background(), repoRoot, verify.VerifyOptions{RequireClang: true})
	if err != nil {
		t.Fatalf("VerifyRepo failed: %v", err)
	}
	if rep.CheckedKernels != 6 || rep.CheckedTargets != 5 || rep.EmittedQueries != 6 || rep.CHarnessIRPath == "" {
		t.Fatalf("unexpected report: %+v", rep)
	}
}

func loadFixturePkgAndFunc(t *testing.T, src, funcName, goarch string) (*packages.Package, *ssa.Function) {
	t.Helper()
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module example.com/negfix\n\ngo 1.26.0\n"), 0o600); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}
	if err := os.WriteFile(filepath.Join(dir, "fix.go"), []byte(src), 0o600); err != nil {
		t.Fatalf("write fix.go: %v", err)
	}
	cfg := &packages.Config{
		Mode: packages.NeedName | packages.NeedFiles | packages.NeedSyntax |
			packages.NeedTypes | packages.NeedTypesInfo | packages.NeedImports | packages.NeedDeps,
		Dir: dir,
		Env: append(os.Environ(), "CGO_ENABLED=0", "GOOS=linux", "GOARCH="+goarch),
	}
	pkgs, err := packages.Load(cfg, ".")
	if err != nil || len(pkgs) == 0 || len(pkgs[0].Errors) > 0 {
		t.Fatalf("load fixture: err=%v pkgs=%+v", err, pkgs)
	}
	prog, ssaPkgs := ssautil.AllPackages(pkgs, ssa.SanityCheckFunctions)
	prog.Build()
	fn := ssaPkgs[0].Func(funcName)
	if fn == nil {
		t.Fatalf("function %s not found", funcName)
	}
	return pkgs[0], fn
}

func TestNegativeSafetyAndTaintFixtures(t *testing.T) {
	cases := []struct {
		name   string
		src    string
		fnName string
		spec   verify.KernelSpec
		tgt    verify.ArchTarget
	}{
		{
			name:   "oob-unsafe-add",
			src:    "package negfix\nimport \"unsafe\"\nfunc BadOOB(dst *[8]uint64) uint64 { p := unsafe.Pointer(&dst[0]); return *(*uint64)(unsafe.Add(p, 64)) }",
			fnName: "BadOOB",
			spec:   verify.KernelSpec{Name: "BadOOB", SecretArgs: []string{"dst"}},
			tgt:    verify.StandardTargets[2],
		},
		{
			name:   "int16-overflow",
			src:    "package negfix\nfunc BadOverflow(a int16) int16 { return a + a }",
			fnName: "BadOverflow",
			spec:   verify.KernelSpec{Name: "BadOverflow", SecretArgs: []string{"a"}},
			tgt:    verify.StandardTargets[2],
		},
		{
			name:   "unaligned-unsafe-add",
			src:    "package negfix\nimport \"unsafe\"\nfunc BadAlign(dst *[8]uint64) uint64 { p := unsafe.Pointer(&dst[0]); return *(*uint64)(unsafe.Add(p, 3)) }",
			fnName: "BadAlign",
			spec:   verify.KernelSpec{Name: "BadAlign", SecretArgs: []string{"dst"}},
			tgt:    verify.StandardTargets[2],
		},
		{
			name:   "secret-branch",
			src:    "package negfix\nfunc BadBranch(a int16) int16 { if a < 0 { return -a }; return a }",
			fnName: "BadBranch",
			spec:   verify.KernelSpec{Name: "BadBranch", SecretArgs: []string{"a"}},
			tgt:    verify.StandardTargets[2],
		},
		{
			name:   "secret-array-branch-taint",
			src:    "package negfix\nfunc BadArrBranch(a *[8]uint64) uint64 { if a[0] == 0 { return 1 }; return 2 }",
			fnName: "BadArrBranch",
			spec:   verify.KernelSpec{Name: "BadArrBranch", SecretArgs: []string{"a"}},
			tgt:    verify.StandardTargets[2],
		},
		{
			name:   "store-load-laundering",
			src:    "package negfix\nfunc BadLaunder(a int16) int16 { var tmp [1]int16; tmp[0] = a; if tmp[0] < 0 { return 1 }; return 0 }",
			fnName: "BadLaunder",
			spec:   verify.KernelSpec{Name: "BadLaunder", SecretArgs: []string{"a"}},
			tgt:    verify.StandardTargets[2],
		},
		{
			name:   "32bit-int-truncation",
			src:    "package negfix\nfunc BadWidth(a int32) int32 { x := int(a) * 3329; return int32(x) }",
			fnName: "BadWidth",
			spec:   verify.KernelSpec{Name: "BadWidth", SecretArgs: []string{"a"}},
			tgt:    verify.StandardTargets[0],
		},
		{
			name:   "platform-int-param",
			src:    "package negfix\nfunc BadIntParam(a int) int { return -a }",
			fnName: "BadIntParam",
			spec:   verify.KernelSpec{Name: "BadIntParam", SecretArgs: []string{"a"}},
			tgt:    verify.StandardTargets[0],
		},
		{
			name:   "disallowed-slice-op",
			src:    "package negfix\nfunc BadSlice(a *[8]uint64, n uint8) uint64 { s := a[:n]; return s[0] }",
			fnName: "BadSlice",
			spec:   verify.KernelSpec{Name: "BadSlice", SecretArgs: []string{"a", "n"}},
			tgt:    verify.StandardTargets[2],
		},
		{
			name:   "unverified-purego-callee",
			src:    "package negfix\nfunc evilPureGo(a int16) int16 { if a < 0 { return 1 }; return 0 }\nfunc BadCall(a int16) int16 { return evilPureGo(a) }",
			fnName: "BadCall",
			spec:   verify.KernelSpec{Name: "BadCall", SecretArgs: []string{"a"}},
			tgt:    verify.StandardTargets[2],
		},
		{
			name:   "uint8-shift-overflow",
			src:    "package negfix\nfunc BadPromo(b uint8) uint8 { return b << 8 }",
			fnName: "BadPromo",
			spec:   verify.KernelSpec{Name: "BadPromo", SecretArgs: []string{"b"}},
			tgt:    verify.StandardTargets[2],
		},
		{
			name:   "unknown-precond-param",
			src:    "package negfix\nfunc BadPre(a int16) int16 { return a }",
			fnName: "BadPre",
			spec:   verify.KernelSpec{Name: "BadPre", SecretArgs: []string{"a"}, Preconds: []string{"0 <= typo < 10"}},
			tgt:    verify.StandardTargets[2],
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, fn := loadFixturePkgAndFunc(t, tc.src, tc.fnName, tc.tgt.GOARCH)
			if err := verify.VerifySSAFunction(fn, tc.spec, tc.tgt); err == nil {
				t.Fatalf("negative fixture %s unexpectedly passed", tc.name)
			}
		})
	}
}

func TestNegativeUintptrAliasAndFunctionalBugsRejected(t *testing.T) {
	pkg, _ := loadFixturePkgAndFunc(t, "package negfix\nimport \"unsafe\"\ntype u = uintptr\nfunc BadAlias(p unsafe.Pointer) u { return u(p) }", "BadAlias", "amd64")
	if err := verify.CheckNoUintptrTypes(pkg); err == nil {
		t.Fatal("aliased uintptr conversion unexpectedly passed CheckNoUintptrTypes")
	}

	_, fnZero := loadFixturePkgAndFunc(t, "package negfix\nfunc MontgomeryReduce(a int32) int16 { _ = a; return 0 }", "MontgomeryReduce", "amd64")
	if err := verify.VerifyGoSSAFunctionalSemantics(fnZero, verify.KernelSpec{Name: "MontgomeryReduce"}); err == nil {
		t.Fatal("broken return-0 MontgomeryReduce unexpectedly passed")
	}
	_, fnAnd := loadFixturePkgAndFunc(t, "package negfix\nfunc GF2XorBlock8PureGo(dst, src *[8]uint64) { dst[0] = dst[0] & src[0] }", "GF2XorBlock8PureGo", "amd64")
	if err := verify.VerifyGoSSAFunctionalSemantics(fnAnd, verify.KernelSpec{Name: "GF2XorBlock8PureGo"}); err == nil {
		t.Fatal("broken AND GF2XorBlock8PureGo unexpectedly passed")
	}
	_, fnGuttedKeccak := loadFixturePkgAndFunc(t, "package negfix\nfunc KeccakF1600Round(a *[25]uint64, rc uint64) { a[0] = a[0] ^ rc }", "KeccakF1600Round", "amd64")
	if err := verify.VerifyGoSSAFunctionalSemantics(fnGuttedKeccak, verify.KernelSpec{Name: "KeccakF1600Round"}); err == nil {
		t.Fatal("gutted KeccakF1600Round unexpectedly passed 24-round FIPS 202 check")
	}
}

func TestKeccakSymbolicSMTAndFailClosedArrayLowering(t *testing.T) {
	repoRoot := filepath.Join("..", "..", "..")
	specRaw, err := os.ReadFile(filepath.Join(repoRoot, "spec", "generated", "scalar_mvp.smt2"))
	if err != nil {
		t.Fatalf("read spec smt: %v", err)
	}
	_, fnKeccak := loadFixturePkgAndFunc(t,
		"package negfix\nfunc KeccakF1600Round(a *[25]uint64, rc uint64) { a[0] = a[0] ^ rc }",
		"KeccakF1600Round", "amd64")
	q, err := verify.EmitKernelSMT(fnKeccak, verify.KernelSpec{
		Name:    "KeccakF1600Round",
		SMTSpec: "spec_keccak_f1600_round_ok",
	}, specRaw)
	if err != nil {
		t.Fatalf("EmitKernelSMT(Keccak) failed: %v", err)
	}
	if strings.Contains(q, "(= a_0 (_ bv0 64))") {
		t.Fatal("Keccak SMT query unexpectedly fixed a_0 to zero")
	}
	if !strings.Contains(q, "(assert (not (spec_keccak_f1600_round_ok a_0 ") || !strings.Contains(q, " a_24 p_rc ") {
		t.Fatalf("Keccak SMT query missing full 25-lane symbolic check:\n%s", q)
	}

	negCases := []struct {
		name string
		src  string
		spec verify.KernelSpec
	}{
		{
			name: "spoofed-rotl",
			src:  "package negfix\nfunc RotateLeft64(x uint64, k int) uint64 { return x }\nfunc KeccakF1600Round(a *[25]uint64, rc uint64) { a[0] = RotateLeft64(a[0], 1) ^ rc }",
			spec: verify.KernelSpec{Name: "KeccakF1600Round", SMTSpec: "spec_keccak_f1600_round_ok"},
		},
		{
			name: "oob-unsafe-add",
			src:  "package negfix\nimport \"unsafe\"\nfunc GF2XorBlock8(dst, src *[8]uint64) { p := unsafe.Pointer(&dst[0]); *(*uint64)(unsafe.Add(p, 64)) = src[0] }",
			spec: verify.KernelSpec{Name: "GF2XorBlock8", SMTSpec: "spec_gf2_xor_lane"},
		},
		{
			name: "narrowing-u32-cast",
			src:  "package negfix\nfunc GF2XorBlock8PureGo(dst, src *[8]uint64) { dst[0] = uint64(uint32(dst[0])) ^ src[0] }",
			spec: verify.KernelSpec{Name: "GF2XorBlock8PureGo", SMTSpec: "spec_gf2_xor_lane"},
		},
		{
			name: "subword-ptr-cast",
			src:  "package negfix\nimport \"unsafe\"\nfunc GF2XorBlock8(dst, src *[8]uint64) { p := (*uint32)(unsafe.Pointer(&dst[0])); *p = uint32(src[0]) }",
			spec: verify.KernelSpec{Name: "GF2XorBlock8", SMTSpec: "spec_gf2_xor_lane"},
		},
		{
			name: "whole-array-store",
			src:  "package negfix\nfunc GF2XorBlock8PureGo(dst, src *[8]uint64) { *dst = *src }",
			spec: verify.KernelSpec{Name: "GF2XorBlock8PureGo", SMTSpec: "spec_gf2_xor_lane"},
		},
	}
	for _, tc := range negCases {
		_, fn := loadFixturePkgAndFunc(t, tc.src, tc.spec.Name, "amd64")
		if _, err := verify.EmitKernelSMT(fn, tc.spec, specRaw); err == nil {
			t.Fatalf("array SMT negative fixture %s unexpectedly accepted", tc.name)
		}
	}
}
