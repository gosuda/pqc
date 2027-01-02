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
	if rep.CheckedKernels != 106 || rep.CheckedTargets != 5 || rep.EmittedQueries < 1160 || rep.CHarnessIRPath == "" {
		t.Fatalf("unexpected report: %+v", rep)
	}
}

func TestArrayKindDispatchAndValidation(t *testing.T) {
	specRaw, err := os.ReadFile(filepath.Join("..", "..", "..", "spec", "generated", "scalar_mvp.smt2"))
	if err != nil {
		t.Fatal(err)
	}
	checkRenamedArrayKernelDispatch(t, specRaw)

	tmp := filepath.Join(t.TempDir(), "bad_array_kind.yml")
	badManifest := "version: 1\nspec_smt: spec/generated/scalar_mvp.smt2\nkernels:\n  - name: BadArr\n    go_pkg: example.com/x\n    go_func: BadArr\n    smt_spec: spec_x\n    array_kind: unknown_shape\n"
	if err := os.WriteFile(tmp, []byte(badManifest), 0o600); err != nil {
		t.Fatal(err)
	}
	if _, err := verify.ParseManifest(tmp); err == nil {
		t.Fatal("ParseManifest unexpectedly accepted unknown array_kind")
	}

	tmpNoSpec := filepath.Join(t.TempDir(), "go_only_missing_spec.yml")
	badGoOnly := "version: 1\nkernels:\n  - name: GoOnlyNoSpec\n    go_pkg: example.com/x\n    go_func: Foo\n"
	if err := os.WriteFile(tmpNoSpec, []byte(badGoOnly), 0o600); err != nil {
		t.Fatal(err)
	}
	if _, err := verify.ParseManifest(tmpNoSpec); err == nil {
		t.Fatal("ParseManifest unexpectedly accepted Go-only manifest without spec_smt")
	}
}

func TestVerifyGoOnlyScalarSMTManifest(t *testing.T) {
	repoRoot, err := filepath.Abs(filepath.Join("..", "..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	tmpDir := t.TempDir()
	specPath := filepath.Join(tmpDir, "bitops.smt2")
	const smtSpec = "(define-fun spec_is_zero_u8 ((v (_ BitVec 8))) (_ BitVec 8)\n  (ite (= v #x00) #x01 #x00))\n"
	mustWriteFixture(t, specPath, smtSpec)
	relSpec, err := filepath.Rel(repoRoot, specPath)
	if err != nil {
		t.Fatal(err)
	}
	manifestPath := filepath.Join(tmpDir, "go_only.yml")
	manifestContent := "version: 1\nspec_smt: " + filepath.ToSlash(relSpec) + "\nkernels:\n" +
		"  - name: SubtleIsZeroU8Test\n" +
		"    go_pkg: gosuda.org/pqc/internal/subtleext\n" +
		"    go_func: IsZeroU8\n" +
		"    smt_spec: spec_is_zero_u8\n" +
		"    secret_args: [v]\n" +
		"    public_args: []\n" +
		"    preconds: [\"0 <= v <= 255\"]\n" +
		"    wrap_allowed_ops: [\"add:uint8\"]\n"
	mustWriteFixture(t, manifestPath, manifestContent)
	rep, err := verify.VerifyManifestFile(context.Background(), repoRoot, manifestPath, verify.VerifyOptions{})
	if err != nil {
		t.Fatalf("VerifyManifestFile Go-only scalar manifest failed: %v", err)
	}
	if rep.CheckedKernels != 1 || rep.CheckedTargets != 5 || rep.EmittedQueries != 10 || rep.CHarnessIRPath != "" {
		t.Fatalf("unexpected Go-only report: %+v", rep)
	}
}

func mustWriteFixture(t *testing.T, path, content string) {
	t.Helper()
	if err := os.WriteFile(path, []byte(content), 0o600); err != nil {
		t.Fatal(err)
	}
}

func checkRenamedArrayKernelDispatch(t *testing.T, specRaw []byte) {
	t.Helper()
	_, fnCustomGF2 := loadFixturePkgAndFunc(t,
		"package negfix\nfunc CustomXor8(out, in *[8]uint64) { out[0]^=in[0]; out[1]^=in[1]; out[2]^=in[2]; out[3]^=in[3]; out[4]^=in[4]; out[5]^=in[5]; out[6]^=in[6]; out[7]^=in[7] }",
		"CustomXor8", "amd64")
	ks := verify.KernelSpec{Name: "CustomXor8", ArrayKind: "gf2_xor8", SMTSpec: "spec_gf2_xor_lane"}
	if err := verify.VerifyGoSSAFunctionalSemantics(fnCustomGF2, ks); err != nil {
		t.Fatalf("VerifyGoSSAFunctionalSemantics(CustomXor8): %v", err)
	}
	q, err := verify.EmitKernelSMT(fnCustomGF2, ks, specRaw)
	if err != nil || !strings.Contains(q, "(set-logic QF_ABV)") || !strings.Contains(q, "out_0") || !strings.Contains(q, "in_0") {
		t.Fatalf("EmitKernelSMT(CustomXor8) failed: err=%v\n%s", err, q)
	}

	_, fnCustomKeccak := loadFixturePkgAndFunc(t,
		"package negfix\nfunc CustomKeccak(st *[25]uint64, k uint64) { st[0] ^= k }",
		"CustomKeccak", "amd64")
	ksK := verify.KernelSpec{Name: "CustomKeccak", ArrayKind: "keccak_round", SMTSpec: "spec_keccak_f1600_round_ok"}
	qK, err := verify.EmitKernelSMT(fnCustomKeccak, ksK, specRaw)
	if err != nil || !strings.Contains(qK, "(declare-const p_k (_ BitVec 64))") || !strings.Contains(qK, "st_0") {
		t.Fatalf("EmitKernelSMT(CustomKeccak) failed: err=%v\n%s", err, qK)
	}
}

func TestLLVMIRUBDetectorRejectsNSWShiftAndSameSign(t *testing.T) {
	const badIR = `
define i16 @bad_nsw(i16 noundef %0) {
  %2 = add nsw i16 %0, 1
  ret i16 %2
}
define i16 @bad_shl_nsw(i16 noundef %0) {
  %2 = shl nsw i16 %0, 1
  ret i16 %2
}
define i16 @bad_shl_nuw(i16 noundef %0) {
  %2 = shl nuw i16 %0, 1
  ret i16 %2
}
define i1 @bad_samesign(i16 noundef %0, i16 noundef %1) {
  %3 = icmp samesign slt i16 %0, %1
  ret i1 %3
}
`
	funcs, err := verify.ParseLLVMFunctions(badIR)
	if err != nil {
		t.Fatalf("ParseLLVMFunctions: %v", err)
	}
	cases := []struct {
		name string
		args []int64
		want string
	}{
		{"bad_nsw", []int64{32767}, "nsw"},
		{"bad_shl_nsw", []int64{16384}, "shl nsw"},
		{"bad_shl_nuw", []int64{32768}, "shl nuw"},
		{"bad_samesign", []int64{-1, 1}, "samesign"},
	}
	for _, tc := range cases {
		if _, err := verify.EvalLLVMScalar(funcs[tc.name], tc.args...); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Fatalf("%s: expected %q UB error, got %v", tc.name, tc.want, err)
		}
	}
}

func TestNonVacuous2HypersafetyAndSwappedWrapperRejected(t *testing.T) {
	checkBadShiftAndPtrLaunder(t)
	checkSwappedWrapperRejected(t)
	checkValArrAndStride2Hypersafety(t)
}

func checkBadShiftAndPtrLaunder(t *testing.T) {
	t.Helper()
	_, fnSecShift := loadFixturePkgAndFunc(t,
		"package negfix\nfunc BadShift(a, b uint32) uint32 { return a << (b & 7) }",
		"BadShift", "amd64")
	q, err := verify.EmitKernel2HypersafetySMT(fnSecShift, verify.KernelSpec{
		Name: "BadShift", SecretArgs: []string{"a", "b"},
	}, verify.StandardTargets[2])
	if err != nil {
		t.Fatalf("EmitKernel2HypersafetySMT: %v", err)
	}
	if strings.Contains(q, "trace_copy1") || !strings.Contains(q, "(not (= s1_v") {
		t.Fatalf("2-hypersafety SMT must assert divergence on real lifted shift observation:\n%s", q)
	}
	_, fnPtrLaunder := loadFixturePkgAndFunc(t,
		"package negfix\nfunc helper(out *uint64, s uint64) { *out = s }\nfunc BadPtrLaunder(s uint64) uint64 { var tmp [1]uint64; helper(&tmp[0], s); if tmp[0] == 0 { return 1 }; return 2 }",
		"BadPtrLaunder", "amd64")
	if err := verify.VerifySSAFunction(fnPtrLaunder, verify.KernelSpec{Name: "BadPtrLaunder", SecretArgs: []string{"s"}}, verify.StandardTargets[2]); err == nil {
		t.Fatal("pointer-root taint laundering unexpectedly passed")
	}
}

func checkSwappedWrapperRejected(t *testing.T) {
	t.Helper()
	_, fnSwapped := loadFixturePkgAndFunc(t,
		"package negfix\nfunc GF2XorBlock8PureGo(dst, src *[8]uint64) { dst[0] ^= src[0] }\nfunc GF2XorBlock8(dst, src *[8]uint64) { GF2XorBlock8PureGo(src, dst) }",
		"GF2XorBlock8", "amd64")
	if err := verify.VerifyGoSSAFunctionalSemantics(fnSwapped, verify.KernelSpec{Name: "GF2XorBlock8"}); err == nil {
		t.Fatal("swapped-argument GF2XorBlock8 wrapper unexpectedly passed functional semantics")
	}
	specRaw, err := os.ReadFile(filepath.Join("..", "..", "..", "spec", "generated", "scalar_mvp.smt2"))
	if err != nil {
		t.Fatal(err)
	}
	if _, err := verify.EmitKernelSMT(fnSwapped, verify.KernelSpec{Name: "GF2XorBlock8", SMTSpec: "spec_gf2_xor_lane"}, specRaw); err == nil {
		t.Fatal("swapped-argument GF2XorBlock8 wrapper unexpectedly passed SMT emission")
	}
}

func checkValArrAndStride2Hypersafety(t *testing.T) {
	t.Helper()
	assert2HyperContains(t, hyperCase{
		src: "package negfix\nfunc BadValArrShift(a [4]uint64) uint64 { return a[1] << (a[0] & 7) }",
		fn:  "BadValArrShift", secArg: "a", wants: []string{"s1_a_0", "s2_a_0", "(not (= s1_v"},
	})
	assert2HyperContains(t, hyperCase{
		src: "package negfix\nfunc BadDerefIdx(p *[4]uint64) uint64 { v := *p; return v[1] << (v[0] & 7) }",
		fn:  "BadDerefIdx", secArg: "p", wants: []string{"s1_p_0", "s2_p_0", "(not (= s1_v"},
	})

	// Dynamic stride unsafe.Add on *[4]uint16 must accept stride-2 offsets and reject stride-1 offsets.
	_, fnStride2 := loadFixturePkgAndFunc(t,
		"package negfix\nimport \"unsafe\"\nfunc Stride2(a *[4]uint16) uint16 { p := unsafe.Pointer(&a[0]); return *(*uint16)(unsafe.Add(p, 2)) }",
		"Stride2", "amd64")
	if _, err := verify.EmitKernel2HypersafetySMT(fnStride2, verify.KernelSpec{
		Name: "Stride2", SecretArgs: []string{"a"},
	}, verify.StandardTargets[2]); err != nil {
		t.Fatalf("EmitKernel2HypersafetySMT(Stride2) rejected valid 2-byte stride: %v", err)
	}
	checkMisalignedStrideRejected(t)
}

type hyperCase struct {
	src    string
	fn     string
	secArg string
	wants  []string
}

func assert2HyperContains(t *testing.T, hc hyperCase) {
	t.Helper()
	_, fn := loadFixturePkgAndFunc(t, hc.src, hc.fn, "amd64")
	q, err := verify.EmitKernel2HypersafetySMT(fn, verify.KernelSpec{
		Name: hc.fn, SecretArgs: []string{hc.secArg},
	}, verify.StandardTargets[2])
	if err != nil {
		t.Fatalf("EmitKernel2HypersafetySMT(%s): %v", hc.fn, err)
	}
	for _, w := range hc.wants {
		if !strings.Contains(q, w) {
			t.Fatalf("%s 2-hypersafety missing %q:\n%s", hc.fn, w, q)
		}
	}
}

func checkMisalignedStrideRejected(t *testing.T) {
	t.Helper()
	badCases := []struct {
		name string
		src  string
		fn   string
		sec  []string
	}{
		{
			name: "stride-1-misaligned-u16",
			src:  "package negfix\nimport \"unsafe\"\nfunc BadStride1(a *[4]uint16) uint16 { p := unsafe.Pointer(&a[0]); return *(*uint16)(unsafe.Add(p, 1)) }",
			fn:   "BadStride1",
			sec:  []string{"a"},
		},
		{
			name: "non-const-indexaddr",
			src:  "package negfix\nfunc BadDynIdxAddr(a *[4]uint64, i uint32) uint64 { return a[i&3] }",
			fn:   "BadDynIdxAddr",
			sec:  []string{"a"},
		},
		{
			name: "non-const-unsafe-add",
			src:  "package negfix\nimport \"unsafe\"\nfunc BadDynAdd(a *[4]uint16, off uint32) uint16 { p := unsafe.Pointer(&a[0]); return *(*uint16)(unsafe.Add(p, (off&1)*2)) }",
			fn:   "BadDynAdd",
			sec:  []string{"a"},
		},
	}
	for _, tc := range badCases {
		_, fn := loadFixturePkgAndFunc(t, tc.src, tc.fn, "amd64")
		if _, err := verify.EmitKernel2HypersafetySMT(fn, verify.KernelSpec{
			Name: tc.fn, SecretArgs: tc.sec,
		}, verify.StandardTargets[2]); err == nil {
			t.Fatalf("EmitKernel2HypersafetySMT(%s) unexpectedly accepted %s", tc.fn, tc.name)
		}
	}
}

func loadFixturePkgAndFunc(t *testing.T, src, funcName, goarch string) (*packages.Package, *ssa.Function) {
	t.Helper()
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module example.com/negfix\n\ngo 1.27.0\n"), 0o600); err != nil {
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
	checkKeccakQFABVQueries(t, specRaw)
	checkFailClosedArrayLoweringNegatives(t, specRaw)
}

func checkKeccakQFABVQueries(t *testing.T, specRaw []byte) {
	t.Helper()
	_, fnKeccak := loadFixturePkgAndFunc(t,
		"package negfix\nfunc KeccakF1600Round(a *[25]uint64, rc uint64) { a[0] = a[0] ^ rc }",
		"KeccakF1600Round", "amd64")
	ks := verify.KernelSpec{Name: "KeccakF1600Round", SMTSpec: "spec_keccak_f1600_round_ok"}
	q, err := verify.EmitKernelSMT(fnKeccak, ks, specRaw)
	if err != nil {
		t.Fatalf("EmitKernelSMT(Keccak) failed: %v", err)
	}
	for _, want := range []string{"(set-logic QF_ABV)", "(Array (_ BitVec 64) (_ BitVec 8))", "(assert (not (spec_keccak_f1600_round_ok a_0 ", " a_24 p_rc "} {
		if !strings.Contains(q, want) {
			t.Fatalf("Keccak SMT query missing %q:\n%s", want, q)
		}
	}
	if strings.Contains(q, "(= a_0 (_ bv0 64))") {
		t.Fatal("Keccak SMT query unexpectedly fixed a_0 to zero")
	}
	qBE, err := verify.EmitKernelSMTForTarget(fnKeccak, ks, specRaw, verify.StandardTargets[1]) // mips 32-bit BE
	if err != nil {
		t.Fatalf("EmitKernelSMTForTarget(mips BE): %v", err)
	}
	if !strings.Contains(qBE, "(Array (_ BitVec 32) (_ BitVec 8))") ||
		!strings.Contains(qBE, "(concat (select m addr) (select m (bvadd addr (_ bv1 32)))") {
		t.Fatalf("mips BE QF_ABV query missing 32-bit big-endian byte layout:\n%s", qBE)
	}
}

func checkFailClosedArrayLoweringNegatives(t *testing.T, specRaw []byte) {
	t.Helper()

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

func TestMul64GoSSALiftingAndFailClosedExtract(t *testing.T) {
	checkMul64PositiveLifting(t)
	checkMul64TaintAndBadExtractRejected(t)
}

func checkMul64PositiveLifting(t *testing.T) {
	t.Helper()
	const src = `package negfix
import "math/bits"
func Mul64Mix(a, b uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	return hi ^ lo
}`
	_, fn := loadFixturePkgAndFunc(t, src, "Mul64Mix", "amd64")
	ks := verify.KernelSpec{
		Name:       "Mul64Mix",
		SMTSpec:    "spec_mul64_mix",
		SecretArgs: []string{"a", "b"},
		Preconds:   []string{"0 <= a <= 18446744073709551615", "0 <= b <= 18446744073709551615"},
	}
	if err := verify.VerifySSAFunction(fn, ks, verify.StandardTargets[2]); err != nil {
		t.Fatalf("VerifySSAFunction(Mul64Mix): %v", err)
	}
	got, err := verify.EvalScalarSSA(fn, -1, -1) // (2^64-1)^2 = (2^64-2)*2^64 + 1
	if err != nil {
		t.Fatalf("EvalScalarSSA(Mul64Mix): %v", err)
	}
	want := (^uint64(0) - 1) ^ 1
	if uint64(got) != want {
		t.Fatalf("EvalScalarSSA(Mul64Mix(-1,-1)) = %#x, want %#x", uint64(got), want)
	}
	specStub := []byte("(define-fun spec_mul64_mix ((a (_ BitVec 64)) (b (_ BitVec 64))) (_ BitVec 64) a)\n")
	checkMul64PositiveSMT(t, fn, ks, specStub)
}

func checkMul64PositiveSMT(t *testing.T, fn *ssa.Function, ks verify.KernelSpec, specStub []byte) {
	t.Helper()
	q, err := verify.EmitKernelSMT(fn, ks, specStub)
	if err != nil {
		t.Fatalf("EmitKernelSMT(Mul64Mix): %v", err)
	}
	for _, needle := range []string{
		"(bvmul ((_ zero_extend 64) p_a) ((_ zero_extend 64) p_b))",
		"((_ extract 127 64) ",
		"((_ extract 63 0) ",
	} {
		if !strings.Contains(q, needle) {
			t.Fatalf("EmitKernelSMT(Mul64Mix) missing %q:\n%s", needle, q)
		}
	}
	q2, err := verify.EmitKernel2HypersafetySMT(fn, ks, verify.StandardTargets[2])
	if err != nil {
		t.Fatalf("EmitKernel2HypersafetySMT(Mul64Mix): %v", err)
	}
	for _, needle := range []string{"(_ BitVec 128)", "((_ extract 127 64) ", "((_ extract 63 0) ", "(assert false)"} {
		if !strings.Contains(q2, needle) {
			t.Fatalf("EmitKernel2HypersafetySMT(Mul64Mix) missing %q:\n%s", needle, q2)
		}
	}
}

func checkMul64TaintAndBadExtractRejected(t *testing.T) {
	t.Helper()
	taintLeakCases := []struct {
		name string
		src  string
		fn   string
	}{
		{
			name: "branch-on-hi",
			src:  "package negfix\nimport \"math/bits\"\nfunc LeakHi(a, b uint64) uint64 { hi, _ := bits.Mul64(a, b); if hi == 0 { return 1 }; return 2 }",
			fn:   "LeakHi",
		},
		{
			name: "branch-on-lo",
			src:  "package negfix\nimport \"math/bits\"\nfunc LeakLo(a, b uint64) uint64 { _, lo := bits.Mul64(a, b); if lo == 0 { return 1 }; return 2 }",
			fn:   "LeakLo",
		},
		{
			name: "shift-by-hi",
			src:  "package negfix\nimport \"math/bits\"\nfunc ShiftHi(a, b uint64) uint64 { hi, _ := bits.Mul64(a, b); return b << (hi & 7) }",
			fn:   "ShiftHi",
		},
	}
	for _, tc := range taintLeakCases {
		_, fn := loadFixturePkgAndFunc(t, tc.src, tc.fn, "amd64")
		ks := verify.KernelSpec{Name: tc.fn, SecretArgs: []string{"a", "b"}}
		if err := verify.VerifySSAFunction(fn, ks, verify.StandardTargets[2]); err == nil {
			t.Fatalf("Mul64 taint leak %s unexpectedly passed VerifySSAFunction", tc.name)
		}
	}

	_, fnShiftLo := loadFixturePkgAndFunc(t,
		"package negfix\nimport \"math/bits\"\nfunc ShiftLo(a, b uint64) uint64 { _, lo := bits.Mul64(a, b); return b << (lo & 7) }",
		"ShiftLo", "amd64")
	q2, err := verify.EmitKernel2HypersafetySMT(fnShiftLo, verify.KernelSpec{Name: "ShiftLo", SecretArgs: []string{"a", "b"}}, verify.StandardTargets[2])
	if err != nil {
		t.Fatalf("EmitKernel2HypersafetySMT(ShiftLo): %v", err)
	}
	if !strings.Contains(q2, "(not (= s1_v") {
		t.Fatalf("EmitKernel2HypersafetySMT(ShiftLo) failed to capture secret lo shift observation:\n%s", q2)
	}

	// Non-Mul64 tuple extracts (e.g., bits.Add64) must fail closed in all lifters/evaluators.
	_, fnAdd64 := loadFixturePkgAndFunc(t,
		"package negfix\nimport \"math/bits\"\nfunc BadAdd64(a, b uint64) uint64 { sum, _ := bits.Add64(a, b, 0); return sum }",
		"BadAdd64", "amd64")
	ksAdd := verify.KernelSpec{Name: "BadAdd64", SMTSpec: "spec_bad", SecretArgs: []string{"a", "b"}}
	if err := verify.VerifySSAFunction(fnAdd64, ksAdd, verify.StandardTargets[2]); err == nil {
		t.Fatal("bits.Add64 unexpectedly passed VerifySSAFunction")
	}
	if _, err := verify.EvalScalarSSA(fnAdd64, 1, 2); err == nil {
		t.Fatal("bits.Add64 unexpectedly passed EvalScalarSSA")
	}
	if _, err := verify.EmitKernelSMT(fnAdd64, ksAdd, []byte("")); err == nil {
		t.Fatal("bits.Add64 unexpectedly passed EmitKernelSMT")
	}
	if _, err := verify.EmitKernel2HypersafetySMT(fnAdd64, ksAdd, verify.StandardTargets[2]); err == nil {
		t.Fatal("bits.Add64 unexpectedly passed EmitKernel2HypersafetySMT")
	}
}

func TestLLVMU128Mul64Eval(t *testing.T) {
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
	funcs, err := verify.ParseLLVMFunctions(irText)
	if err != nil {
		t.Fatalf("ParseLLVMFunctions: %v", err)
	}
	got, err := verify.EvalLLVMScalar(funcs["u128_mul64_hi"], -1, -1)
	if err != nil {
		t.Fatalf("EvalLLVMScalar(u128_mul64_hi): %v", err)
	}
	if got.Uint64() != ^uint64(0)-1 {
		t.Fatalf("u128_mul64_hi(-1,-1) = %#x, want %#x", got.Uint64(), ^uint64(0)-1)
	}
}
