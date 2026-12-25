package verify

import (
	"context"
	"fmt"
	"go/types"
	"os"
	"os/exec"
	"path/filepath"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// ArchTarget represents one (word-width, endianness, tags) verification instantiation.
type ArchTarget struct {
	GOARCH    string
	Tags      string
	WordBits  int
	BigEndian bool
}

// StandardTargets enumerates all four {32, 64} x {LE, BE} Go platforms plus purego fallback on LE.
var StandardTargets = []ArchTarget{
	{GOARCH: "386", Tags: "", WordBits: 32, BigEndian: false},
	{GOARCH: "mips", Tags: "", WordBits: 32, BigEndian: true},
	{GOARCH: "amd64", Tags: "", WordBits: 64, BigEndian: false},
	{GOARCH: "s390x", Tags: "", WordBits: 64, BigEndian: true},
	{GOARCH: "amd64", Tags: "purego", WordBits: 64, BigEndian: false},
}

// VerifyOptions controls fail-closed requirements for external verification tools.
type VerifyOptions struct {
	RequireSolvers bool
	RequireClang   bool
}

// Report captures verification outcomes across all kernels and targets.
type Report struct {
	CheckedKernels int
	CheckedTargets int
	EmittedQueries int
	SolversRun     []string
	CHarnessIRPath string
}

type repoVerifySession struct {
	repoRoot      string
	manifest      Manifest
	manifestSpecs map[string]KernelSpec
	specSMTRaw    []byte
	queries       map[string]string
}

// VerifyRepo validates every kernel in verify/pqctv.yml across all StandardTargets,
// emits and verifies Go-SSA-to-SMT equivalence VCs, and validates C23 LLVM IR & UBSan parity.
func VerifyRepo(ctx context.Context, repoRoot string, opts VerifyOptions) (Report, error) {
	sess, err := initVerifySession(repoRoot)
	if err != nil {
		return Report{}, err
	}
	for _, tgt := range StandardTargets {
		if err := sess.verifyTarget(ctx, tgt); err != nil {
			return Report{}, fmt.Errorf("pqctv[%s/%s]: %w", tgt.GOARCH, tgt.Tags, err)
		}
	}
	return sess.finishExternalChecks(ctx, opts)
}

func initVerifySession(repoRoot string) (*repoVerifySession, error) {
	manifest, err := ParseManifest(filepath.Join(repoRoot, "verify", "pqctv.yml"))
	if err != nil {
		return nil, err
	}
	specSMTRaw, err := readSpecSMT(repoRoot, manifest)
	if err != nil {
		return nil, err
	}
	specMap := make(map[string]KernelSpec, len(manifest.Kernels))
	for _, k := range manifest.Kernels {
		specMap[k.GoPkg+"."+k.GoFunc] = k
	}
	return &repoVerifySession{
		repoRoot:      repoRoot,
		manifest:      manifest,
		manifestSpecs: specMap,
		specSMTRaw:    specSMTRaw,
		queries:       make(map[string]string),
	}, nil
}

func (s *repoVerifySession) finishExternalChecks(ctx context.Context, opts VerifyOptions) (Report, error) {
	irPath, err := verifyCHarnessLLVM(ctx, s.repoRoot, s.manifest, opts.RequireClang)
	if err != nil {
		return Report{}, err
	}
	solvers, err := runExternalSolvers(ctx, s.manifest, s.queries, opts.RequireSolvers)
	if err != nil {
		return Report{}, err
	}
	return Report{
		CheckedKernels: len(s.manifest.Kernels),
		CheckedTargets: len(StandardTargets),
		EmittedQueries: len(s.queries),
		SolversRun:     solvers,
		CHarnessIRPath: irPath,
	}, nil
}

func (s *repoVerifySession) verifyTarget(ctx context.Context, tgt ArchTarget) error {
	pkgs, err := loadTargetPackages(ctx, s.repoRoot, s.manifest, tgt)
	if err != nil {
		return err
	}
	pkgMap := buildSSAPackageMap(pkgs)
	for _, ks := range s.manifest.Kernels {
		if err := s.verifyKernelOnTarget(pkgMap, ks, tgt); err != nil {
			return err
		}
	}
	return nil
}

func loadTargetPackages(ctx context.Context, repoRoot string, m Manifest, tgt ArchTarget) ([]*packages.Package, error) {
	pkgSet := make(map[string]bool)
	var patterns []string
	for _, k := range m.Kernels {
		if !pkgSet[k.GoPkg] {
			pkgSet[k.GoPkg] = true
			patterns = append(patterns, k.GoPkg)
		}
	}
	cfg := &packages.Config{
		Context: ctx,
		Mode: packages.NeedName | packages.NeedFiles | packages.NeedSyntax |
			packages.NeedTypes | packages.NeedTypesInfo | packages.NeedImports | packages.NeedDeps,
		Dir: repoRoot,
		Env: append(os.Environ(), "CGO_ENABLED=0", "GOOS=linux", "GOARCH="+tgt.GOARCH),
	}
	if tgt.Tags != "" {
		cfg.BuildFlags = []string{"-tags=" + tgt.Tags}
	}
	pkgs, err := packages.Load(cfg, patterns...) //nolint:contextcheck // ctx passed via packages.Config.Context
	if err != nil {
		return nil, fmt.Errorf("load packages: %w", err)
	}
	for _, p := range pkgs {
		if len(p.Errors) > 0 {
			return nil, fmt.Errorf("package %s errors: %w", p.PkgPath, p.Errors[0])
		}
		if err := CheckNoUintptrTypes(p); err != nil {
			return nil, err
		}
	}
	return pkgs, nil
}

func buildSSAPackageMap(pkgs []*packages.Package) map[string]*ssa.Package {
	prog, ssaPkgs := ssautil.AllPackages(pkgs, ssa.SanityCheckFunctions)
	prog.Build()
	pkgMap := make(map[string]*ssa.Package, len(ssaPkgs))
	for _, sp := range ssaPkgs {
		if sp != nil && sp.Pkg != nil {
			pkgMap[sp.Pkg.Path()] = sp
		}
	}
	return pkgMap
}

func (s *repoVerifySession) verifyKernelOnTarget(pkgMap map[string]*ssa.Package, ks KernelSpec, tgt ArchTarget) error {
	sp := pkgMap[ks.GoPkg]
	if sp == nil {
		return fmt.Errorf("missing SSA package %s", ks.GoPkg)
	}
	fn := sp.Func(ks.GoFunc)
	if fn == nil {
		return fmt.Errorf("missing SSA function %s.%s", ks.GoPkg, ks.GoFunc)
	}
	if err := verifySSAWithManifest(fn, ks, tgt, s.manifestSpecs); err != nil {
		return fmt.Errorf("kernel %s: %w", ks.Name, err)
	}
	if err := VerifyGoSSAFunctionalSemantics(fn, ks); err != nil {
		return fmt.Errorf("kernel %s functional equivalence: %w", ks.Name, err)
	}
	return s.maybeEmitSMT(fn, ks, tgt)
}

func (s *repoVerifySession) maybeEmitSMT(fn *ssa.Function, ks KernelSpec, tgt ArchTarget) error {
	if tgt.GOARCH != "amd64" || tgt.Tags != "" || len(s.specSMTRaw) == 0 {
		return nil
	}
	q, err := EmitKernelSMT(fn, ks, s.specSMTRaw)
	if err != nil {
		return fmt.Errorf("kernel %s emit smt: %w", ks.Name, err)
	}
	if q != "" {
		s.queries[ks.Name] = q
	}
	return nil
}

// CheckNoUintptrTypes uses go/types to reject ANY uintptr expression, alias, conversion, or variable
// inside verified kernel packages (closing AST-only bypasses such as `type u = uintptr`).
func CheckNoUintptrTypes(pkg *packages.Package) error {
	for expr, tv := range pkg.TypesInfo.Types {
		if tv.Type != nil && isUintptrType(tv.Type) {
			return fmt.Errorf("forbidden uintptr expression at %s (use unsafe.Add only)", pkg.Fset.Position(expr.Pos()))
		}
	}
	for id, obj := range pkg.TypesInfo.Defs {
		if obj != nil && obj.Type() != nil && isUintptrType(obj.Type()) {
			return fmt.Errorf("forbidden uintptr declaration %q at %s", id.Name, pkg.Fset.Position(id.Pos()))
		}
	}
	return nil
}

func isUintptrType(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Kind() == types.Uintptr
}

type cHarnessJob struct {
	clangPath string
	srcPath   string
	tmpDir    string
	manifest  Manifest
}

func verifyCHarnessLLVM(ctx context.Context, repoRoot string, m Manifest, require bool) (string, error) {
	if m.CHarness == "" {
		return "", nil
	}
	clangPath, err := exec.LookPath("clang")
	if err != nil {
		if require {
			return "", fmt.Errorf("required clang compiler not found in PATH")
		}
		return "", nil
	}
	tmpDir, err := os.MkdirTemp("", "pqctv-llvm-*")
	if err != nil {
		return "", fmt.Errorf("mktemp: %w", err)
	}
	defer os.RemoveAll(tmpDir)

	job := cHarnessJob{
		clangPath: clangPath,
		srcPath:   filepath.Join(repoRoot, m.CHarness),
		tmpDir:    tmpDir,
		manifest:  m,
	}
	if err := emitAndCheckLLVMIR(ctx, job); err != nil {
		return "", err
	}
	if err := verifyCHarnessBehavior(ctx, job); err != nil {
		return "", err
	}
	return job.srcPath, nil
}

func emitAndCheckLLVMIR(ctx context.Context, job cHarnessJob) error {
	llPath := filepath.Join(job.tmpDir, "harness.ll")
	cmd := exec.CommandContext(ctx, job.clangPath, "-std=c23", "-O0", "-Xclang", "-disable-O0-optnone", "-S", "-emit-llvm", "-D__contract__(x)=", job.srcPath, "-o", llPath) //nolint:gosec // fixed clang invocation on repo harness
	if out, err := cmd.CombinedOutput(); err != nil {
		return fmt.Errorf("clang emit-llvm failed: %w\n%s", err, string(out))
	}
	if optPath, optErr := exec.LookPath("opt"); optErr == nil {
		optLL := filepath.Join(job.tmpDir, "harness.mem2reg.ll")
		optCmd := exec.CommandContext(ctx, optPath, "-passes=mem2reg", "-S", llPath, "-o", optLL) //nolint:gosec // fixed opt invocation
		if out, err := optCmd.CombinedOutput(); err != nil {
			return fmt.Errorf("opt mem2reg failed: %w\n%s", err, string(out))
		}
		llPath = optLL
	}
	irBytes, err := os.ReadFile(llPath) //nolint:gosec // temp file created in this function
	if err != nil {
		return fmt.Errorf("read llvm ir: %w", err)
	}
	return checkLLVMIRContent(string(irBytes), job.manifest)
}

func checkLLVMIRContent(irText string, m Manifest) error {
	for _, k := range m.Kernels {
		if k.CSymbol != "" && !strings.Contains(irText, "@"+k.CSymbol+"(") {
			return fmt.Errorf("C harness LLVM IR missing symbol @%s", k.CSymbol)
		}
	}
	for _, badOp := range []string{" sdiv ", " udiv ", " srem ", " urem "} {
		if strings.Contains(irText, badOp) {
			return fmt.Errorf("C harness LLVM IR contains forbidden division/remainder op %q", strings.TrimSpace(badOp))
		}
	}
	return nil
}

const cHarnessDriverSrc = `
#include <stdint.h>
#include <stddef.h>

extern int16_t mlkem_c_montgomery_reduce(int32_t a);
extern int16_t mlkem_c_barrett_reduce(int16_t a);
extern uint8_t mlkem_c_compress4(uint16_t x);
extern void gf2_c_xor_block8(uint64_t dst[restrict 8], const uint64_t src[restrict 8]);
extern void keccak_c_f1600_round(uint64_t a[25], uint64_t rc);

static const uint64_t RC[24] = {
    0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808AULL, 0x8000000080008000ULL,
    0x000000000000808BULL, 0x0000000080000001ULL, 0x8000000080008081ULL, 0x8000000000008009ULL,
    0x000000000000008AULL, 0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000AULL,
    0x000000008000808BULL, 0x800000000000008BULL, 0x8000000000008089ULL, 0x8000000000008003ULL,
    0x8000000000008002ULL, 0x8000000000000080ULL, 0x000000000000800AULL, 0x800000008000000AULL,
    0x8000000080008081ULL, 0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL,
};

int main(void) {
    for (int32_t x = -32768; x <= 32767; x++) {
        int16_t r = mlkem_c_barrett_reduce((int16_t)x);
        if (r < -1664 || r > 1664 || ((x - r) % 3329) != 0) return 1;
    }
    for (uint16_t x = 0; x < 3329; x++) {
        uint8_t got = mlkem_c_compress4(x);
        uint8_t want = (uint8_t)((((uint32_t)x * 32U + 3329U) / 6658U) & 15U);
        if (got != want) return 2;
    }
    for (int32_t a = -109084672; a <= 109084671; a += 2003) {
        int16_t r = mlkem_c_montgomery_reduce(a);
        int64_t diff = (int64_t)r * 65536LL - (int64_t)a;
        if (r <= -3329 || r >= 3329 || (diff % 3329LL) != 0) return 3;
    }
    uint64_t d[8] = {1,2,3,4,5,6,7,8}, s[8] = {8,7,6,5,4,3,2,1};
    gf2_c_xor_block8(d, s);
    for (int i = 0; i < 8; i++) {
        if (d[i] != ((uint64_t)(i+1) ^ (uint64_t)(8-i))) return 4;
    }
    uint64_t k[25] = {0};
    k[0] = 0x06ULL;
    k[16] = 0x8000000000000000ULL;
    for (int r = 0; r < 24; r++) {
        keccak_c_f1600_round(k, RC[r]);
    }
    if (k[0] != 0x66d71ebff8c6ffa7ULL || k[1] != 0x62d661a05647c151ULL ||
        k[2] != 0xfa493be44dff80f5ULL || k[3] != 0x4a43f8804b0ad882ULL) return 5;
    return 0;
}
`

func verifyCHarnessBehavior(ctx context.Context, job cHarnessJob) error {
	driverPath := filepath.Join(job.tmpDir, "driver.c")
	binPath := filepath.Join(job.tmpDir, "driver")
	if err := os.WriteFile(driverPath, []byte(cHarnessDriverSrc), 0o600); err != nil {
		return err
	}
	buildCmd := exec.CommandContext(ctx, job.clangPath, "-std=c23", "-O0", "-Wall", "-Wextra", "-Werror", "-fsanitize=undefined", job.srcPath, driverPath, "-o", binPath) //nolint:gosec // fixed clang UBSan build
	if out, err := buildCmd.CombinedOutput(); err != nil {
		return fmt.Errorf("clang UBSan build failed: %w\n%s", err, string(out))
	}
	runCmd := exec.CommandContext(ctx, binPath) //nolint:gosec // temp binary built in this function
	if out, err := runCmd.CombinedOutput(); err != nil {
		return fmt.Errorf("C harness UBSan execution failed: %w\n%s", err, string(out))
	}
	return nil
}
