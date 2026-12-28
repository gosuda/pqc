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

type ssaPkgCacheKey struct {
	goarch  string
	tags    string
	pkgPath string
}

type repoVerifySession struct {
	repoRoot       string
	manifest       Manifest
	manifestSpecs  map[string]KernelSpec
	specSMTRaw     []byte
	driverSrc      string
	pkgCache       map[ssaPkgCacheKey]*ssa.Package
	queries        map[string]string
	scalarPreconds map[string][]bigInterval
}

type repoManifestEntry struct {
	file     string
	driver   string
	required bool
}

// VerifyRepo validates every kernel in verify/pqctv.yml, verify/pqctv_phase2.yml,
// verify/pqctv_phase3.yml, and optional Go-only bitops manifests across all StandardTargets,
// emits Go-SSA-to-SMT equivalence and 2-hypersafety VCs across every target, lifts C23 LLVM IR
// to QF_BV + checks UB-absence/equivalence when c_harness is configured, and runs UBSan parity.
func VerifyRepo(ctx context.Context, repoRoot string, opts VerifyOptions) (Report, error) {
	manifests := []repoManifestEntry{
		{file: filepath.Join("verify", "pqctv.yml"), driver: cHarnessDriverSrc, required: true},
		{file: filepath.Join("verify", "pqctv_phase2.yml"), driver: phase2CHarnessDriverSrc, required: true},
		{file: filepath.Join("verify", "pqctv_phase3.yml"), driver: phase3CHarnessDriverSrc, required: true},
		{file: filepath.Join("verify", "pqctv_root_bitops.yml"), required: true},
		{file: filepath.Join("verify", "pqctv_cons_bitops.yml"), required: true},
		{file: filepath.Join("verify", "pqctv_exp_bitops.yml"), required: true},
	}
	var total Report
	total.CheckedTargets = len(StandardTargets)
	pkgCache := make(map[ssaPkgCacheKey]*ssa.Package)
	for _, mf := range manifests {
		path := filepath.Join(repoRoot, mf.file)
		if _, err := os.Stat(path); err != nil {
			if !mf.required && os.IsNotExist(err) {
				continue
			}
			return Report{}, err
		}
		rep, err := verifyManifest(ctx, manifestSpec{
			repoRoot:     repoRoot,
			manifestPath: path,
			driverSrc:    mf.driver,
			pkgCache:     pkgCache,
		}, opts)
		if err != nil {
			return Report{}, err
		}
		total.CheckedKernels += rep.CheckedKernels
		total.EmittedQueries += rep.EmittedQueries
		if len(rep.SolversRun) > 0 {
			total.SolversRun = rep.SolversRun
		}
		if rep.CHarnessIRPath != "" {
			total.CHarnessIRPath = rep.CHarnessIRPath
		}
	}
	return total, nil
}

// VerifyManifestFile validates a single manifest file against all StandardTargets.
func VerifyManifestFile(ctx context.Context, repoRoot, manifestPath string, opts VerifyOptions) (Report, error) {
	return verifyManifest(ctx, manifestSpec{repoRoot: repoRoot, manifestPath: manifestPath}, opts)
}

type manifestSpec struct {
	repoRoot     string
	manifestPath string
	driverSrc    string
	pkgCache     map[ssaPkgCacheKey]*ssa.Package
}

func verifyManifest(ctx context.Context, spec manifestSpec, opts VerifyOptions) (Report, error) {
	sess, err := initVerifySession(spec)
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

func initVerifySession(spec manifestSpec) (*repoVerifySession, error) {
	manifest, err := ParseManifest(spec.manifestPath)
	if err != nil {
		return nil, err
	}
	specSMTRaw, err := readSpecSMT(spec.repoRoot, manifest)
	if err != nil {
		return nil, err
	}
	specMap := make(map[string]KernelSpec, len(manifest.Kernels))
	for _, k := range manifest.Kernels {
		specMap[k.GoPkg+"."+k.GoFunc] = k
	}
	return &repoVerifySession{
		repoRoot:       spec.repoRoot,
		manifest:       manifest,
		manifestSpecs:  specMap,
		specSMTRaw:     specSMTRaw,
		driverSrc:      spec.driverSrc,
		pkgCache:       spec.pkgCache,
		queries:        make(map[string]string),
		scalarPreconds: make(map[string][]bigInterval),
	}, nil
}

func (s *repoVerifySession) finishExternalChecks(ctx context.Context, opts VerifyOptions) (Report, error) {
	irPath, err := s.verifyCHarnessLLVM(ctx, opts.RequireClang)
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
	pkgMap, err := s.loadTargetSSAPackageMap(ctx, tgt)
	if err != nil {
		return err
	}
	for _, ks := range s.manifest.Kernels {
		if err := s.verifyKernelOnTarget(pkgMap, ks, tgt); err != nil {
			return err
		}
	}
	return nil
}

func (s *repoVerifySession) loadTargetSSAPackageMap(ctx context.Context, tgt ArchTarget) (map[string]*ssa.Package, error) {
	pkgMap, dirOrder, byDir := s.collectUncachedManifestPkgs(tgt)
	for _, dir := range dirOrder {
		pkgs, err := loadPackagesInDir(ctx, dir, byDir[dir], tgt)
		if err != nil {
			return nil, err
		}
		for path, sp := range buildSSAPackageMap(pkgs) {
			pkgMap[path] = sp
			if s.pkgCache != nil {
				s.pkgCache[ssaPkgCacheKey{goarch: tgt.GOARCH, tags: tgt.Tags, pkgPath: path}] = sp
			}
		}
	}
	return pkgMap, nil
}

func (s *repoVerifySession) collectUncachedManifestPkgs(tgt ArchTarget) (map[string]*ssa.Package, []string, map[string][]string) {
	pkgMap := make(map[string]*ssa.Package)
	seen := make(map[string]bool)
	byDir := make(map[string][]string)
	var dirOrder []string
	for _, k := range s.manifest.Kernels {
		if seen[k.GoPkg] {
			continue
		}
		seen[k.GoPkg] = true
		if s.pkgCache != nil {
			if sp, ok := s.pkgCache[ssaPkgCacheKey{goarch: tgt.GOARCH, tags: tgt.Tags, pkgPath: k.GoPkg}]; ok {
				pkgMap[k.GoPkg] = sp
				continue
			}
		}
		dir := pkgModuleDir(s.repoRoot, k.GoPkg)
		if _, ok := byDir[dir]; !ok {
			dirOrder = append(dirOrder, dir)
		}
		byDir[dir] = append(byDir[dir], k.GoPkg)
	}
	return pkgMap, dirOrder, byDir
}

func pkgModuleDir(repoRoot, pkgPath string) string {
	if pkgPath == "gosuda.org/pqc/exp" || strings.HasPrefix(pkgPath, "gosuda.org/pqc/exp/") {
		return filepath.Join(repoRoot, "exp")
	}
	if pkgPath == "gosuda.org/pqc/conservative" || strings.HasPrefix(pkgPath, "gosuda.org/pqc/conservative/") {
		return filepath.Join(repoRoot, "conservative")
	}
	return repoRoot
}

func loadPackagesInDir(ctx context.Context, dir string, patterns []string, tgt ArchTarget) ([]*packages.Package, error) {
	cfg := &packages.Config{
		Context: ctx,
		Mode: packages.NeedName | packages.NeedFiles | packages.NeedSyntax |
			packages.NeedTypes | packages.NeedTypesInfo | packages.NeedImports | packages.NeedDeps,
		Dir: dir,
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
	_, ssaPkgs := ssautil.AllPackages(pkgs, ssa.SanityCheckFunctions)
	pkgMap := make(map[string]*ssa.Package, len(ssaPkgs))
	for _, sp := range ssaPkgs {
		if sp != nil && sp.Pkg != nil {
			sp.Build()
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
	if allParamsScalar(fn) {
		preMap, err := validateAndParseAllPreconds(fn, ks, tgt.WordBits)
		if err != nil {
			return fmt.Errorf("kernel %s preconds: %w", ks.Name, err)
		}
		ordered := make([]bigInterval, len(fn.Params))
		for i, p := range fn.Params {
			ordered[i] = preMap[p]
		}
		s.scalarPreconds[ks.Name] = ordered
	}
	return s.emitTargetSMTQueries(fn, ks, tgt)
}

func (s *repoVerifySession) emitTargetSMTQueries(fn *ssa.Function, ks KernelSpec, tgt ArchTarget) error {
	if len(s.specSMTRaw) == 0 {
		return nil
	}
	prefix := fmt.Sprintf("%s/%s/%s", tgt.GOARCH, tgt.Tags, ks.Name)
	q, err := EmitKernelSMTForTarget(fn, ks, s.specSMTRaw, tgt)
	if err != nil {
		return fmt.Errorf("kernel %s emit smt: %w", ks.Name, err)
	}
	if q != "" {
		s.queries[prefix] = q
	}
	q2, err := EmitKernel2HypersafetySMT(fn, ks, tgt)
	if err != nil {
		return fmt.Errorf("kernel %s emit 2-hypersafety smt: %w", ks.Name, err)
	}
	if q2 != "" {
		s.queries[prefix+"/ct2"] = q2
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
	driverSrc string
}

func (s *repoVerifySession) verifyCHarnessLLVM(ctx context.Context, require bool) (string, error) {
	if s.manifest.CHarness == "" {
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
		srcPath:   filepath.Join(s.repoRoot, s.manifest.CHarness),
		tmpDir:    tmpDir,
		manifest:  s.manifest,
		driverSrc: s.driverSrc,
	}
	if err := s.emitAndLiftLLVMIR(ctx, job); err != nil {
		return "", err
	}
	if err := verifyCHarnessBehavior(ctx, job); err != nil {
		return "", err
	}
	return job.srcPath, nil
}

func (s *repoVerifySession) emitAndLiftLLVMIR(ctx context.Context, job cHarnessJob) error {
	llPath := filepath.Join(job.tmpDir, "harness.ll")
	cmd := exec.CommandContext(ctx, job.clangPath, "-std=c23", "-O0", "-Xclang", "-disable-O0-optnone", "-S", "-emit-llvm", "-D__contract__(x)=", job.srcPath, "-o", llPath) //nolint:gosec // fixed clang invocation on repo harness
	if out, err := cmd.CombinedOutput(); err != nil {
		return fmt.Errorf("clang emit-llvm failed: %w\n%s", err, string(out))
	}
	if optPath, err := exec.LookPath("opt"); err == nil {
		optLL := filepath.Join(job.tmpDir, "harness_mem2reg.ll")
		optCmd := exec.CommandContext(ctx, optPath, "-passes=mem2reg", "-S", llPath, "-o", optLL) //nolint:gosec // fixed opt mem2reg pass
		if out, err := optCmd.CombinedOutput(); err != nil {
			return fmt.Errorf("opt -passes=mem2reg failed: %w\n%s", err, string(out))
		}
		llPath = optLL
	}
	irBytes, err := os.ReadFile(llPath) //nolint:gosec // temp file created in this function
	if err != nil {
		return fmt.Errorf("read llvm ir: %w", err)
	}
	irText := string(irBytes)
	if err := checkLLVMIRContent(irText, job.manifest); err != nil {
		return err
	}
	return s.verifyLiftedLLVMKernels(irText)
}

func (s *repoVerifySession) verifyLiftedLLVMKernels(irText string) error {
	llvmFuncs, err := ParseLLVMFunctions(irText)
	if err != nil {
		return fmt.Errorf("parse LLVM IR: %w", err)
	}
	for _, ks := range s.manifest.Kernels {
		if ks.CSymbol == "" {
			continue
		}
		fn, ok := llvmFuncs[ks.CSymbol]
		if !ok {
			return fmt.Errorf("C symbol @%s not lifted from LLVM IR", ks.CSymbol)
		}
		if err := s.verifyOneLLVMKernel(fn, ks); err != nil {
			return err
		}
	}
	return nil
}

func (s *repoVerifySession) verifyOneLLVMKernel(fn *LLVMFunc, ks KernelSpec) error {
	if preconds, isScalar := s.scalarPreconds[ks.Name]; isScalar {
		if err := VerifyLLVMScalarSemantics(fn, ks); err != nil {
			return fmt.Errorf("C-LLVM semantics/UB check for %s (@%s): %w", ks.Name, ks.CSymbol, err)
		}
		return s.emitLLVMScalarSMTQueries(fn, ks, preconds)
	}
	if err := VerifyLLVMArraySemantics(fn, ks); err != nil {
		return fmt.Errorf("C-LLVM array semantics/UB check for %s (@%s): %w", ks.Name, ks.CSymbol, err)
	}
	if len(s.specSMTRaw) > 0 {
		q, err := EmitLLVMArrayKernelSMT(fn, ks, s.specSMTRaw)
		if err != nil {
			return fmt.Errorf("emit C-LLVM array SMT for %s: %w", ks.Name, err)
		}
		s.queries["llvm/"+ks.CSymbol] = q
	}
	return nil
}

func (s *repoVerifySession) emitLLVMScalarSMTQueries(fn *LLVMFunc, ks KernelSpec, preconds []bigInterval) error {
	if len(s.specSMTRaw) == 0 {
		return nil
	}
	q, err := EmitLLVMKernelSMT(fn, ks, preconds, s.specSMTRaw)
	if err != nil {
		return fmt.Errorf("emit C-LLVM SMT for %s: %w", ks.Name, err)
	}
	s.queries["llvm/"+ks.CSymbol] = q
	ubQ, err := EmitLLVMKernelUBSMT(fn, ks, preconds)
	if err != nil {
		return fmt.Errorf("emit C-LLVM UB SMT for %s: %w", ks.Name, err)
	}
	if ubQ != "" {
		s.queries["llvm/"+ks.CSymbol+"/ub"] = ubQ
	}
	return nil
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
extern uint16_t mlkem_c_canonicalize(int16_t a);
extern uint32_t mlkem_c_pack12_pair(uint16_t t0, uint16_t t1);
extern uint8_t mlkem_c_compress1(uint16_t x);
extern uint16_t mlkem_c_decompress1(uint8_t y);
extern uint8_t mlkem_c_compress4(uint16_t x);
extern uint16_t mlkem_c_decompress4(uint8_t y);
extern uint8_t mlkem_c_compress5(uint16_t x);
extern uint16_t mlkem_c_decompress5(uint8_t y);
extern uint16_t mlkem_c_compress10(uint16_t x);
extern uint16_t mlkem_c_decompress10(uint16_t y);
extern uint16_t mlkem_c_compress11(uint16_t x);
extern uint16_t mlkem_c_decompress11(uint16_t y);
extern int32_t mldsa_c_montgomery_reduce(int64_t a);
extern int32_t mldsa_c_reduce32(int32_t a);
extern uint32_t mldsa_c_freeze(int32_t a);
extern uint64_t mldsa_c_power2round_packed(uint32_t a);
extern uint64_t mldsa_c_decompose95232_packed(uint32_t r);
extern uint64_t mldsa_c_decompose261888_packed(uint32_t r);
extern uint32_t mldsa_c_usehint95232(uint8_t hint, uint32_t r);
extern uint32_t mldsa_c_usehint261888(uint8_t hint, uint32_t r);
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
        uint16_t c = mlkem_c_canonicalize((int16_t)x);
        if (c >= 3329 || ((x - (int32_t)c) % 3329) != 0) return 10;
    }
    if (mlkem_c_pack12_pair(3328U, 1665U) != (3328U | (1665U << 12))) return 24;
    if (mlkem_c_pack12_pair(0U, 3328U) != (3328U << 12)) return 25;
    for (uint16_t x = 0; x < 3329; x++) {
        if (mlkem_c_compress1(x) != (uint8_t)((((uint32_t)x * 4U + 3329U) / 6658U) & 1U)) return 11;
        if (mlkem_c_compress4(x) != (uint8_t)((((uint32_t)x * 32U + 3329U) / 6658U) & 15U)) return 2;
        if (mlkem_c_compress5(x) != (uint8_t)((((uint64_t)x * 64ULL + 3329ULL) / 6658ULL) & 31ULL)) return 12;
        if (mlkem_c_compress10(x) != (uint16_t)((((uint64_t)x * 2048ULL + 3329ULL) / 6658ULL) & 1023ULL)) return 6;
        if (mlkem_c_compress11(x) != (uint16_t)((((uint64_t)x * 4096ULL + 3329ULL) / 6658ULL) & 2047ULL)) return 13;
    }
    if (mlkem_c_decompress1(0) != 0 || mlkem_c_decompress1(1) != 1665) return 14;
    for (uint8_t y = 0; y < 16; y++) {
        if (mlkem_c_decompress4(y) != (uint16_t)(((uint32_t)y * 3329U + 8U) >> 4)) return 7;
    }
    for (uint8_t y = 0; y < 32; y++) {
        if (mlkem_c_decompress5(y) != (uint16_t)(((uint32_t)y * 3329U + 16U) >> 5)) return 15;
    }
    for (uint16_t y = 0; y < 1024; y++) {
        if (mlkem_c_decompress10(y) != (uint16_t)(((uint32_t)y * 3329U + 512U) >> 10)) return 16;
    }
    for (uint16_t y = 0; y < 2048; y++) {
        if (mlkem_c_decompress11(y) != (uint16_t)(((uint32_t)y * 3329U + 1024U) >> 11)) return 17;
    }
    for (int32_t a = -109084672; a <= 109084671; a += 2003) {
        int16_t r = mlkem_c_montgomery_reduce(a);
        int64_t diff = (int64_t)r * 65536LL - (int64_t)a;
        if (r <= -3329 || r >= 3329 || (diff % 3329LL) != 0) return 3;
    }
    const int64_t dsa_samples[9] = {
        -17996808470921216LL, -17996808470921215LL, -17996804184334337LL,
        -8380417LL * 8380417LL, -8380417LL, 0LL, 8380417LL, 17996804175953920LL, 17996808470921215LL
    };
    for (int i = 0; i < 9; i++) {
        int32_t r = mldsa_c_montgomery_reduce(dsa_samples[i]);
        int64_t rem = ((int64_t)r * 4193792LL - (dsa_samples[i] % 8380417LL)) % 8380417LL;
        if (r <= -8380417 || r >= 8380417 || rem != 0) return 8;
    }
    const int32_t r32_samples[8] = {-2147483648, -2143289344, -8380417, -4190209, 0, 8380417, 100000000, 2143289343};
    for (int i = 0; i < 8; i++) {
        int32_t r = mldsa_c_reduce32(r32_samples[i]);
        if (r < -6283009 || r > 6283008 || (((int64_t)r32_samples[i] - (int64_t)r) % 8380417LL) != 0) return 9;
        uint32_t f = mldsa_c_freeze(r32_samples[i]);
        if (f >= 8380417U || (((int64_t)r32_samples[i] - (int64_t)f) % 8380417LL) != 0) return 18;
    }
    if ((mldsa_c_power2round_packed(8380416U) >> 32) != 1023ULL) return 19;
    if ((mldsa_c_decompose95232_packed(8285185U) >> 32) != 0ULL) return 20;
    if ((mldsa_c_decompose261888_packed(8118529U) >> 32) != 0ULL) return 21;
    if (mldsa_c_usehint95232(1U, 0U) != 43U) return 22;
    if (mldsa_c_usehint261888(1U, 0U) != 15U) return 23;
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
	src := job.driverSrc
	if src == "" {
		src = cHarnessDriverSrc
	}
	if err := os.WriteFile(driverPath, []byte(src), 0o600); err != nil {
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
