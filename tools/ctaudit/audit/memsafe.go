package audit

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

type memSafeStats struct {
	Modules            int
	Packages           int
	Functions          int
	GobraSkippedFuncs  int
	SitesChecked       int
	GobraBoundaryCalls int
}

type memSafeReport struct {
	Stats    memSafeStats
	Findings []memSafeFinding
}

type moduleTarget struct {
	name string
	dir  string
}

// CheckMemSafe runs Layer 2 SSA memory-safety verification and Gobra boundary precondition
// enforcement across 100% of non-test production packages in root, conservative, and exp modules.
func CheckMemSafe(ctx context.Context, repoRoot string) error {
	report, err := runMemSafeAudit(ctx, repoRoot)
	if err != nil {
		return err
	}
	if len(report.Findings) > 0 {
		lines := make([]string, len(report.Findings))
		for i, f := range report.Findings {
			lines[i] = f.String()
		}
		return fmt.Errorf("memsafe violations (%d):\n%s", len(lines), strings.Join(lines, "\n"))
	}
	return nil
}

func runMemSafeAudit(ctx context.Context, repoRoot string) (memSafeReport, error) {
	absRoot, err := filepath.Abs(repoRoot)
	if err != nil {
		return memSafeReport{}, fmt.Errorf("memsafe abs root: %w", err)
	}
	gobra, err := loadGobraManifest(absRoot)
	if err != nil {
		return memSafeReport{}, err
	}
	mods, err := discoverAuditModules(absRoot, gobra)
	if err != nil {
		return memSafeReport{}, err
	}
	var report memSafeReport
	report.Stats.Modules = len(mods)
	goWorkEnv := resolveGoWorkEnv(absRoot)
	cfg := moduleAuditConfig{
		absRoot:   absRoot,
		goWorkEnv: goWorkEnv,
		gobra:     gobra,
		report:    &report,
	}
	for _, mod := range mods {
		if err := auditModule(ctx, mod, cfg); err != nil {
			return report, err
		}
	}
	return report, nil
}

type moduleAuditConfig struct {
	absRoot   string
	goWorkEnv string
	gobra     *gobraIndex
	report    *memSafeReport
}

func discoverAuditModules(absRoot string, gobra *gobraIndex) ([]moduleTarget, error) {
	if _, err := os.Stat(filepath.Join(absRoot, "go.mod")); err != nil {
		return nil, fmt.Errorf("memsafe root go.mod: %w", err)
	}
	mods := []moduleTarget{{name: "root", dir: absRoot}}
	for _, sub := range []string{"conservative", "exp"} {
		subDir := filepath.Join(absRoot, sub)
		if _, err := os.Stat(filepath.Join(subDir, "go.mod")); err == nil {
			mods = append(mods, moduleTarget{name: sub, dir: subDir})
		} else if gobra.shards[sub] {
			return nil, fmt.Errorf("memsafe manifest references shard %q but %s/go.mod not found", sub, sub)
		}
	}
	return mods, nil
}

func resolveGoWorkEnv(absRoot string) string {
	gw := filepath.Join(absRoot, "go.work")
	if _, err := os.Stat(gw); err == nil {
		return "GOWORK=" + gw
	}
	return "GOWORK=off"
}

func auditModule(ctx context.Context, mod moduleTarget, cfg moduleAuditConfig) error {
	loaded, err := loadModulePackages(ctx, mod.dir, cfg.goWorkEnv)
	if err != nil {
		return fmt.Errorf("memsafe load module %s: %w", mod.name, err)
	}
	filtered := filterProductionPackages(loaded)
	if len(filtered) == 0 {
		return nil
	}
	prog, ssaPkgs := ssautil.AllPackages(filtered, ssa.InstantiateGenerics)
	prog.Build()

	targetPkgs, pkgSyntax := indexLoadedSSAPkgs(filtered, ssaPkgs, &cfg.report.Stats)
	allFuncs := collectModuleFunctions(prog, targetPkgs)
	summaries := buildSummaries(prog, filtered, allFuncs)

	runCtx := &auditRunCtx{
		repoRoot:     cfg.absRoot,
		gobra:        cfg.gobra,
		summaries:    summaries,
		pkgSyntax:    pkgSyntax,
		auditedAnons: make(map[*ssa.Function]bool),
		stats:        &cfg.report.Stats,
		findings:     &cfg.report.Findings,
	}
	auditTargetFunctions(runCtx, allFuncs, targetPkgs)
	return nil
}

func indexLoadedSSAPkgs(
	filtered []*packages.Package,
	ssaPkgs []*ssa.Package,
	stats *memSafeStats,
) (map[*ssa.Package]bool, map[string]*packages.Package) {
	pkgSyntax := make(map[string]*packages.Package, len(filtered))
	targetPkgs := make(map[*ssa.Package]bool, len(ssaPkgs))
	for i, sp := range ssaPkgs {
		if sp == nil {
			continue
		}
		targetPkgs[sp] = true
		pkgSyntax[filtered[i].PkgPath] = filtered[i]
		stats.Packages++
	}
	return targetPkgs, pkgSyntax
}

func auditTargetFunctions(runCtx *auditRunCtx, allFuncs []*ssa.Function, targetPkgs map[*ssa.Package]bool) {
	for _, fn := range allFuncs {
		if targetPkgs[fn.Pkg] && fn.Parent() == nil {
			runCtx.auditFunction(fn, nil, nil)
		}
	}
	for _, fn := range allFuncs {
		if targetPkgs[fn.Pkg] && fn.Parent() != nil && !runCtx.auditedAnons[fn] {
			runCtx.auditFunction(fn, nil, nil)
		}
	}
}

func loadModulePackages(ctx context.Context, modDir, goWorkEnv string) ([]*packages.Package, error) {
	cfg := &packages.Config{
		Context: ctx,
		Mode:    packages.LoadAllSyntax,
		Dir:     modDir,
		Env:     append(os.Environ(), "CGO_ENABLED=0", goWorkEnv),
		Tests:   false,
	}
	pkgs, err := packages.Load(cfg, "./...") //nolint:contextcheck // ctx passed via packages.Config.Context
	if err != nil {
		return nil, err
	}
	for _, p := range pkgs {
		if len(p.Errors) > 0 {
			return nil, fmt.Errorf("package %s: %w", p.PkgPath, p.Errors[0])
		}
	}
	return pkgs, nil
}

func filterProductionPackages(pkgs []*packages.Package) []*packages.Package {
	out := make([]*packages.Package, 0, len(pkgs))
	for _, p := range pkgs {
		if isExcludedAuditPkg(p) {
			continue
		}
		out = append(out, p)
	}
	return out
}

func isExcludedAuditPkg(p *packages.Package) bool {
	if p == nil || len(p.GoFiles) == 0 {
		return true
	}
	path := p.PkgPath
	for _, seg := range []string{"/tools/", "/test/", "/verify/"} {
		if strings.Contains(path, seg) {
			return true
		}
	}
	for _, suffix := range []string{"/tools", "/test", "/verify", "/cgodiff", "/sigtest", "/statefultest"} {
		if strings.HasSuffix(path, suffix) {
			return true
		}
	}
	// Exclude test-only helper packages that import the Go testing framework.
	if _, importsTesting := p.Imports["testing"]; importsTesting {
		return true
	}
	return false
}

func collectModuleFunctions(prog *ssa.Program, targetPkgs map[*ssa.Package]bool) []*ssa.Function {
	var funcs []*ssa.Function
	seen := make(map[*ssa.Function]bool)
	for fn := range ssautil.AllFunctions(prog) {
		if fn == nil || fn.Pkg == nil || seen[fn] {
			continue
		}
		// Include all target-package functions plus same-repo dependency functions for summaries.
		if !targetPkgs[fn.Pkg] && !isRepoDependencyPkg(fn.Pkg) {
			continue
		}
		if !isAuditedSSAFunc(fn) {
			continue
		}
		seen[fn] = true
		funcs = append(funcs, fn)
	}
	slices.SortFunc(funcs, func(a, b *ssa.Function) int {
		return strings.Compare(ssaFuncSymbol(a), ssaFuncSymbol(b))
	})
	return funcs
}

func isRepoDependencyPkg(sp *ssa.Package) bool {
	if sp == nil || sp.Pkg == nil {
		return false
	}
	return strings.HasPrefix(sp.Pkg.Path(), "gosuda.org/pqc")
}

func isAuditedSSAFunc(fn *ssa.Function) bool {
	if len(fn.Blocks) == 0 {
		return false
	}
	if fn.Synthetic == "" || fn.Synthetic == "package initializer" || strings.HasPrefix(fn.Synthetic, "instance of ") {
		return true
	}
	return false
}
