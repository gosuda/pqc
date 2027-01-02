package extract

import (
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"go/constant"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/ir"
	"gosuda.org/pqc/tools/ctaudit/internal/ssagraph"
)

// Extract runs a single-pass Go SSA+VTA extraction across all 14 protocol packages,
// proves public API VTA reachability for all 11 families, lifts target internal
// helpers fail-closed into ir.ProgramIR, hashes extracted Go source files, and
// cross-checks every extracted domain against spec/protocol/*.yml.
func Extract(repoRoot, specDir string) (*ir.ProgramIR, *SpecSet, error) {
	absRoot, err := canonicalRootDir(repoRoot)
	if err != nil {
		return nil, nil, err
	}
	specs, err := LoadSpecSet(specDir)
	if err != nil {
		return nil, nil, err
	}
	cfg := ssagraph.BuildConfig("linux", "amd64", nil)
	g, err := ssagraph.BuildVTA("go2pv", absRoot, cfg, TargetPackages()...)
	if err != nil {
		return nil, nil, err
	}
	return extractFamilies(absRoot, g, specs)
}

func canonicalRootDir(repoRoot string) (string, error) {
	absRoot, err := filepath.Abs(repoRoot)
	if err != nil {
		return "", fmt.Errorf("abs repo root: %w", err)
	}
	if eval, err := filepath.EvalSymlinks(absRoot); err == nil {
		return eval, nil
	}
	return absRoot, nil
}

type pkgConstKey struct {
	pkg string
	val string
}

type extractEnv struct {
	absRoot    string
	graph      *ssagraph.Graph
	specs      *SpecSet
	constFiles map[pkgConstKey][]string
}

func extractFamilies(absRoot string, g *ssagraph.Graph, specs *SpecSet) (*ir.ProgramIR, *SpecSet, error) {
	env := extractEnv{
		absRoot:    absRoot,
		graph:      g,
		specs:      specs,
		constFiles: indexStringConstFiles(g.Program),
	}
	progIR := &ir.ProgramIR{
		SchemaVersion: ir.SchemaVersion,
		Families:      make(map[string]*ir.FamilyIR),
	}
	allFiles := make(map[string]string)
	var errs []error
	for _, fm := range Manifest() {
		famIR, err := env.extractOneFamily(fm)
		if err != nil {
			errs = append(errs, err)
			continue
		}
		progIR.Families[fm.Family] = famIR
		for _, gf := range famIR.GoFiles {
			allFiles[gf.Path] = gf.SHA256
		}
	}
	if len(errs) > 0 {
		return nil, nil, errors.Join(errs...)
	}
	if err := validateAllSpecDomainsUsed(progIR, specs); err != nil {
		return nil, nil, err
	}
	progIR.AllGoFiles = digestsFromMap(allFiles)
	return progIR, specs, nil
}

func (e extractEnv) extractOneFamily(fm FamilyManifest) (*ir.FamilyIR, error) {
	reached, err := e.graph.Reachable(fm.PublicRoots)
	if err != nil {
		return nil, fmt.Errorf("family %s VTA roots: %w", fm.Family, err)
	}
	lc := newLiftContext(e.absRoot, e.graph)
	roles, helperSyms, err := liftFamilyHelpers(e.graph, fm, reached, lc)
	if err != nil {
		return nil, err
	}
	domains, err := matchFamilyDomains(fm, e.specs, lc.constStrings)
	if err != nil {
		return nil, err
	}
	for _, val := range domains {
		for pkg := range lc.visitedPkgs {
			for _, f := range e.constFiles[pkgConstKey{pkg: pkg, val: val}] {
				lc.sourceFiles[f] = true
				lc.moduleFiles[f] = true
			}
		}
	}
	goFiles, err := hashSourceFiles(e.absRoot, lc.sourceFiles, lc.moduleFiles)
	if err != nil {
		return nil, fmt.Errorf("family %s hash files: %w", fm.Family, err)
	}
	return &ir.FamilyIR{
		Family:      fm.Family,
		GoFiles:     goFiles,
		PublicRoots: slices.Clone(fm.PublicRoots),
		Helpers:     helperSyms,
		Domains:     domains,
		Roles:       roles,
		Primitives:  lc.primitives,
	}, nil
}

func liftFamilyHelpers(
	g *ssagraph.Graph,
	fm FamilyManifest,
	reached map[string]bool,
	lc *liftContext,
) ([]ir.RoleIR, []string, error) {
	roles := make([]ir.RoleIR, 0, len(fm.Helpers))
	syms := make([]string, 0, len(fm.Helpers))
	var errs []error
	for _, hs := range fm.Helpers {
		if !reached[hs.Symbol] {
			errs = append(errs, fmt.Errorf("family %s: target helper %s is not VTA-reachable from public API roots",
				fm.Family, hs.Symbol))
			continue
		}
		fns := g.ByName[hs.Symbol]
		if len(fns) != 1 {
			errs = append(errs, fmt.Errorf("family %s: target helper %s resolved to %d SSA functions (want 1)",
				fm.Family, hs.Symbol, len(fns)))
			continue
		}
		role, err := lc.liftRole(hs.RoleName, fns[0])
		if err != nil {
			errs = append(errs, fmt.Errorf("family %s: %w", fm.Family, err))
			continue
		}
		roles = append(roles, role)
		syms = append(syms, hs.Symbol)
	}
	if len(errs) > 0 {
		return nil, nil, errors.Join(errs...)
	}
	return roles, syms, nil
}

func matchFamilyDomains(fm FamilyManifest, specs *SpecSet, observed map[string]bool) (map[string]string, error) {
	spec := specs.ByFamily[fm.SpecFamily]
	if spec == nil {
		return nil, fmt.Errorf("family %s: missing YAML spec %q", fm.Family, fm.SpecFamily)
	}
	matched := make(map[string]string)
	for k, v := range spec.Domains {
		if observed[v] {
			matched[k] = v
		}
	}
	collectCompanionDomains(fm.SpecFamily, specs, observed, matched)
	if err := checkRequiredFamilyDomains(fm.Family, matched); err != nil {
		return nil, err
	}
	return matched, nil
}

func collectCompanionDomains(primary string, specs *SpecSet, observed map[string]bool, matched map[string]string) {
	for _, extraSpec := range specs.ByFamily {
		if extraSpec.Family == primary {
			continue
		}
		recordObservedDomains(extraSpec, observed, matched)
	}
}

func recordObservedDomains(spec *ProtocolYAML, observed map[string]bool, matched map[string]string) {
	for k, v := range spec.Domains {
		if !observed[v] {
			continue
		}
		if _, exists := matched[k]; !exists {
			matched[spec.Family+"."+k] = v
		}
	}
}

func checkRequiredFamilyDomains(family string, matched map[string]string) error {
	required := map[string][]string{
		"cascade_pqs": {
			"ctx_handshake", "h", "k", "confirm", "psk_salt", "cpace", "sym",
			"cpace_ci", "cpace_ad", "h0", "ck0", "id",
			"tr_i2r", "tr_r2i", "hp_i2r", "hp_r2i", "ratchet_0", "psk_next", "psk_id",
			"seg_k", "seg_iv", "seg_nxt",
			"ratchet_h", "ratchet_confirm", "ratchet_c_i2r", "ratchet_c_r2i",
			"ratchet_hp_i2r", "ratchet_hp_r2i", "ratchet_root",
		},
		"sealbox":        {"pkhash", "h0", "ck0", "ck0_psk", "hi", "step", "psk_final", "stream", "keygen"},
		"authbox":        {"authbox_sig", "authbox_ctx"},
		"authbox_stream": {"init", "delegate", "delegate_sig", "chunk_msg", "chunk_sig", "chain"},
		"hpke":           {"version", "suite_std", "suite_private"},
		"xwing":          {"xwing_label"},
		"mlkemecdh":      {"mlkem_ecdh_p256", "mlkem_ecdh_p384"},
		"mldsaed25519":   {"prefix", "mldsa65_ed25519", "skgen"},
		"mldsaed448":     {"prefix", "mldsa87_ed448", "skgen"},
		"aead_commit":    {"aegis256_cmt_ad", "standalone_ctx_xaes", "standalone_ctx_gcmsiv", "ctx_xaes", "ctx_gcmsiv", "ctx_xchacha"},
	}
	for _, k := range required[family] {
		if matched[k] == "" {
			return fmt.Errorf("family %s: domain %q was NOT observed in lifted Go SSA (code/spec drift)", family, k)
		}
	}
	return nil
}

func validateAllSpecDomainsUsed(prog *ir.ProgramIR, specs *SpecSet) error {
	seenVals := make(map[string]bool)
	for _, f := range prog.Families {
		for _, v := range f.Domains {
			seenVals[v] = true
		}
	}
	for _, famName := range slices.Sorted(maps.Keys(specs.ByFamily)) {
		sp := specs.ByFamily[famName]
		for _, k := range slices.Sorted(maps.Keys(sp.Domains)) {
			v := sp.Domains[k]
			if !seenVals[v] {
				return fmt.Errorf("spec %s: domain %s=%q was never observed in lifted Go SSA", sp.File, k, v)
			}
		}
	}
	return nil
}

func indexStringConstFiles(prog *ssa.Program) map[pkgConstKey][]string {
	out := make(map[pkgConstKey][]string)
	for _, pkg := range prog.AllPackages() {
		if pkg == nil || pkg.Pkg == nil || !strings.HasPrefix(pkg.Pkg.Path(), mod+"/") {
			continue
		}
		indexPackageConstFiles(prog, pkg.Pkg.Path(), pkg.Pkg.Scope(), out)
	}
	return out
}

func indexPackageConstFiles(prog *ssa.Program, pkgPath string, scope *types.Scope, out map[pkgConstKey][]string) {
	for _, name := range scope.Names() {
		c, ok := scope.Lookup(name).(*types.Const)
		if !ok || c.Val() == nil || c.Val().Kind() != constant.String {
			continue
		}
		val := constant.StringVal(c.Val())
		if val == "" {
			continue
		}
		if pos := prog.Fset.Position(c.Pos()); pos.Filename != "" {
			key := pkgConstKey{pkg: pkgPath, val: val}
			out[key] = append(out[key], pos.Filename)
		}
	}
}

func relativizeRepoFile(absRoot, f string) (string, bool) {
	if rel, err := filepath.Rel(absRoot, f); err == nil && !strings.HasPrefix(rel, "..") {
		return filepath.ToSlash(rel), true
	}
	if eval, err := filepath.EvalSymlinks(f); err == nil {
		if rel, err := filepath.Rel(absRoot, eval); err == nil && !strings.HasPrefix(rel, "..") {
			return filepath.ToSlash(rel), true
		}
	}
	return "", false
}

func hashSourceFiles(absRoot string, absFiles, moduleFiles map[string]bool) ([]ir.GoFileDigest, error) {
	byRel := make(map[string]string, len(absFiles))
	for f := range absFiles {
		rel, ok := relativizeRepoFile(absRoot, f)
		if !ok {
			if moduleFiles[f] {
				return nil, fmt.Errorf("failed to relativize module source file %s under %s", f, absRoot)
			}
			continue
		}
		raw, err := os.ReadFile(f) //nolint:gosec // repo Go source file from SSA Fset
		if err != nil {
			return nil, fmt.Errorf("read %s: %w", rel, err)
		}
		sum := sha256.Sum256(raw)
		byRel[rel] = hex.EncodeToString(sum[:])
	}
	return digestsFromMap(byRel), nil
}

func digestsFromMap(m map[string]string) []ir.GoFileDigest {
	keys := slices.Sorted(maps.Keys(m))
	out := make([]ir.GoFileDigest, 0, len(keys))
	for _, k := range keys {
		out = append(out, ir.GoFileDigest{Path: k, SHA256: m[k]})
	}
	return out
}
