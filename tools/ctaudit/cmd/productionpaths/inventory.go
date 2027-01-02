package main

import (
	"context"
	"crypto/sha256"
	"fmt"
	"go/build/constraint"
	"go/token"
	"go/types"
	"io"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

type inventoryReport struct {
	Schema  int               `json:"schema"`
	Go      string            `json:"go"`
	Targets []targetInventory `json:"targets"`
}

type targetInventory struct {
	configuration
	Packages []packageInventory `json:"packages"`
	Dispatch []dispatchSite     `json:"dispatch"`
}

type packageInventory struct {
	Path    string         `json:"path"`
	Module  string         `json:"module"`
	Version string         `json:"version,omitempty"`
	Origin  string         `json:"origin"`
	Probes  []string       `json:"probes"`
	Imports []string       `json:"imports"`
	Files   []compiledFile `json:"files"`
}

type compiledFile struct {
	Name   string `json:"name"`
	SHA256 string `json:"sha256"`
	Build  string `json:"build,omitempty"`
}

type dispatchRule struct {
	Name           string   `json:"name"`
	Package        string   `json:"package"`
	Arch           string   `json:"arch,omitempty"`
	Tag            string   `json:"tag,omitempty"`
	GoMinor        string   `json:"go_minor,omitempty"`
	File           string   `json:"file"`
	Function       string   `json:"function"`
	Predicate      string   `json:"predicate"`
	OnTrue         []string `json:"on_true"`
	OnFalse        []string `json:"on_false"`
	Additional     []string `json:"additional,omitempty"`
	MayReturnEarly bool     `json:"may_return_early,omitempty"`
}

type dispatchSite struct {
	Name      string   `json:"name"`
	File      string   `json:"file"`
	Function  string   `json:"function"`
	Predicate string   `json:"predicate"`
	OnTrue    []string `json:"on_true"`
	OnFalse   []string `json:"on_false"`
}

func collectInventory(m *policy, selected, tag string) (*inventoryReport, error) {
	if selected != "" && !slices.Contains(platforms[:], selected) {
		return nil, fmt.Errorf("unapproved inventory platform %s", selected)
	}
	if err := checkInventoryGo(); err != nil {
		return nil, err
	}
	r := &inventoryReport{Schema: schema, Go: runtime.Version()}
	for _, platform := range platforms {
		if selected != "" && platform != selected {
			continue
		}
		c := config(platform, tag)
		if err := verifyWidth(c); err != nil {
			return nil, err
		}
		t, err := inspectTarget(c, m)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", platform, err)
		}
		r.Targets = append(r.Targets, t)
	}
	return r, nil
}

func verifyWidth(c configuration) error {
	size := types.SizesFor("gc", c.GOARCH)
	if size == nil || 8*size.Sizeof(types.Typ[types.Int]) != int64(c.WordBits) {
		return fmt.Errorf("unexpected int width for %s/%s", c.GOOS, c.GOARCH)
	}
	return nil
}

func checkInventoryGo() error {
	version, err := exec.CommandContext(context.Background(), "go", "env", "GOVERSION").Output()
	if err != nil {
		return fmt.Errorf("identify inventory compiler: %w", err)
	}
	if strings.TrimSpace(string(version)) != runtime.Version() {
		return fmt.Errorf("go on PATH must match the productionpaths compiler %s", runtime.Version())
	}
	return nil
}

func buildConfig(c configuration) *packages.Config {
	cfg := &packages.Config{
		Env: append(os.Environ(), "GOOS="+c.GOOS, "GOARCH="+c.GOARCH,
			"CGO_ENABLED=0", "GOEXPERIMENT=", "GOFLAGS=", "GOWORK=off", "GOTOOLCHAIN=local", "GOFIPS140=off",
			"GOPACKAGESDRIVER=off", "GOPROXY=off", "GOAMD64=v1", "GOARM64=v8.0", "GO386=sse2", "GOPPC64=power8", "GORISCV64=rva20u64"),
		BuildFlags: []string{"-mod=readonly"},
	}
	if len(c.Tags) != 0 {
		cfg.BuildFlags = append(cfg.BuildFlags, "-tags="+strings.Join(c.Tags, ","))
	}
	return cfg
}

func inspectTarget(c configuration, m *policy) (targetInventory, error) {
	cfg := buildConfig(c)
	cfg.Mode = packages.NeedName | packages.NeedFiles | packages.NeedCompiledGoFiles | packages.NeedImports | packages.NeedDeps | packages.NeedModule
	result := targetInventory{configuration: c}
	seen := make(map[string]*packageInventory)
	for _, probe := range []string{"boxmatrix", "peermatrix"} {
		cfg.Dir = filepath.Join("scripts", "testdata", probe)
		pkgs, err := loadPackages(cfg, ".")
		if err != nil {
			return targetInventory{}, err
		}
		var visitErr error
		packages.Visit(pkgs, func(p *packages.Package) bool {
			if visitErr != nil {
				return false
			}
			if err := checkInventoryPackage(p.PkgPath, probe, m.Packages); err != nil {
				visitErr = err
				return false
			}
			if prev, ok := seen[p.PkgPath]; ok && prev != nil {
				prev.Probes = append(prev.Probes, probe)
				return true
			}
			var inv packageInventory
			inv, visitErr = inspectPackage(p, m.Modules)
			if visitErr != nil {
				return false
			}
			inv.Probes = []string{probe}
			seen[p.PkgPath] = &inv
			return true
		}, nil)
		if visitErr != nil {
			return targetInventory{}, visitErr
		}
	}
	for _, name := range slices.Sorted(maps.Keys(seen)) {
		result.Packages = append(result.Packages, *seen[name])
	}
	var err error
	result.Dispatch, err = checkDispatch(c, m.Dispatch)
	return result, err
}

func checkInventoryPackage(path, probe string, allowed packagePolicy) error {
	if !strings.HasPrefix(path, module+"/") || path == module+"/scripts/testdata/"+probe {
		return nil
	}
	kind := "box"
	if probe == "peermatrix" {
		kind = "cascade"
	}
	// AuthBox's optional constructor is compiled into the package archive.
	// The native Box executable must still exclude SLH-DSA text.
	if path != module+"/sign/slhdsa" && !allowed.allows(path, kind) {
		return fmt.Errorf("unapproved %s source package %s", kind, path)
	}
	return nil
}

func loadPackages(cfg *packages.Config, patterns ...string) ([]*packages.Package, error) {
	pkgs, err := packages.Load(cfg, patterns...)
	if err != nil {
		return nil, err
	}
	var loadErr error
	packages.Visit(pkgs, func(p *packages.Package) bool {
		if loadErr != nil {
			return false
		}
		if len(p.Errors) != 0 {
			loadErr = fmt.Errorf("load %s: %s", p.PkgPath, p.Errors[0].Msg)
		}
		return loadErr == nil
	}, nil)
	return pkgs, loadErr
}

func inspectPackage(p *packages.Package, approvedModules map[string]string) (packageInventory, error) {
	out := packageInventory{Path: p.PkgPath, Module: "std", Origin: "Standard", Imports: slices.Sorted(maps.Keys(p.Imports)), Files: []compiledFile{}}
	if err := setPackageOrigin(&out, p.Module, approvedModules); err != nil {
		return packageInventory{}, err
	}
	if out.Imports == nil {
		out.Imports = []string{}
	}
	files := slices.Clone(p.CompiledGoFiles)
	for _, name := range p.OtherFiles {
		if filepath.Ext(name) == ".s" {
			files = append(files, name)
		}
	}
	slices.Sort(files)
	for _, name := range files {
		data, err := readInput(name)
		if err != nil {
			return packageInventory{}, err
		}
		build, err := sourceConstraint(string(data))
		if err != nil {
			return packageInventory{}, fmt.Errorf("%s/%s: %w", p.PkgPath, filepath.Base(name), err)
		}
		out.Files = append(out.Files, compiledFile{Name: filepath.Base(name), SHA256: fmt.Sprintf("%x", sha256.Sum256(data)), Build: build})
	}
	return out, nil
}

func setPackageOrigin(out *packageInventory, m *packages.Module, approvedModules map[string]string) error {
	if m == nil {
		return nil
	}
	out.Module, out.Version = m.Path, m.Version
	if m.Path == module {
		out.Origin = "Local"
		return nil
	}
	if m.Replace != nil || m.Version == "" || approvedModules[m.Path] != m.Version {
		return fmt.Errorf("unapproved dependency %s %s", m.Path, m.Version)
	}
	out.Origin = "External"
	return nil
}

func readInput(name string) ([]byte, error) {
	f, err := openInput(name)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	return io.ReadAll(f)
}

func sourceConstraint(source string) (string, error) {
	for line := range strings.SplitSeq(source, "\n") {
		if constraint.IsGoBuild(line) {
			c, err := constraint.Parse(line)
			if err != nil {
				return "", err
			}
			return c.String(), nil
		}
		if strings.HasPrefix(line, "package ") {
			break
		}
	}
	return "", nil
}

func (r dispatchRule) applies(c configuration) bool {
	tag := ""
	if len(c.Tags) != 0 {
		tag = c.Tags[0]
	}
	return (r.Arch == "" || r.Arch == c.GOARCH) && r.Tag == tag && (r.GoMinor == "" || strings.HasPrefix(runtime.Version(), r.GoMinor+"."))
}

func checkDispatch(c configuration, rules []dispatchRule) ([]dispatchSite, error) {
	cfg := buildConfig(c)
	cfg.Mode = packages.LoadSyntax
	byPackage := make(map[string][]dispatchRule)
	for _, rule := range rules {
		if rule.applies(c) {
			byPackage[rule.Package] = append(byPackage[rule.Package], rule)
		}
	}
	if len(byPackage) == 0 {
		return nil, fmt.Errorf("missing dispatch policy for %s/%s", c.GOOS, c.GOARCH)
	}
	pkgs, err := loadPackages(cfg, slices.Sorted(maps.Keys(byPackage))...)
	if err != nil {
		return nil, err
	}
	prog, roots := ssautil.Packages(pkgs, ssa.InstantiateGenerics)
	prog.Build()
	var result []dispatchSite
	for _, pkg := range roots {
		sites, err := packageDispatch(pkg, byPackage[pkg.Pkg.Path()])
		if err != nil {
			return nil, err
		}
		result = append(result, sites...)
	}
	slices.SortFunc(result, func(a, b dispatchSite) int { return strings.Compare(a.Name, b.Name) })
	return result, nil
}

func packageDispatch(pkg *ssa.Package, rules []dispatchRule) ([]dispatchSite, error) {
	result := make([]dispatchSite, 0, len(rules))
	for _, rule := range rules {
		fn := pkg.Func(rule.Function)
		if fn == nil || len(fn.Blocks) == 0 || filepath.Base(pkg.Prog.Fset.Position(fn.Pos()).Filename) != rule.File {
			return nil, fmt.Errorf("missing selected dispatch implementation %s in %s", rule.Name, rule.File)
		}
		site, err := inspectDispatch(rule, fn)
		if err != nil {
			return nil, fmt.Errorf("dispatch %s: %w", rule.Name, err)
		}
		result = append(result, site)
	}
	return result, nil
}

func matchGuard(b *ssa.BasicBlock, predicate string) (bool, bool) {
	if len(b.Instrs) == 0 {
		return false, false
	}
	cond, ok := b.Instrs[len(b.Instrs)-1].(*ssa.If)
	if !ok {
		return false, false
	}
	v := cond.Cond
	not, negated := v.(*ssa.UnOp)
	if negated && not.Op == token.NOT {
		v = not.X
	}
	call, ok := v.(*ssa.Call)
	return ok && calleeName(call.Common()) == predicate, negated
}

func guardedBranches(predicate string, fn *ssa.Function) (*ssa.BasicBlock, *ssa.BasicBlock, error) {
	entry := fn.Blocks[0]
	matches, negated := matchGuard(entry, predicate)
	if !matches {
		for _, b := range fn.Blocks[1:] {
			if later, _ := matchGuard(b, predicate); later {
				return nil, nil, fmt.Errorf("predicate %s does not guard every path from entry", predicate)
			}
		}
		return nil, nil, fmt.Errorf("missing predicate %s", predicate)
	}
	if err := checkGuardCalls(entry, predicate); err != nil {
		return nil, nil, err
	}
	if negated {
		return entry.Succs[1], entry.Succs[0], nil
	}
	return entry.Succs[0], entry.Succs[1], nil
}

func checkGuardCalls(entry *ssa.BasicBlock, predicate string) error {
	for _, instr := range entry.Instrs {
		if c, ok := instr.(ssa.CallInstruction); ok && calleeName(c.Common()) != predicate {
			return fmt.Errorf("unapproved dispatch call %s", calleeName(c.Common()))
		}
	}
	return nil
}

func inspectDispatch(rule dispatchRule, fn *ssa.Function) (dispatchSite, error) {
	yes := fn.Blocks[0]
	var no *ssa.BasicBlock
	if rule.Predicate != "always" {
		var err error
		yes, no, err = guardedBranches(rule.Predicate, fn)
		if err != nil {
			return dispatchSite{}, err
		}
	}
	trueCalls, falseCalls := branchCalls(yes), branchCalls(no)
	if err := checkBranches(rule, trueCalls, falseCalls); err != nil {
		return dispatchSite{}, err
	}
	if !rule.MayReturnEarly {
		if err := requireBranchCalls(yes, rule.OnTrue); err != nil {
			return dispatchSite{}, err
		}
		if err := requireBranchCalls(no, rule.OnFalse); err != nil {
			return dispatchSite{}, err
		}
	}
	return dispatchSite{
		Name: rule.Name, File: rule.Package + "/" + rule.File, Function: fn.String(), Predicate: rule.Predicate,
		OnTrue: sortedCalls(trueCalls), OnFalse: sortedCalls(falseCalls),
	}, nil
}

// Check all terminating SSA paths, not just whether the backend is reachable.
func requireBranchCalls(start *ssa.BasicBlock, required []string) error {
	for _, name := range required {
		if canExitWithoutCall(start, name, make(map[*ssa.BasicBlock]bool)) {
			return fmt.Errorf("dispatch can return without calling %s", name)
		}
	}
	return nil
}

func canExitWithoutCall(b *ssa.BasicBlock, name string, visited map[*ssa.BasicBlock]bool) bool {
	if b == nil || visited[b] {
		return false
	}
	visited[b] = true
	for _, instr := range b.Instrs {
		if call, ok := instr.(ssa.CallInstruction); ok && calleeName(call.Common()) == name {
			return false
		}
	}
	if len(b.Succs) == 0 {
		return true
	}
	for _, next := range b.Succs {
		if canExitWithoutCall(next, name, visited) {
			return true
		}
	}
	return false
}

func sortedCalls(calls map[string]bool) []string {
	if len(calls) == 0 {
		return []string{}
	}
	return slices.Sorted(maps.Keys(calls))
}

func branchCalls(start *ssa.BasicBlock) map[string]bool {
	calls := make(map[string]bool)
	visited := make(map[*ssa.BasicBlock]bool)
	var visit func(*ssa.BasicBlock)
	visit = func(b *ssa.BasicBlock) {
		if b == nil || visited[b] {
			return
		}
		visited[b] = true
		for _, instr := range b.Instrs {
			if call, ok := instr.(ssa.CallInstruction); ok {
				calls[calleeName(call.Common())] = true
			}
		}
		for _, next := range b.Succs {
			visit(next)
		}
	}
	visit(start)
	return calls
}

func calleeName(c *ssa.CallCommon) string {
	if fn := c.StaticCallee(); fn != nil {
		return fn.String()
	}
	if b, ok := c.Value.(*ssa.Builtin); ok {
		return "builtin." + b.Name()
	}
	return "unknown"
}

func checkBranches(r dispatchRule, a, b map[string]bool) error {
	for _, branch := range []struct {
		name     string
		observed map[string]bool
		want     []string
	}{{"true", a, r.OnTrue}, {"false", b, r.OnFalse}} {
		for _, name := range branch.want {
			if !branch.observed[name] {
				return fmt.Errorf("missing %s call %s", branch.name, name)
			}
		}
		for name := range branch.observed {
			if name == "unknown" || (!slices.Contains(branch.want, name) && !slices.Contains(r.Additional, name)) {
				return fmt.Errorf("unapproved %s call %s", branch.name, name)
			}
		}
	}
	return nil
}
