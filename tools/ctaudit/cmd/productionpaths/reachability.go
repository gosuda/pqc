package main

import (
	"errors"
	"fmt"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"

	"golang.org/x/tools/go/callgraph"
	"golang.org/x/tools/go/callgraph/vta"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

const refinementPrefix = "Spec.Refinement."

type reachabilityReport struct {
	Schema     int                 `json:"schema"`
	Go         string              `json:"go"`
	Operations []operationReachRow `json:"operations"`
	Components []componentReachRow `json:"components"`
}

type operationReachRow struct {
	Family          string   `json:"family"`
	Group           string   `json:"group"`
	Operation       string   `json:"operation"`
	TheoremsChecked int      `json:"theorems_checked"`
	ReachedCore     []string `json:"reached_core"`
}

type componentReachRow struct {
	Component       string   `json:"component"`
	Binary          string   `json:"binary"`
	TheoremsChecked int      `json:"theorems_checked"`
	ReachedCore     []string `json:"reached_core"`
}

type callOracle interface {
	reachable(anchors []string) (map[string]bool, error)
}

type probeGraph struct {
	probe  string
	cg     *callgraph.Graph
	byName map[string][]*ssa.Function
}

func (g *probeGraph) reachable(anchors []string) (map[string]bool, error) {
	queue, visited, err := g.seedQueue(anchors)
	if err != nil {
		return nil, err
	}
	reached := make(map[string]bool)
	for len(queue) > 0 {
		fn := queue[0]
		queue = queue[1:]
		recordCanonicalName(fn, reached)
		queue, err = g.enqueueCallees(fn, visited, queue)
		if err != nil {
			return nil, err
		}
	}
	return reached, nil
}

func (g *probeGraph) seedQueue(anchors []string) ([]*ssa.Function, map[*ssa.Function]bool, error) {
	queue := make([]*ssa.Function, 0, len(anchors))
	visited := make(map[*ssa.Function]bool)
	for _, anchor := range anchors {
		fns := g.byName[anchor]
		if len(fns) == 0 {
			return nil, nil, fmt.Errorf("anchor %s not found in %s SSA program", anchor, g.probe)
		}
		queue = enqueueUnique(fns, visited, queue)
	}
	return queue, visited, nil
}

func enqueueUnique(fns []*ssa.Function, visited map[*ssa.Function]bool, queue []*ssa.Function) []*ssa.Function {
	for _, fn := range fns {
		if !visited[fn] {
			visited[fn] = true
			queue = append(queue, fn)
		}
	}
	return queue
}

func recordCanonicalName(fn *ssa.Function, reached map[string]bool) {
	if fn.Synthetic != "" {
		return
	}
	if name := canonicalSSAName(fn); name != "" {
		reached[name] = true
	}
}

func (g *probeGraph) enqueueCallees(fn *ssa.Function, visited map[*ssa.Function]bool, queue []*ssa.Function) ([]*ssa.Function, error) {
	node := g.cg.Nodes[fn]
	if node == nil {
		return queue, nil
	}
	for _, edge := range node.Out {
		next, err := resolveCallee(edge)
		if err != nil {
			return nil, err
		}
		if next != nil && !visited[next] {
			visited[next] = true
			queue = append(queue, next)
		}
	}
	return queue, nil
}

// resolveCallee preserves context sensitivity across secretmem.Do and
// subtle.WithDataIndependentTiming and fails closed if a reachable call passes
// an indirect non-literal closure argument instead of falling back to global fan-out.
func resolveCallee(edge *callgraph.Edge) (*ssa.Function, error) {
	if edge.Callee == nil || edge.Callee.Func == nil {
		return nil, nil
	}
	callee := edge.Callee.Func
	if isTransparentClosureWrapper(callee) {
		target := directClosureArg(edge.Site)
		if target == nil {
			return nil, fmt.Errorf("unresolved indirect closure argument to %s from %s",
				canonicalSSAName(callee), edgeCallerName(edge))
		}
		return target, nil
	}
	return callee, nil
}

func edgeCallerName(edge *callgraph.Edge) string {
	if edge.Caller != nil && edge.Caller.Func != nil {
		if name := canonicalSSAName(edge.Caller.Func); name != "" {
			return name
		}
	}
	return "<unknown>"
}

func isTransparentClosureWrapper(fn *ssa.Function) bool {
	name := canonicalSSAName(fn)
	return name == module+"/internal/secretmem.Do" || name == "crypto/subtle.WithDataIndependentTiming"
}

func directClosureArg(site ssa.CallInstruction) *ssa.Function {
	if site == nil || len(site.Common().Args) != 1 {
		return nil
	}
	switch v := site.Common().Args[0].(type) {
	case *ssa.MakeClosure:
		fn, _ := v.Fn.(*ssa.Function)
		return fn
	case *ssa.Function:
		return v
	default:
		return nil
	}
}

func canonicalSSAName(fn *ssa.Function) string {
	if fn == nil || fn.Pkg == nil || fn.Pkg.Pkg == nil {
		return ""
	}
	pkgPath := fn.Pkg.Pkg.Path()
	recv := fn.Signature.Recv()
	if recv == nil {
		return pkgPath + "." + fn.Name()
	}
	return formatMethodName(pkgPath, recv.Type(), fn.Name())
}

func formatMethodName(pkgPath string, t types.Type, name string) string {
	ptr := false
	if p, ok := t.(*types.Pointer); ok {
		ptr = true
		t = p.Elem()
	}
	named, ok := t.(*types.Named)
	if !ok {
		return pkgPath + "." + name
	}
	if ptr {
		return fmt.Sprintf("%s.(*%s).%s", pkgPath, named.Obj().Name(), name)
	}
	return fmt.Sprintf("%s.%s.%s", pkgPath, named.Obj().Name(), name)
}

func buildVTACallGraph(repoRoot, probe string) (*probeGraph, error) {
	cfg := buildConfig(config("linux/amd64", ""))
	cfg.Dir = filepath.Join(repoRoot, "scripts", "testdata", probe)
	cfg.Mode = packages.LoadAllSyntax
	pkgs, err := loadPackages(cfg, ".")
	if err != nil {
		return nil, fmt.Errorf("load %s: %w", probe, err)
	}
	prog, _ := ssautil.AllPackages(pkgs, ssa.InstantiateGenerics)
	prog.Build()
	funcs := ssautil.AllFunctions(prog)
	cg := vta.CallGraph(funcs, nil)
	return indexVTACallGraph(probe, funcs, cg), nil
}

func indexVTACallGraph(probe string, funcs map[*ssa.Function]bool, cg *callgraph.Graph) *probeGraph {
	byName := make(map[string][]*ssa.Function, len(funcs))
	for fn := range funcs {
		if fn == nil || fn.Synthetic != "" {
			continue
		}
		if name := canonicalSSAName(fn); name != "" {
			byName[name] = append(byName[name], fn)
		}
	}
	return &probeGraph{probe: probe, cg: cg, byName: byName}
}

func checkReachability(m *policy, manifestPath string) (*reachabilityReport, error) {
	repoRoot, err := resolveRepoRoot(manifestPath)
	if err != nil {
		return nil, err
	}
	return checkReachabilityAt(m, repoRoot)
}

func checkReachabilityAt(m *policy, repoRoot string) (*reachabilityReport, error) {
	extracted, err := extractPolicyTheorems(m, repoRoot)
	if err != nil {
		return nil, err
	}
	boxGraph, err := buildVTACallGraph(repoRoot, "boxmatrix")
	if err != nil {
		return nil, err
	}
	peerGraph, err := buildVTACallGraph(repoRoot, "peermatrix")
	if err != nil {
		return nil, err
	}
	graphs := map[string]callOracle{"boxmatrix": boxGraph, "peermatrix": peerGraph}
	return evaluateReachability(m, graphs, extracted)
}

func resolveRepoRoot(manifestPath string) (string, error) {
	candidates := make([]string, 0, 2)
	if abs, err := filepath.Abs(manifestPath); err == nil {
		candidates = append(candidates, filepath.Dir(abs))
	}
	if wd, err := os.Getwd(); err == nil {
		candidates = append(candidates, wd)
	}
	for _, start := range candidates {
		if root, ok := findRepoRootUpward(start); ok {
			return root, nil
		}
	}
	return "", errors.New("could not locate repository root containing verify/go2lean.yml and spec/lean4/Spec/Refinement")
}

func findRepoRootUpward(dir string) (string, bool) {
	for {
		if hasRepoLayout(dir) {
			return dir, true
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return "", false
		}
		dir = parent
	}
}

func hasRepoLayout(dir string) bool {
	r, err := os.OpenRoot(dir)
	if err != nil {
		return false
	}
	defer r.Close()
	if _, err := r.Stat(filepath.Join("verify", "go2lean.yml")); err != nil {
		return false
	}
	info, err := r.Stat(filepath.Join("spec", "lean4", "Spec", "Refinement"))
	return err == nil && info.IsDir()
}

type reachabilityChecker struct {
	policy      *policy
	graphs      map[string]callOracle
	extracted   map[string]extractedTheorem
	compReached map[string]map[string]bool
	report      *reachabilityReport
}

func evaluateReachability(m *policy, graphs map[string]callOracle, extracted map[string]extractedTheorem) (*reachabilityReport, error) {
	c := &reachabilityChecker{
		policy:      m,
		graphs:      graphs,
		extracted:   extracted,
		compReached: make(map[string]map[string]bool),
		report:      &reachabilityReport{Schema: schema, Go: runtime.Version()},
	}
	if err := c.checkOperations(); err != nil {
		return nil, err
	}
	if err := c.checkComponents(); err != nil {
		return nil, err
	}
	if err := c.checkFamilyBundles(); err != nil {
		return nil, err
	}
	return c.report, nil
}

func familyBinary(family string) string {
	if family == "cascade" {
		return "peermatrix"
	}
	return "boxmatrix"
}

func (c *reachabilityChecker) checkOperations() error {
	for _, family := range slices.Sorted(maps.Keys(c.policy.Families)) {
		graph := c.graphs[familyBinary(family)]
		for _, op := range c.policy.Families[family] {
			row, err := c.checkOneOperation(family, op, graph)
			if err != nil {
				return err
			}
			c.report.Operations = append(c.report.Operations, row)
		}
	}
	return nil
}

func (c *reachabilityChecker) checkOneOperation(family string, op operationDef, graph callOracle) (operationReachRow, error) {
	reached, err := graph.reachable(op.Anchors)
	if err != nil {
		return operationReachRow{}, fmt.Errorf("%s.%s: %w", family, op.Group, err)
	}
	row := operationReachRow{Family: family, Group: op.Group, Operation: op.Name}
	reachedCore := make(map[string]bool)
	opLabel := family + "." + op.Group
	for _, thmName := range refinementClaims(op.Theorems) {
		ex, ok := c.extracted[thmName]
		if !ok {
			return operationReachRow{}, fmt.Errorf("%s: missing extracted metadata for %s", opLabel, thmName)
		}
		row.TheoremsChecked++
		if err := checkSingleOperationTheorem(opLabel, ex, reached); err != nil {
			return operationReachRow{}, err
		}
		recordReachedSubset(reachedCore, reached, ex.FCore)
		recordReachedSubset(reachedCore, reached, ex.CascadeTargets)
	}
	row.ReachedCore = slices.Sorted(maps.Keys(reachedCore))
	return row, nil
}

func checkSingleOperationTheorem(opLabel string, ex extractedTheorem, reached map[string]bool) error {
	if ex.IsCascadeTrace {
		return checkCascadeTraceOperation(opLabel, ex, reached)
	}
	if len(ex.FAll) == 0 {
		return fmt.Errorf("%s theorem %s: empty extracted function set", opLabel, ex.FullName)
	}
	if err := checkSingletonRequirement(opLabel, ex.FullName, ex.FAll, reached); err != nil {
		return err
	}
	if err := checkSingletonRequirement(opLabel, ex.FullName, ex.FCore, reached); err != nil {
		return err
	}
	if !intersects(reached, ex.FAll) {
		return fmt.Errorf("%s theorem %s: operation anchors reach none of %v",
			opLabel, ex.FullName, slices.Sorted(maps.Keys(ex.FAll)))
	}
	return nil
}

func checkCascadeTraceOperation(opLabel string, ex extractedTheorem, reached map[string]bool) error {
	if len(ex.CascadeTargets) == 0 {
		return fmt.Errorf("%s theorem %s: empty CascadeHistory target set", opLabel, ex.FullName)
	}
	if !intersects(reached, ex.CascadeTargets) {
		return fmt.Errorf("%s theorem %s: operation anchors reach none of CascadeHistory targets %v",
			opLabel, ex.FullName, slices.Sorted(maps.Keys(ex.CascadeTargets)))
	}
	return nil
}

func checkSingletonRequirement(opLabel, thmName string, set, reached map[string]bool) error {
	if len(set) != 1 {
		return nil
	}
	for fn := range set {
		if !reached[fn] {
			return fmt.Errorf("%s theorem %s: operation anchors do not reach %s", opLabel, thmName, fn)
		}
	}
	return nil
}

func (c *reachabilityChecker) checkComponents() error {
	compBinaries := componentBinaryUsage(c.policy)
	for _, compName := range slices.Sorted(maps.Keys(c.policy.Components)) {
		refTheorems := refinementClaims(c.policy.Components[compName].Functional)
		if len(refTheorems) == 0 {
			continue
		}
		if err := c.checkOneComponent(compName, refTheorems, compBinaries[compName]); err != nil {
			return err
		}
	}
	return nil
}

func (c *reachabilityChecker) checkOneComponent(compName string, refTheorems []string, usedBins map[string]bool) error {
	binaries := slices.Sorted(maps.Keys(usedBins))
	if len(binaries) == 0 {
		return fmt.Errorf("component %s cites refinement theorems but is not routed by any suite", compName)
	}
	for _, binName := range binaries {
		row, err := c.checkComponentInBinary(compName, binName, refTheorems)
		if err != nil {
			return err
		}
		c.report.Components = append(c.report.Components, row)
	}
	return nil
}

func (c *reachabilityChecker) componentReached(compName, binName string) (map[string]bool, error) {
	key := binName + "\x00" + compName
	if cached, ok := c.compReached[key]; ok {
		return cached, nil
	}
	reached, err := c.graphs[binName].reachable(c.policy.Components[compName].Anchors)
	if err != nil {
		return nil, err
	}
	c.compReached[key] = reached
	return reached, nil
}

func (c *reachabilityChecker) checkComponentInBinary(compName, binName string, refTheorems []string) (componentReachRow, error) {
	reached, err := c.componentReached(compName, binName)
	if err != nil {
		return componentReachRow{}, fmt.Errorf("component %s (%s): %w", compName, binName, err)
	}
	reachedCore := make(map[string]bool)
	label := fmt.Sprintf("component %s (%s)", compName, binName)
	for _, thmName := range refTheorems {
		ex, ok := c.extracted[thmName]
		if !ok {
			return componentReachRow{}, fmt.Errorf("component %s: missing extracted metadata for %s", compName, thmName)
		}
		if err := validateComponentTheorem(compName, label, ex, reached); err != nil {
			return componentReachRow{}, err
		}
		recordReachedSubset(reachedCore, reached, ex.FCore)
	}
	return componentReachRow{
		Component:       compName,
		Binary:          binName,
		TheoremsChecked: len(refTheorems),
		ReachedCore:     slices.Sorted(maps.Keys(reachedCore)),
	}, nil
}

func validateComponentTheorem(compName, label string, ex extractedTheorem, reached map[string]bool) error {
	if !intersects(reached, ex.FAll) {
		return fmt.Errorf("%s theorem %s: component anchors reach none of %v",
			label, ex.FullName, slices.Sorted(maps.Keys(ex.FAll)))
	}
	// The wire component anchors decoding without forcing //go:noinline on hot
	// encode wrappers; encode core completeness is enforced by checkFamilyBundles.
	if compName != "wire" {
		if missing := missingFunctions(reached, ex.FCore); len(missing) > 0 {
			return fmt.Errorf("%s theorem %s: component anchors missing core functions %v",
				label, ex.FullName, missing)
		}
	}
	return nil
}

func (c *reachabilityChecker) checkFamilyBundles() error {
	familyComps := familyRoutedComponents(c.policy)
	for _, family := range slices.Sorted(maps.Keys(c.policy.Families)) {
		if err := c.checkOneFamilyBundle(family, familyComps[family]); err != nil {
			return err
		}
	}
	return nil
}

func (c *reachabilityChecker) checkOneFamilyBundle(family string, routedComps map[string]bool) error {
	graph := c.graphs[familyBinary(family)]
	familyAnchors, cited := collectFamilyAnchorsAndTheorems(c.policy, family, routedComps)
	familyReached, err := graph.reachable(familyAnchors)
	if err != nil {
		return fmt.Errorf("family %s: %w", family, err)
	}
	for _, thmName := range cited {
		ex, ok := c.extracted[thmName]
		if !ok {
			return fmt.Errorf("family %s: missing extracted metadata for %s", family, thmName)
		}
		bundleReached, err := c.mergeBundleReached(family, thmName, routedComps, familyReached)
		if err != nil {
			return err
		}
		if missing := missingFunctions(bundleReached, ex.FCore); len(missing) > 0 {
			return fmt.Errorf("family %s theorem %s: bundle anchors missing core functions %v",
				family, thmName, missing)
		}
	}
	return nil
}

func (c *reachabilityChecker) mergeBundleReached(family, thmName string, routedComps map[string]bool, base map[string]bool) (map[string]bool, error) {
	binName := familyBinary(family)
	var bundle map[string]bool
	for _, compName := range slices.Sorted(maps.Keys(routedComps)) {
		comp := c.policy.Components[compName]
		if !slices.Contains(comp.Functional, thmName) {
			continue
		}
		compReached, err := c.componentReached(compName, binName)
		if err != nil {
			return nil, fmt.Errorf("family %s component %s: %w", family, compName, err)
		}
		if bundle == nil {
			bundle = maps.Clone(base)
		}
		maps.Copy(bundle, compReached)
	}
	if bundle == nil {
		return base, nil
	}
	return bundle, nil
}

func collectFamilyAnchorsAndTheorems(m *policy, family string, routedComps map[string]bool) ([]string, []string) {
	var anchors []string
	cited := make(map[string]bool)
	for _, op := range m.Families[family] {
		anchors = append(anchors, op.Anchors...)
		addRefinementClaims(cited, op.Theorems)
	}
	for compName := range routedComps {
		addRefinementClaims(cited, m.Components[compName].Functional)
	}
	return anchors, slices.Sorted(maps.Keys(cited))
}

func componentBinaryUsage(m *policy) map[string]map[string]bool {
	usage := make(map[string]map[string]bool)
	for _, s := range m.Suites {
		recordSuiteComponentUsage(usage, s, familyBinary(s.Family))
	}
	return usage
}

func recordSuiteComponentUsage(usage map[string]map[string]bool, s suitePolicy, bin string) {
	for _, routes := range s.Routes {
		for _, comp := range routes {
			if usage[comp] == nil {
				usage[comp] = make(map[string]bool)
			}
			usage[comp][bin] = true
		}
	}
}

func familyRoutedComponents(m *policy) map[string]map[string]bool {
	comps := make(map[string]map[string]bool)
	for _, s := range m.Suites {
		if comps[s.Family] == nil {
			comps[s.Family] = make(map[string]bool)
		}
		addSuiteRoutes(comps[s.Family], s.Routes)
	}
	return comps
}

func addSuiteRoutes(dst map[string]bool, routes map[string][]string) {
	for _, names := range routes {
		for _, name := range names {
			dst[name] = true
		}
	}
}

func refinementClaims(claims []string) []string {
	var out []string
	for _, c := range claims {
		if strings.HasPrefix(c, refinementPrefix) {
			out = append(out, c)
		}
	}
	return out
}

func addRefinementClaims(dst map[string]bool, claims []string) {
	for _, c := range claims {
		if strings.HasPrefix(c, refinementPrefix) {
			dst[c] = true
		}
	}
}

func recordReachedSubset(dst, reached, subset map[string]bool) {
	for fn := range subset {
		if reached[fn] {
			dst[fn] = true
		}
	}
}

func intersects(reached, target map[string]bool) bool {
	for fn := range target {
		if reached[fn] {
			return true
		}
	}
	return false
}

func missingFunctions(reached, required map[string]bool) []string {
	var missing []string
	for fn := range required {
		if !reached[fn] {
			missing = append(missing, fn)
		}
	}
	slices.Sort(missing)
	return missing
}
