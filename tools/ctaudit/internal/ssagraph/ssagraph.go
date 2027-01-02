// Package ssagraph provides deterministic Go package loading, single-pass
// VTA call graph construction, and context-sensitive closure resolution across
// internal/secretmem.Do and crypto/subtle.WithDataIndependentTiming.
package ssagraph

import (
	"fmt"
	"go/types"
	"os"
	"strings"

	"golang.org/x/tools/go/callgraph"
	"golang.org/x/tools/go/callgraph/vta"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// ModulePath is the root Go module path for gosuda.org/pqc.
const ModulePath = "gosuda.org/pqc"

// Graph holds a built SSA program, its VTA call graph, and an index of
// non-synthetic functions keyed by CanonicalSSAName.
type Graph struct {
	Label     string
	Program   *ssa.Program
	CallGraph *callgraph.Graph
	ByName    map[string][]*ssa.Function
}

// BuildConfig returns a host-independent packages.Config pinned to the given
// GOOS/GOARCH and build tags with GOWORK=off, CGO_ENABLED=0, GOFIPS140=off,
// and -mod=readonly.
func BuildConfig(goos, goarch string, tags []string) *packages.Config {
	cfg := &packages.Config{
		Env: append(os.Environ(),
			"GOOS="+goos, "GOARCH="+goarch,
			"CGO_ENABLED=0", "GOEXPERIMENT=", "GOFLAGS=", "GOWORK=off",
			"GOTOOLCHAIN=local", "GOFIPS140=off", "GOPACKAGESDRIVER=off", "GOPROXY=off",
			"GOAMD64=v1", "GOARM64=v8.0", "GO386=sse2", "GOPPC64=power8", "GORISCV64=rva20u64",
		),
		BuildFlags: []string{"-mod=readonly"},
	}
	if len(tags) != 0 {
		cfg.BuildFlags = append(cfg.BuildFlags, "-tags="+strings.Join(tags, ","))
	}
	return cfg
}

// LoadPackages loads packages matching patterns and fails closed on any
// transitive package error.
func LoadPackages(cfg *packages.Config, patterns ...string) ([]*packages.Package, error) {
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

// BuildVTA loads patterns from dir in a single pass, constructs the full SSA
// program with instantiated generics, and computes its VTA call graph.
func BuildVTA(label, dir string, cfg *packages.Config, patterns ...string) (*Graph, error) {
	cfg.Dir = dir
	cfg.Mode = packages.LoadAllSyntax
	pkgs, err := LoadPackages(cfg, patterns...)
	if err != nil {
		return nil, fmt.Errorf("load %s: %w", label, err)
	}
	prog, _ := ssautil.AllPackages(pkgs, ssa.InstantiateGenerics)
	prog.Build()
	funcs := ssautil.AllFunctions(prog)
	cg := vta.CallGraph(funcs, nil)
	return IndexVTA(label, prog, funcs, cg), nil
}

// IndexVTA indexes an already-constructed VTA call graph by canonical SSA name.
func IndexVTA(label string, prog *ssa.Program, funcs map[*ssa.Function]bool, cg *callgraph.Graph) *Graph {
	byName := make(map[string][]*ssa.Function, len(funcs))
	for fn := range funcs {
		if fn == nil || fn.Synthetic != "" {
			continue
		}
		if name := CanonicalSSAName(fn); name != "" {
			byName[name] = append(byName[name], fn)
		}
	}
	return &Graph{Label: label, Program: prog, CallGraph: cg, ByName: byName}
}

// Reachable returns the canonical names of all non-synthetic SSA functions
// reachable from anchors under context-sensitive transparent closure wrappers.
func (g *Graph) Reachable(anchors []string) (map[string]bool, error) {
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

func (g *Graph) seedQueue(anchors []string) ([]*ssa.Function, map[*ssa.Function]bool, error) {
	queue := make([]*ssa.Function, 0, len(anchors))
	visited := make(map[*ssa.Function]bool)
	for _, anchor := range anchors {
		fns := g.ByName[anchor]
		if len(fns) == 0 {
			return nil, nil, fmt.Errorf("anchor %s not found in %s SSA program", anchor, g.Label)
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
	if name := CanonicalSSAName(fn); name != "" {
		reached[name] = true
	}
}

func (g *Graph) enqueueCallees(fn *ssa.Function, visited map[*ssa.Function]bool, queue []*ssa.Function) ([]*ssa.Function, error) {
	node := g.CallGraph.Nodes[fn]
	if node == nil {
		return queue, nil
	}
	for _, edge := range node.Out {
		next, err := ResolveCallee(edge)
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

// ResolveCallee preserves context sensitivity across secretmem.Do and
// subtle.WithDataIndependentTiming and fails closed if a reachable call passes
// an indirect non-literal closure argument instead of falling back to global fan-out.
func ResolveCallee(edge *callgraph.Edge) (*ssa.Function, error) {
	if edge.Callee == nil || edge.Callee.Func == nil {
		return nil, nil
	}
	callee := edge.Callee.Func
	if IsTransparentClosureWrapper(callee) {
		target := DirectClosureArg(edge.Site)
		if target == nil {
			return nil, fmt.Errorf("unresolved indirect closure argument to %s from %s",
				CanonicalSSAName(callee), edgeCallerName(edge))
		}
		return target, nil
	}
	return callee, nil
}

func edgeCallerName(edge *callgraph.Edge) string {
	if edge.Caller != nil && edge.Caller.Func != nil {
		if name := CanonicalSSAName(edge.Caller.Func); name != "" {
			return name
		}
	}
	return "<unknown>"
}

// IsTransparentClosureWrapper reports whether fn is a transparent closure wrapper
// whose call sites should be resolved context-sensitively to their closure argument.
func IsTransparentClosureWrapper(fn *ssa.Function) bool {
	name := CanonicalSSAName(fn)
	return name == ModulePath+"/internal/secretmem.Do" || name == "crypto/subtle.WithDataIndependentTiming"
}

// DirectClosureArg extracts the literal closure or function passed to a
// single-argument wrapper call site, or nil when indirect.
func DirectClosureArg(site ssa.CallInstruction) *ssa.Function {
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

// CanonicalSSAName returns the canonical package-qualified Go SSA symbol name
// for fn, or empty string for functions without a package.
func CanonicalSSAName(fn *ssa.Function) string {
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
