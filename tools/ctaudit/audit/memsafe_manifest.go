package audit

import (
	"encoding/json"
	"fmt"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"strings"

	"golang.org/x/tools/go/ssa"
)

type gobraManifest struct {
	SchemaVersion int           `json:"schema_version"`
	Targets       []gobraTarget `json:"targets"`
}

type gobraTarget struct {
	ID          string            `json:"id"`
	Pkg         string            `json:"pkg"`
	Shard       string            `json:"shard"`
	Module      string            `json:"module"`
	Files       []string          `json:"files"`
	Entrypoints []gobraEntrypoint `json:"entrypoints"`
}

type gobraEntrypoint struct {
	Symbol               string         `json:"symbol"`
	SelfValidatesScalars bool           `json:"self_validates_scalars"`
	CallerPreconds       []gobraPrecond `json:"caller_preconds"`
}

type gobraPrecond struct {
	Kind   string  `json:"kind"`
	Param  int     `json:"param"`
	Field  string  `json:"field"`
	Params []int   `json:"params"`
	Other  int     `json:"other"`
	Len    *int64  `json:"len"`
	Value  *int64  `json:"value"`
	N      *int64  `json:"n"`
	Min    *int64  `json:"min"`
	Max    *int64  `json:"max"`
	Values []int64 `json:"values"`
}

func (p gobraPrecond) exactLen() (int64, bool) {
	if p.Len != nil {
		return *p.Len, true
	}
	if p.Value != nil {
		return *p.Value, true
	}
	if p.N != nil {
		return *p.N, true
	}
	return 0, false
}

func (p gobraPrecond) minBound() (int64, bool) {
	if p.Min != nil {
		return *p.Min, true
	}
	return p.exactLen()
}

func (p gobraPrecond) maxBound() (int64, bool) {
	if p.Max != nil {
		return *p.Max, true
	}
	return p.exactLen()
}

type gobraIndex struct {
	files       map[string]bool
	entrypoints map[string]gobraEntrypoint
	shards      map[string]bool
	targetCount int
}

func loadGobraManifest(repoRoot string) (*gobraIndex, error) {
	absRoot, err := filepath.Abs(repoRoot)
	if err != nil {
		return nil, fmt.Errorf("memsafe abs repoRoot: %w", err)
	}
	manifestPath := filepath.Join(absRoot, "verify", "gobra", "manifest.json")
	raw, err := os.ReadFile(manifestPath) //nolint:gosec // repo manifest path under repoRoot
	if err != nil {
		return nil, fmt.Errorf("memsafe read %s: %w", manifestPath, err)
	}
	var m gobraManifest
	if err := json.Unmarshal(raw, &m); err != nil {
		return nil, fmt.Errorf("memsafe parse %s: %w", manifestPath, err)
	}
	if m.SchemaVersion != 1 {
		return nil, fmt.Errorf("memsafe unsupported manifest schema_version %d", m.SchemaVersion)
	}
	return buildGobraIndex(absRoot, &m)
}

func buildGobraIndex(absRoot string, m *gobraManifest) (*gobraIndex, error) {
	idx := &gobraIndex{
		files:       make(map[string]bool),
		entrypoints: make(map[string]gobraEntrypoint),
		shards:      make(map[string]bool),
		targetCount: len(m.Targets),
	}
	for _, tgt := range m.Targets {
		if tgt.Shard != "" {
			idx.shards[tgt.Shard] = true
		}
		for _, rel := range tgt.Files {
			clean := filepath.Clean(filepath.Join(absRoot, filepath.FromSlash(rel)))
			idx.files[clean] = true
		}
		for _, ep := range tgt.Entrypoints {
			if err := validateGobraPreconds(ep); err != nil {
				return nil, err
			}
			idx.entrypoints[ep.Symbol] = ep
		}
	}
	return idx, nil
}

func validateGobraPreconds(ep gobraEntrypoint) error {
	for _, pc := range ep.CallerPreconds {
		switch pc.Kind {
		case "non_nil", "len_eq", "len_ge", "len_le", "len_eq_param", "scalar_range", "scalar_enum":
			if pc.Param < 0 {
				return fmt.Errorf("memsafe manifest %s: negative param index %d", ep.Symbol, pc.Param)
			}
		case "disjoint":
			if len(pc.Params) != 2 || pc.Params[0] < 0 || pc.Params[1] < 0 {
				return fmt.Errorf("memsafe manifest %s: invalid disjoint params %v", ep.Symbol, pc.Params)
			}
		default:
			return fmt.Errorf("memsafe manifest %s: unknown precond kind %q", ep.Symbol, pc.Kind)
		}
	}
	return nil
}

func (g *gobraIndex) isGobraFile(path string) bool {
	if g == nil || path == "" {
		return false
	}
	return g.files[filepath.Clean(path)]
}

func (g *gobraIndex) isGobraFunc(fn *ssa.Function) bool {
	if g == nil || fn == nil || fn.Prog == nil || fn.Prog.Fset == nil {
		return false
	}
	pos := fn.Pos()
	if !pos.IsValid() {
		return false
	}
	fname := fn.Prog.Fset.Position(pos).Filename
	return g.isGobraFile(fname)
}

func (g *gobraIndex) lookupEntrypoint(fn *ssa.Function) (gobraEntrypoint, bool) {
	if g == nil || fn == nil {
		return gobraEntrypoint{}, false
	}
	sym := ssaFuncSymbol(fn)
	ep, ok := g.entrypoints[sym]
	return ep, ok
}

// ssaFuncSymbol formats fn in the canonical manifest.json symbol form:
//
//	pkgPath.FuncName
//	pkgPath.(RecvType).MethodName
//	pkgPath.(*RecvType).MethodName
func ssaFuncSymbol(fn *ssa.Function) string {
	if fn == nil {
		return ""
	}
	if fn.Pkg == nil || fn.Pkg.Pkg == nil {
		return fn.String()
	}
	pkgPath := fn.Pkg.Pkg.Path()
	recv := fn.Signature.Recv()
	if recv == nil {
		return pkgPath + "." + fn.Name()
	}
	recvName := formatRecvTypeName(recv.Type())
	if recvName == "" {
		return fn.String()
	}
	return pkgPath + ".(" + recvName + ")." + fn.Name()
}

func formatRecvTypeName(t types.Type) string {
	prefix := ""
	if ptr, ok := t.(*types.Pointer); ok {
		prefix = "*"
		t = ptr.Elem()
	}
	if named, ok := t.(*types.Named); ok && named.Obj() != nil {
		return prefix + named.Obj().Name()
	}
	return ""
}

func posString(fset *token.FileSet, pos token.Pos, repoRoot string) string {
	if fset == nil || !pos.IsValid() {
		return "<unknown>:0"
	}
	p := fset.Position(pos)
	rel, err := filepath.Rel(repoRoot, p.Filename)
	if err == nil && !strings.HasPrefix(rel, "..") {
		return fmt.Sprintf("%s:%d", filepath.ToSlash(rel), p.Line)
	}
	return fmt.Sprintf("%s:%d", filepath.ToSlash(p.Filename), p.Line)
}
