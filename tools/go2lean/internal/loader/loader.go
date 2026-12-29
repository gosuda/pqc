// Package loader loads Go packages via golang.org/x/tools/go/packages with
// -tags=purego and records SHA-256 provenance for all input Go source files.
package loader

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"go/ast"
	"go/token"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"golang.org/x/tools/go/packages"

	"gosuda.org/pqc/tools/go2lean/internal/manifest"
)

// FileProvenance links a parsed Go AST file with its repo-relative path and SHA-256 digest.
type FileProvenance struct {
	RelPath string
	SHA256  string
	File    *ast.File
}

// LoadedUnit holds the loaded Go package and selected input files for one manifest unit.
type LoadedUnit struct {
	Spec          manifest.UnitSpec
	Pkg           *packages.Package
	Files         []FileProvenance
	AllFilesByRel map[string]FileProvenance
}

// Workspace holds all loaded Go packages and unit lookup tables for a manifest.
type Workspace struct {
	RepoRoot    string
	Manifest    manifest.Manifest
	Units       map[string]*LoadedUnit
	PkgToUnit   map[string]string
	UnitOrder   []string
	ExcludedSet map[string]bool
}

// Load parses and type-checks all Go packages referenced by the manifest using
// GOWORK=off and -tags=purego, and validates excluded_files existence.
func Load(repoRoot string, m manifest.Manifest) (*Workspace, error) {
	absRoot, err := filepath.Abs(repoRoot)
	if err != nil {
		return nil, fmt.Errorf("go2lean: resolve repo root: %w", err)
	}
	if err := verifyExcludedFiles(absRoot, m); err != nil {
		return nil, err
	}
	pkgs, err := loadPackages(absRoot, m.Units)
	if err != nil {
		return nil, err
	}
	return buildWorkspace(absRoot, m, pkgs)
}

func verifyExcludedFiles(absRoot string, m manifest.Manifest) error {
	for _, ex := range m.ExcludedFiles {
		full := filepath.Join(absRoot, filepath.FromSlash(ex.Path))
		info, err := os.Stat(full)
		if err != nil || info.IsDir() {
			return fmt.Errorf("go2lean: excluded file %q does not exist under repo root", ex.Path)
		}
	}
	return nil
}

func loadPackages(absRoot string, units []manifest.UnitSpec) (map[string]*packages.Package, error) {
	patterns := make([]string, 0, len(units))
	for _, u := range units {
		patterns = append(patterns, u.GoPkg)
	}
	cfg := &packages.Config{
		Mode: packages.NeedName |
			packages.NeedFiles |
			packages.NeedCompiledGoFiles |
			packages.NeedSyntax |
			packages.NeedTypes |
			packages.NeedTypesInfo |
			packages.NeedImports |
			packages.NeedDeps,
		Dir:        absRoot,
		Env:        append(os.Environ(), "GOWORK=off"),
		BuildFlags: []string{"-tags=purego"},
	}
	loaded, err := packages.Load(cfg, patterns...)
	if err != nil {
		return nil, fmt.Errorf("go2lean: packages.Load failed: %w", err)
	}
	byPath := make(map[string]*packages.Package, len(loaded))
	for _, p := range loaded {
		if len(p.Errors) > 0 {
			return nil, fmt.Errorf("go2lean: package %s load error: %w", p.PkgPath, p.Errors[0])
		}
		byPath[p.PkgPath] = p
	}
	return byPath, nil
}

func buildWorkspace(absRoot string, m manifest.Manifest, pkgs map[string]*packages.Package) (*Workspace, error) {
	ws := &Workspace{
		RepoRoot:    absRoot,
		Manifest:    m,
		Units:       make(map[string]*LoadedUnit, len(m.Units)),
		PkgToUnit:   make(map[string]string, len(m.Units)),
		ExcludedSet: make(map[string]bool, len(m.ExcludedFiles)),
	}
	for _, ex := range m.ExcludedFiles {
		ws.ExcludedSet[filepath.ToSlash(filepath.Clean(ex.Path))] = true
	}
	for _, u := range m.Units {
		ws.PkgToUnit[u.GoPkg] = u.Name
	}
	for _, u := range m.Units {
		pkg, ok := pkgs[u.GoPkg]
		if !ok {
			return nil, fmt.Errorf("go2lean: unit %s package %s not loaded", u.Name, u.GoPkg)
		}
		files, allByRel, err := selectUnitFiles(absRoot, pkg, u)
		if err != nil {
			return nil, err
		}
		ws.Units[u.Name] = &LoadedUnit{
			Spec:          u,
			Pkg:           pkg,
			Files:         files,
			AllFilesByRel: allByRel,
		}
	}
	order, err := topoSortUnits(ws)
	if err != nil {
		return nil, err
	}
	ws.UnitOrder = order
	return ws, nil
}

func selectUnitFiles(absRoot string, pkg *packages.Package, u manifest.UnitSpec) ([]FileProvenance, map[string]FileProvenance, error) {
	byBase := make(map[string]FileProvenance, len(pkg.Syntax))
	byRel := make(map[string]FileProvenance, len(pkg.Syntax))
	for i, f := range pkg.Syntax {
		if i >= len(pkg.CompiledGoFiles) {
			break
		}
		absPath := pkg.CompiledGoFiles[i]
		rel, err := filepath.Rel(absRoot, absPath)
		if err != nil {
			return nil, nil, fmt.Errorf("go2lean: rel path for %s: %w", filepath.Base(absPath), err)
		}
		digest, err := hashFile(absPath)
		if err != nil {
			return nil, nil, err
		}
		fp := FileProvenance{
			RelPath: filepath.ToSlash(rel),
			SHA256:  digest,
			File:    f,
		}
		byBase[filepath.Base(absPath)] = fp
		byRel[fp.RelPath] = fp
	}
	out := make([]FileProvenance, 0, len(u.Files))
	for _, name := range u.Files {
		fp, ok := byBase[name]
		if !ok {
			return nil, nil, fmt.Errorf("go2lean: unit %s file %q not compiled in %s (-tags=purego)", u.Name, name, u.GoPkg)
		}
		out = append(out, fp)
	}
	return out, byRel, nil
}

func hashFile(path string) (string, error) {
	data, err := os.ReadFile(path) //nolint:gosec // compiled Go file path from packages.Load
	if err != nil {
		return "", fmt.Errorf("go2lean: hash file: %w", err)
	}
	sum := sha256.Sum256(data)
	return hex.EncodeToString(sum[:]), nil
}

func topoSortUnits(ws *Workspace) ([]string, error) {
	deps := collectUnitDeps(ws)
	state := make(map[string]int, len(ws.Manifest.Units))
	order := make([]string, 0, len(ws.Manifest.Units))
	names := make([]string, 0, len(ws.Manifest.Units))
	for _, u := range ws.Manifest.Units {
		names = append(names, u.Name)
	}
	var visit func(name string) error
	visit = func(name string) error {
		if state[name] == 2 {
			return nil
		}
		if state[name] == 1 {
			return fmt.Errorf("go2lean: cyclic unit dependency involving %s", name)
		}
		state[name] = 1
		for _, dep := range deps[name] {
			if err := visit(dep); err != nil {
				return err
			}
		}
		state[name] = 2
		order = append(order, name)
		return nil
	}
	for _, name := range names {
		if err := visit(name); err != nil {
			return nil, err
		}
	}
	return order, nil
}

func collectUnitDeps(ws *Workspace) map[string][]string {
	out := make(map[string][]string, len(ws.Manifest.Units))
	for _, u := range ws.Manifest.Units {
		depSet := make(map[string]bool)
		for _, d := range u.Deps {
			depSet[d] = true
		}
		lu := ws.Units[u.Name]
		for impPath := range lu.Pkg.Imports {
			if depUnit, ok := ws.PkgToUnit[impPath]; ok && depUnit != u.Name {
				depSet[depUnit] = true
			}
		}
		list := make([]string, 0, len(depSet))
		for d := range depSet {
			list = append(list, d)
		}
		sort.Strings(list)
		out[u.Name] = list
	}
	return out
}

// RelPathForPos returns the repo-relative slash path for a token.Pos, if valid and inside repoRoot.
func RelPathForPos(pkg *packages.Package, repoRoot string, p token.Pos) (string, bool) {
	if pkg == nil || pkg.Fset == nil || !p.IsValid() {
		return "", false
	}
	pos := pkg.Fset.Position(p)
	if pos.Filename == "" {
		return "", false
	}
	rel, err := filepath.Rel(repoRoot, pos.Filename)
	if err != nil {
		return "", false
	}
	clean := filepath.ToSlash(filepath.Clean(rel))
	if strings.HasPrefix(clean, "..") {
		return "", false
	}
	return clean, true
}

// FileForPos returns the repo-relative path and line number for an AST node position
// without leaking local filesystem prefixes.
func FileForPos(pkg *packages.Package, repoRoot string, node ast.Node) string {
	if pkg == nil || pkg.Fset == nil || node == nil {
		return "<unknown>"
	}
	pos := pkg.Fset.Position(node.Pos())
	rel, err := filepath.Rel(repoRoot, pos.Filename)
	if err != nil {
		return fmt.Sprintf("%s:%d", filepath.Base(pos.Filename), pos.Line)
	}
	clean := filepath.ToSlash(rel)
	if strings.HasPrefix(clean, "..") {
		return fmt.Sprintf("%s:%d", filepath.Base(pos.Filename), pos.Line)
	}
	return fmt.Sprintf("%s:%d", clean, pos.Line)
}
