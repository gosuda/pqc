package main

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"golang.org/x/tools/go/packages"
)

// Synthetic package: the guard calls a typed helper, whose result depends on
// a package constant and a named local. Its entry names select the same root
// traversal as the real package, without a second copy of the Wire cores.
const fixture = `package wire
const bound = 16
func accept(x int) bool {
	offset := x + 2
	return offset <= bound
}
func decodeU16BE(x int) (uint16, bool) {
	if accept(x) { return 0, false }
	return 1, true
}
func decodeU32BE(b []byte, i int) uint32 { return uint32(b[i+1]) }
type streamHeaderParams struct {
	family, hdrMode uint8
	modeSupported, isAuthStream bool
	encOrSaltSize int
}
func validateStreamHeaderBounds(p streamHeaderParams) uint8 {
	if p.modeSupported || p.isAuthStream { return p.family }
	return p.hdrMode
}
`

func lowerFixture(src string) (string, error) {
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "wire.go", src, 0)
	if err != nil {
		return "", err
	}
	info := &types.Info{
		Types: make(map[ast.Expr]types.TypeAndValue), Defs: make(map[*ast.Ident]types.Object),
		Uses: make(map[*ast.Ident]types.Object), Selections: make(map[*ast.SelectorExpr]*types.Selection),
	}
	files := []*ast.File{file}
	cfg := types.Config{Sizes: types.SizesFor("gc", "386")}
	typed, err := cfg.Check("wire", fset, files, info)
	if err != nil {
		return "", err
	}
	return lowerPackage(&packages.Package{Fset: fset, Syntax: files, Types: typed, TypesInfo: info})
}

func TestLoweringTracksTypedChanges(t *testing.T) {
	base, err := lowerFixture(fixture)
	if err != nil {
		t.Fatal(err)
	}
	for _, mutation := range []struct{ from, to string }{
		{"offset <= bound", "offset < bound"},
		{"x + 2", "x - 2"},
		{"i+1", "i+2"},
		{"uint32 { return uint32(", "uint16 { return uint16("},
		{"||", "&&"},
		{"return p.family", "return p.hdrMode"},
		{"bound = 16", "bound = 15"},
		{"if accept(x) { return 0, false }", ""},
	} {
		got, err := lowerFixture(strings.Replace(fixture, mutation.from, mutation.to, 1))
		if err != nil {
			t.Fatal(err)
		}
		if got == base {
			t.Errorf("lowering missed change from %q to %q", mutation.from, mutation.to)
		}
	}
}

func TestLoweringIgnoresSpelling(t *testing.T) {
	base, err := lowerFixture(fixture)
	if err != nil {
		t.Fatal(err)
	}
	variant := strings.ReplaceAll(fixture, "offset", "pos")
	variant = strings.Replace(variant, "bound = 16", "bound = (8 << 1) // same typed value", 1)
	got, err := lowerFixture(variant)
	if err != nil {
		t.Fatal(err)
	}
	if got != base {
		t.Fatal("renaming a local or rewriting an equivalent constant changed the IR")
	}
}

func TestDifferentArchitectureBodies(t *testing.T) {
	t.Setenv("GOWORK", "off")
	root := t.TempDir()
	if err := os.MkdirAll(filepath.Join(root, "internal", "wire"), 0o700); err != nil {
		t.Fatal(err)
	}
	for path, src := range map[string]string{
		"go.mod":                      "module example.com/wire\ngo 1.26.0\n",
		"internal/wire/core_386.go":   fixture,
		"internal/wire/core_amd64.go": strings.Replace(fixture, "bound = 16", "bound = 17", 1),
	} {
		if err := os.WriteFile(filepath.Join(root, path), []byte(src), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	if err := run(root); err == nil || !strings.Contains(err.Error(), "IR differs") {
		t.Fatalf("mismatched architecture guard: %v", err)
	}
}

func TestLoweringRejectsUnsupportedCallee(t *testing.T) {
	if _, err := lowerFixture(strings.Replace(fixture, "x + 2", "x / 2", 1)); err == nil || !strings.Contains(err.Error(), "unsupported Wire operator") {
		t.Fatalf("unsupported division: %v", err)
	}
}
