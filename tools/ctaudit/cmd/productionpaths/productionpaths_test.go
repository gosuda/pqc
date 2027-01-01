package main

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
	"strings"
	"testing"

	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

func TestOperationRejectsChangedBackendDespiteValidEvidence(t *testing.T) {
	m := &policy{Components: map[string]component{
		"envelope":  {Backend: "Local", Anchors: []string{"local.seal"}},
		"transport": {Backend: "Standard", Anchors: []string{"std.seal"}},
	}}
	suite := suitePolicy{Routes: map[string][]string{"seal": {"envelope", "transport"}}, Backends: map[string]string{"seal": "Mixed"}}
	op := operationDef{Name: "Seal", Group: "seal", Anchors: []string{"probe.seal"}, Execution: "passing-execution.json"}
	symbols := []string{"local.seal", "probe.seal", "std.seal"}
	row, err := linkOperation(m, suite, op, symbols)
	if err != nil || row.Backend != "Mixed" || row.Symbols["std.seal"] != "std.seal" {
		t.Fatalf("valid mixed backend: row=%+v err=%v", row, err)
	}
	for _, wrong := range []string{"", "Local", "Standard", "External"} {
		suite.Backends["seal"] = wrong
		_, err := linkOperation(m, suite, op, symbols)
		if err == nil || !strings.Contains(err.Error(), "backend") {
			t.Errorf("unapproved backend %q accepted or diagnosed incorrectly: %v", wrong, err)
		}
	}
	suite.Backends["seal"] = "Mixed"
	_, err = linkOperation(m, suite, op, symbols[:2])
	if err == nil || !strings.Contains(err.Error(), "std.seal") {
		t.Fatalf("missing linked backend accepted or diagnosed incorrectly: %v", err)
	}
}

func TestDispatchRejectsChangedCompiledBranches(t *testing.T) {
	rule := dispatchRule{Predicate: "fixture.hasCPU", OnTrue: []string{"fixture.fast"}, OnFalse: []string{"fixture.baseline"}}
	cases := []struct {
		name string
		body string
		want string
	}{
		{"approved", "if hasCPU() { fast(); return }; baseline()", ""},
		{"removed", "if hasCPU() { fast(); return }", "missing false call fixture.baseline"},
		{"reversed", "if hasCPU() { baseline(); return }; fast()", "missing true call fixture.fast"},
		{"added", "if hasCPU() { fast(); other(); return }; baseline()", "unapproved true call fixture.other"},
		{"before guard", "other(); if hasCPU() { fast(); return }; baseline()", "unapproved dispatch call fixture.other"},
		{"bypass guard", "if dynamic == nil { return }; if hasCPU() { fast(); return }; baseline()", "does not guard every path from entry"},
		{"bypass leaf", "if hasCPU() { if dynamic == nil { return }; fast(); return }; baseline()", "can return without calling fixture.fast"},
		{"indirect", "if hasCPU() { fast(); dynamic(); return }; baseline()", "unapproved true call unknown"},
		{"unguarded", "fast(); baseline()", "missing predicate fixture.hasCPU"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			fn := compileGuard(t, tc.body)
			site, err := inspectDispatch(rule, fn)
			if tc.want == "" {
				if err != nil || !slices.Equal(site.OnTrue, rule.OnTrue) || !slices.Equal(site.OnFalse, rule.OnFalse) {
					t.Fatalf("approved dispatch: site=%+v err=%v", site, err)
				}
				return
			}
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("compiled dispatch mutation: got %v, want %q", err, tc.want)
			}
		})
	}
}

func TestFindAnchorExactABIWithWrapper(t *testing.T) {
	symbols := []string{"fixture.arm-fm", "fixture.arm.abi0", "fixture.other"}
	if got := findAnchor(symbols, "fixture.arm"); got != "fixture.arm.abi0" {
		t.Fatalf("assembly anchor hidden by method wrapper: %q", got)
	}
	if got := findAnchor(symbols, "fixture.ar"); got != "" {
		t.Fatalf("same-name prefix is not a package anchor: %q", got)
	}
}

func compileGuard(t *testing.T, body string) *ssa.Function {
	t.Helper()
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "dispatch.go", `package fixture
func hasCPU() bool { return false }
func fast() {}
func baseline() {}
func other() {}
func dispatch(dynamic func()) {`+body+`}
`, parser.SkipObjectResolution)
	if err != nil {
		t.Fatal(err)
	}
	var cfg types.Config
	p, _, err := ssautil.BuildPackage(&cfg, fset, types.NewPackage("fixture", "fixture"), []*ast.File{file}, ssa.SanityCheckFunctions)
	if err != nil {
		t.Fatal(err)
	}
	return p.Func("dispatch")
}
