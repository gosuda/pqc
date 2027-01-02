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

func TestSignedHistoryRequiresAuthBox(t *testing.T) {
	const claim = "Spec.Refinement.StreamHistory.initialized_history_refines"
	for _, source := range []string{"operation", "component"} {
		c := component{Backend: "Local"}
		op := operationDef{Name: "Read", Group: "stream_read"}
		if source == "component" {
			c.Functional = []string{claim}
		} else {
			op.Theorems = []string{claim}
		}
		m := &policy{Components: map[string]component{"stream": c}}
		s := suitePolicy{Routes: map[string][]string{op.Group: {"stream"}}, Backends: map[string]string{op.Group: "Local"}}
		for _, family := range []string{"secretbox", "sealbox", "cascade"} {
			s.Family = family
			if _, err := linkOperation(m, s, op, nil); err == nil || !strings.Contains(err.Error(), "requires AuthBox") {
				t.Fatalf("%s claim for %s: %v", source, family, err)
			}
		}
		s.Family = "authbox"
		row, err := linkOperation(m, s, op, nil)
		if err != nil || !slices.Contains(row.Functional, claim) {
			t.Fatalf("lost AuthBox %s claim: %v", source, err)
		}
	}
}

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

func TestSupportedVersionGo127Only(t *testing.T) {
	if !supportedVersion("go1.27.5") || !supportedVersion("go1.27.0") {
		t.Fatal("expected go1.27.* to be supported")
	}
	for _, v := range []string{"go1.26.12", "go1.26.0", "go1.25.0", "go1.28.0"} {
		if supportedVersion(v) {
			t.Fatalf("expected %s to be unsupported", v)
		}
	}
}

func TestCheckReachabilityFlagExclusivity(t *testing.T) {
	badArgs := [][]string{
		{"-check-reachability", "-inventory"},
		{"-check-reachability", "-box", "b", "-cascade", "c"},
		{"-check-reachability", "-target", "linux/amd64"},
		{"-check-reachability", "-tags", "purego"},
	}
	for _, args := range badArgs {
		o, err := parseOptions(args)
		if err != nil {
			t.Fatalf("parseOptions(%v): %v", args, err)
		}
		if _, err := o.collect(&policy{}); err == nil || !strings.Contains(err.Error(), "mutually exclusive") {
			t.Fatalf("collect(%v) = %v, want mutually exclusive error", args, err)
		}
	}
}

func TestKeyGenerateAllowsEmptyTheoremsWithComponentFunctional(t *testing.T) {
	groups := []string{"key_generate", "open"}
	ops := []operationDef{
		{Name: "Generate", Group: "key_generate", Anchors: []string{"pkg.Gen"}, Theorems: []string{}, Execution: "box.json", Assumptions: []string{"ok"}},
		{Name: "Open", Group: "open", Anchors: []string{"pkg.Open"}, Theorems: []string{"Spec.Refinement.T"}, Execution: "box.json", Assumptions: []string{"ok"}},
	}
	if err := validateOperations("secretbox", groups, ops); err != nil {
		t.Fatalf("key_generate with empty theorems rejected: %v", err)
	}
	badOp := slices.Clone(ops)
	badOp[1].Theorems = nil
	if err := validateOperations("secretbox", groups, badOp); err == nil {
		t.Fatal("non-key_generate with empty theorems accepted")
	}
	badEmpty := slices.Clone(ops)
	badEmpty[0].Theorems = []string{""}
	if err := validateOperations("secretbox", groups, badEmpty); err == nil {
		t.Fatal("key_generate with blank theorem string accepted")
	}

	m := &policy{
		Components: map[string]component{
			"random": {Backend: "Standard", Functional: []string{"crypto/rand"}},
			"empty":  {Backend: "Standard", Functional: nil},
		},
	}
	if !m.hasFunctionalEvidence(ops[0], []string{"random"}) {
		t.Fatal("expected routed component functional evidence to satisfy key_generate")
	}
	if m.hasFunctionalEvidence(ops[0], []string{"empty"}) {
		t.Fatal("expected empty routed component functional evidence to fail")
	}
}

func TestArchitectureAnchorsRequireX448MulAndSqrAsm(t *testing.T) {
	base := []string{
		module + "/aead/aegis256.aegisUpdateArch",
		module + "/aead/aegis256.aegisUpdateAsm.abi0",
		module + "/aead/aegis256.aegisUpdateBitslice",
		module + "/aead/aegis256.aesRoundBitslice",
		module + "/internal/kernels.X448FeMul",
		module + "/internal/kernels.x448FeMulAsm.abi0",
		module + "/internal/kernels.x448FeSqrAsm.abi0",
	}
	slices.Sort(base)
	if _, err := architectureAnchors(base); err != nil {
		t.Fatalf("complete anchors failed: %v", err)
	}
	withoutSqr := slices.DeleteFunc(slices.Clone(base), func(s string) bool {
		return strings.Contains(s, "x448FeSqrAsm")
	})
	if _, err := architectureAnchors(withoutSqr); err == nil || !strings.Contains(err.Error(), "x448FeSqrAsm") {
		t.Fatalf("missing x448FeSqrAsm accepted: %v", err)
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
