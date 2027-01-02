package main

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"golang.org/x/tools/go/callgraph/vta"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

type stubOracle struct {
	name  string
	edges map[string][]string
}

func (s *stubOracle) reachable(anchors []string) (map[string]bool, error) {
	out := make(map[string]bool)
	queue := make([]string, 0, len(anchors))
	for _, a := range anchors {
		if _, ok := s.edges[a]; !ok {
			return nil, fmt.Errorf("anchor %s not found in %s SSA program", a, s.name)
		}
		if !out[a] {
			out[a] = true
			queue = append(queue, a)
		}
	}
	for len(queue) > 0 {
		u := queue[0]
		queue = queue[1:]
		for _, v := range s.edges[u] {
			if !out[v] {
				out[v] = true
				queue = append(queue, v)
			}
		}
	}
	return out, nil
}

func TestLeanExtractionOpenUnfoldingAndPureClassification(t *testing.T) {
	unitFuncs := parseFixtureDemoFuncs(t)
	leanSrc := `
namespace Spec.Refinement.DemoRef

open Spec.GoModel.Demo

private def helperStep (x : UInt8) : UInt8 :=
  let y := stepDemoCore x
  demoState_update y

def wrapper (x : UInt8) : UInt8 :=
  helperStep x

theorem demo_refines (x : UInt8) (h : validDemoCore x = true) :
    let out := wrapper x
    out = x := by
  rfl

end Spec.Refinement.DemoRef
`
	mod := parseLeanModuleText(leanSrc, "DemoRef")
	thm, ok := mod.Theorems["Spec.Refinement.DemoRef.demo_refines"]
	if !ok {
		t.Fatalf("theorem not parsed: %+v", mod.Theorems)
	}
	ex, err := extractTheoremFuncs(mod, thm, unitFuncs)
	if err != nil {
		t.Fatalf("extractTheoremFuncs: %v", err)
	}
	wantAll := []string{
		module + "/demo.(*demoState).update",
		module + "/demo.stepDemoCore",
		module + "/demo.validDemoCore",
	}
	wantCore := []string{
		module + "/demo.(*demoState).update",
		module + "/demo.stepDemoCore",
	}
	if got := slices.Sorted(maps.Keys(ex.FAll)); !slices.Equal(got, wantAll) {
		t.Fatalf("FAll = %v, want %v", got, wantAll)
	}
	if got := slices.Sorted(maps.Keys(ex.FCore)); !slices.Equal(got, wantCore) {
		t.Fatalf("FCore = %v, want %v", got, wantCore)
	}
}

func parseFixtureDemoFuncs(t *testing.T) map[string]map[string]goFuncInfo {
	t.Helper()
	goSrc := `package demo

/*@
pure
decreases
@*/

func validDemoCore(x uint8) bool { return x == 1 }

func stepDemoCore(x uint8) uint8 { return x + 1 }

type demoState struct{}

func (d *demoState) update(x uint8) uint8 { return x }
`
	goPath := filepath.Join(t.TempDir(), "demo_core.go")
	if err := os.WriteFile(goPath, []byte(goSrc), 0o600); err != nil {
		t.Fatal(err)
	}
	unitFuncs := map[string]map[string]goFuncInfo{"Demo": {}}
	if err := parseGoFileFuncs(goPath, module+"/demo", unitFuncs["Demo"]); err != nil {
		t.Fatal(err)
	}
	if !unitFuncs["Demo"]["validDemoCore"].IsPure || unitFuncs["Demo"]["stepDemoCore"].IsPure {
		t.Fatalf("unexpected pure classification: %+v", unitFuncs["Demo"])
	}
	if got := unitFuncs["Demo"]["demoState_update"].CanonicalName; got != module+"/demo.(*demoState).update" {
		t.Fatalf("unexpected method mangling: got %q", got)
	}
	return unitFuncs
}

func TestCascadeTraceTargetsDoNotUnfoldConfirmedDuring(t *testing.T) {
	leanSrc := `
namespace Spec.Refinement.CascadeHistory

open Spec.GoModel.CascadeV3

def confirming (s : State) (i : Input) : Prop :=
  match i with
  | .openPacket e q _ _ => (step s i).2 = .packet e q
  | .streamFrame false f a => (stepStreamRecvFrameCore s.recv f a).Accepted = true
  | _ => False

def confirmedDuring (s : State) : List Input -> Prop
  | [] => False
  | i :: rest => confirming s i \/ confirmedDuring (step s i).1 rest

def initial (hs : pqsHandshakeState) : State := stepHandshakeSplitCore hs

def step (s : State) (i : Input) : State :=
  match i with
  | .nextPSK => canExportNextPSKCore s
  | _ => stepDatagramSealCore s

def run (s : State) (xs : List Input) : State := step s xs

theorem no_psk_before_confirmation (hs : pqsHandshakeState) (before : List Input) :
    let s := (run (initial hs) before).1
    ((step s .nextPSK).2 = .psk) /\
    (hs.Initiator = false -> ((step s .nextPSK).2 = .psk -> confirmedDuring (initial hs) before)) := by
  trivial

theorem empty_surface_trace (hs : pqsHandshakeState) (before : List Input) :
    let s := (run (initial hs) before).1
    s = s := by
  rfl

end Spec.Refinement.CascadeHistory
`
	unitFuncs := map[string]map[string]goFuncInfo{
		"CascadeV3": {
			"stepHandshakeSplitCore":  {CanonicalName: module + "/cascade.stepHandshakeSplitCore"},
			"canExportNextPSKCore":    {CanonicalName: module + "/cascade.canExportNextPSKCore", IsPure: true},
			"stepDatagramSealCore":    {CanonicalName: module + "/cascade.stepDatagramSealCore"},
			"stepStreamRecvFrameCore": {CanonicalName: module + "/cascade.stepStreamRecvFrameCore"},
		},
	}
	mod := parseLeanModuleText(leanSrc, "CascadeHistory")
	thm := mod.Theorems["Spec.Refinement.CascadeHistory.no_psk_before_confirmation"]
	ex, err := extractTheoremFuncs(mod, thm, unitFuncs)
	if err != nil {
		t.Fatalf("extract no_psk_before_confirmation: %v", err)
	}
	if !ex.IsCascadeTrace {
		t.Fatal("expected no_psk_before_confirmation to be classified as CascadeHistory trace theorem")
	}
	gotTargets := slices.Sorted(maps.Keys(ex.CascadeTargets))
	wantTargets := []string{module + "/cascade.canExportNextPSKCore"}
	if !slices.Equal(gotTargets, wantTargets) {
		t.Fatalf("CascadeTargets = %v, want %v (must not unfold confirmedDuring)", gotTargets, wantTargets)
	}
	emptyThm := mod.Theorems["Spec.Refinement.CascadeHistory.empty_surface_trace"]
	if _, err := extractTheoremFuncs(mod, emptyThm, unitFuncs); err == nil || !strings.Contains(err.Error(), "no CascadeHistory surface target") {
		t.Fatalf("empty surface trace theorem must fail closed, got %v", err)
	}
}

func TestNegativeFixturesRejectDeadAndDetachedCores(t *testing.T) {
	wirePkg := module + "/internal/wire."
	cascPkg := module + "/cascade."

	basePolicy := func() *policy {
		return &policy{
			Schema:     schema,
			RouteScope: "linux-native-default-fips-off",
			Suites: []suitePolicy{
				{
					ID: "0x11", Family: "secretbox",
					Routes:   map[string][]string{"stream_read": {"wire"}, "key_encode": {"wire"}},
					Backends: map[string]string{"stream_read": "Local", "key_encode": "Local"},
				},
				{
					ID: "0x31", Family: "sealbox",
					Routes:   map[string][]string{"stream_read": {"wire"}, "key_encode": {"wire"}},
					Backends: map[string]string{"stream_read": "Local", "key_encode": "Local"},
				},
				{
					ID: "0x21", Family: "cascade",
					Routes:   map[string][]string{"seal": {"wire"}, "open": {"wire"}, "ratchet": {"wire"}, "confirm_resume": {"wire"}},
					Backends: map[string]string{"seal": "Local", "open": "Local", "ratchet": "Local", "confirm_resume": "Local"},
				},
			},
			Families: map[string][]operationDef{
				"secretbox": {
					{Name: "Encode", Group: "key_encode", Anchors: []string{"sb.Encode"}, Theorems: []string{"Spec.Refinement.RootProtocols.wire_startHeader_and_keyHeader_refines_spec"}},
					{Name: "Read", Group: "stream_read", Anchors: []string{"sb.Read"}, Theorems: []string{"Spec.Refinement.WireTranslation.decodeU32BE_translation"}},
				},
				"sealbox": {
					{Name: "Encode", Group: "key_encode", Anchors: []string{"sl.Encode"}, Theorems: []string{"Spec.Refinement.RootProtocols.wire_startHeader_and_keyHeader_refines_spec"}},
					{Name: "Read", Group: "stream_read", Anchors: []string{"sl.Read"}, Theorems: []string{"Spec.Refinement.WireTranslation.decodeU32BE_translation"}},
				},
				"cascade": {
					{Name: "Confirm", Group: "confirm_resume", Anchors: []string{"c.NextPSK"}, Theorems: []string{"Spec.Refinement.CascadeHistory.no_psk_before_confirmation"}},
					{Name: "Seal", Group: "seal", Anchors: []string{"c.Seal"}, Theorems: []string{"Spec.Refinement.RootProtocols.cascadev3_session_ratchet_and_stream_refines_spec"}},
					{Name: "Open", Group: "open", Anchors: []string{"c.Open"}, Theorems: []string{"Spec.Refinement.CascadeHistory.failed_receive_no_mark_or_promote"}},
					{Name: "Ratchet", Group: "ratchet", Anchors: []string{"c.Ratchet"}, Theorems: []string{"Spec.Refinement.RootProtocols.cascadev3_session_ratchet_and_stream_refines_spec"}},
				},
			},
			Components: map[string]component{
				"wire": {
					Backend:    "Local",
					Anchors:    []string{wirePkg + "DecodeKeyHeader"},
					Functional: []string{"Spec.Refinement.RootProtocols.wire_startHeader_and_keyHeader_refines_spec"},
				},
			},
		}
	}

	extracted := map[string]extractedTheorem{
		"Spec.Refinement.RootProtocols.wire_startHeader_and_keyHeader_refines_spec": {
			FullName: "Spec.Refinement.RootProtocols.wire_startHeader_and_keyHeader_refines_spec",
			FAll:     map[string]bool{wirePkg + "encodeStartHeaderBytes": true, wirePkg + "encodeKeyHeaderBytes": true, wirePkg + "validateKeyHeaderCore": true},
			FCore:    map[string]bool{wirePkg + "encodeStartHeaderBytes": true, wirePkg + "encodeKeyHeaderBytes": true, wirePkg + "validateKeyHeaderCore": true},
		},
		"Spec.Refinement.WireTranslation.decodeU32BE_translation": {
			FullName: "Spec.Refinement.WireTranslation.decodeU32BE_translation",
			FAll:     map[string]bool{wirePkg + "decodeU32BE": true},
			FCore:    map[string]bool{wirePkg + "decodeU32BE": true},
		},
		"Spec.Refinement.WireTranslation.decodeU16BE_translation": {
			FullName: "Spec.Refinement.WireTranslation.decodeU16BE_translation",
			FAll:     map[string]bool{wirePkg + "decodeU16BE": true},
			FCore:    map[string]bool{wirePkg + "decodeU16BE": true},
		},
		"Spec.Refinement.RootProtocols.wire_streamHeaderBounds_and_lp16_refines_spec": {
			FullName: "Spec.Refinement.RootProtocols.wire_streamHeaderBounds_and_lp16_refines_spec",
			FAll:     map[string]bool{wirePkg + "encodeLP16Header": true, wirePkg + "decodeU16BE": true, wirePkg + "validateStreamHeaderBounds": true},
			FCore:    map[string]bool{wirePkg + "encodeLP16Header": true, wirePkg + "decodeU16BE": true, wirePkg + "validateStreamHeaderBounds": true},
		},
		"Spec.Refinement.RootProtocols.cascadev3_session_ratchet_and_stream_refines_spec": {
			FullName: "Spec.Refinement.RootProtocols.cascadev3_session_ratchet_and_stream_refines_spec",
			FAll:     map[string]bool{cascPkg + "stepAcquireDatagramModeCore": true, cascPkg + "stepDatagramSealCore": true},
			FCore:    map[string]bool{cascPkg + "stepAcquireDatagramModeCore": true, cascPkg + "stepDatagramSealCore": true},
		},
		"Spec.Refinement.CascadeHistory.no_psk_before_confirmation": {
			FullName:       "Spec.Refinement.CascadeHistory.no_psk_before_confirmation",
			FAll:           map[string]bool{cascPkg + "canExportNextPSKCore": true, cascPkg + "stepDatagramSealCore": true},
			FCore:          map[string]bool{cascPkg + "stepDatagramSealCore": true},
			IsCascadeTrace: true,
			CascadeTargets: map[string]bool{cascPkg + "canExportNextPSKCore": true},
		},
		"Spec.Refinement.CascadeHistory.failed_receive_no_mark_or_promote": {
			FullName:       "Spec.Refinement.CascadeHistory.failed_receive_no_mark_or_promote",
			FAll:           map[string]bool{cascPkg + "stepEpochRecvOpenCore": true, cascPkg + "stepDatagramSealCore": true},
			FCore:          map[string]bool{cascPkg + "stepEpochRecvOpenCore": true, cascPkg + "stepDatagramSealCore": true},
			IsCascadeTrace: true,
			CascadeTargets: map[string]bool{cascPkg + "stepEpochRecvOpenCore": true},
		},
	}

	baseGraphs := func() map[string]callOracle {
		return map[string]callOracle{
			"boxmatrix": &stubOracle{
				name: "boxmatrix",
				edges: map[string][]string{
					"sb.Encode":                  {wirePkg + "encodeKeyHeaderBytes", wirePkg + "encodeStartHeaderBytes"},
					"sb.Read":                    {wirePkg + "decodeU32BE", wirePkg + "validateStreamHeaderBounds"},
					"sl.Encode":                  {wirePkg + "encodeKeyHeaderBytes", wirePkg + "encodeStartHeaderBytes"},
					"sl.Read":                    {wirePkg + "decodeU32BE", wirePkg + "validateStreamHeaderBounds"},
					wirePkg + "DecodeKeyHeader":  {wirePkg + "validateKeyHeaderCore"},
					wirePkg + "decodeU16BE":      {},
					wirePkg + "encodeLP16Header": {},
				},
			},
			"peermatrix": &stubOracle{
				name: "peermatrix",
				edges: map[string][]string{
					"c.NextPSK":                 {cascPkg + "canExportNextPSKCore"},
					"c.Seal":                    {cascPkg + "stepAcquireDatagramModeCore", cascPkg + "stepDatagramSealCore", wirePkg + "encodeKeyHeaderBytes", wirePkg + "encodeStartHeaderBytes"},
					"c.Open":                    {cascPkg + "stepEpochRecvOpenCore"},
					"c.Ratchet":                 {cascPkg + "stepAcquireDatagramModeCore"},
					wirePkg + "DecodeKeyHeader": {wirePkg + "validateKeyHeaderCore"},
				},
			},
		}
	}

	if _, err := evaluateReachability(basePolicy(), baseGraphs(), extracted); err != nil {
		t.Fatalf("baseline valid policy failed: %v", err)
	}

	t.Run("dead decodeU16BE on secretbox.stream_read fails", func(t *testing.T) {
		p := basePolicy()
		p.Families["secretbox"][1].Theorems = append(p.Families["secretbox"][1].Theorems, "Spec.Refinement.WireTranslation.decodeU16BE_translation")
		if _, err := evaluateReachability(p, baseGraphs(), extracted); err == nil || !strings.Contains(err.Error(), "decodeU16BE") {
			t.Fatalf("expected decodeU16BE reachability failure on secretbox.stream_read, got %v", err)
		}
	})

	t.Run("dead decodeU16BE on sealbox.stream_read fails", func(t *testing.T) {
		p := basePolicy()
		p.Families["sealbox"][1].Theorems = append(p.Families["sealbox"][1].Theorems, "Spec.Refinement.WireTranslation.decodeU16BE_translation")
		if _, err := evaluateReachability(p, baseGraphs(), extracted); err == nil || !strings.Contains(err.Error(), "decodeU16BE") {
			t.Fatalf("expected decodeU16BE reachability failure on sealbox.stream_read, got %v", err)
		}
	})

	t.Run("detached stepDatagramSealCore from cascade.seal fails bundle completeness", func(t *testing.T) {
		g := baseGraphs()
		peer := g["peermatrix"].(*stubOracle)
		peer.edges["c.Seal"] = []string{cascPkg + "stepAcquireDatagramModeCore", wirePkg + "encodeKeyHeaderBytes", wirePkg + "encodeStartHeaderBytes"}
		if _, err := evaluateReachability(basePolicy(), g, extracted); err == nil || !strings.Contains(err.Error(), "stepDatagramSealCore") {
			t.Fatalf("expected stepDatagramSealCore failure when detached from cascade.seal, got %v", err)
		}
	})

	t.Run("dead encodeLP16Header in bundle fails invariant 3", func(t *testing.T) {
		p := basePolicy()
		p.Families["secretbox"][1].Theorems = append(p.Families["secretbox"][1].Theorems, "Spec.Refinement.RootProtocols.wire_streamHeaderBounds_and_lp16_refines_spec")
		if _, err := evaluateReachability(p, baseGraphs(), extracted); err == nil || !strings.Contains(err.Error(), "encodeLP16Header") {
			t.Fatalf("expected encodeLP16Header bundle failure, got %v", err)
		}
	})

	t.Run("receive trace theorem on cascade.ratchet fails invariant 1b", func(t *testing.T) {
		p := basePolicy()
		p.Families["cascade"][3].Theorems = append(p.Families["cascade"][3].Theorems, "Spec.Refinement.CascadeHistory.failed_receive_no_mark_or_promote")
		if _, err := evaluateReachability(p, baseGraphs(), extracted); err == nil || !strings.Contains(err.Error(), "CascadeHistory targets") {
			t.Fatalf("expected CascadeHistory target failure on cascade.ratchet, got %v", err)
		}
	})

	t.Run("non-wire component missing one F_core function fails invariant 2", func(t *testing.T) {
		p := basePolicy()
		p.Components["aegis"] = component{
			Backend:    "Local",
			Anchors:    []string{"sb.Read"},
			Functional: []string{"Spec.Refinement.RootProtocols.wire_streamHeaderBounds_and_lp16_refines_spec"},
		}
		p.Suites[0].Routes["stream_read"] = []string{"wire", "aegis"}
		if _, err := evaluateReachability(p, baseGraphs(), extracted); err == nil || !strings.Contains(err.Error(), "component aegis") {
			t.Fatalf("expected component non-vacuity failure for non-wire component, got %v", err)
		}
	})
}

type reachExpectation struct {
	anchor, want, forbid string
}

func TestVTAContextSensitiveSecretmemDoIsolation(t *testing.T) {
	g := buildSyntheticSampleGraph(t, "package sample\nimport \""+module+"/internal/secretmem\"\n"+
		"func coreA() {}\nfunc coreB() {}\n"+
		"func anchorA() { secretmem.Do(func() { coreA() }) }\n"+
		"func anchorB() { secretmem.Do(func() { coreB() }) }\n")
	assertReachesOnly(t, g, reachExpectation{"sample.anchorA", "sample.coreA", "sample.coreB"})
	assertReachesOnly(t, g, reachExpectation{"sample.anchorB", "sample.coreB", "sample.coreA"})
}

func TestVTAIndirectSecretmemDoFailsClosed(t *testing.T) {
	g := buildSyntheticSampleGraph(t, "package sample\nimport \""+module+"/internal/secretmem\"\n"+
		"func coreA() {}\nfunc coreB() {}\n"+
		"func helper(fn func()) { secretmem.Do(fn) }\n"+
		"func anchorA() { helper(func() { coreA() }) }\n"+
		"func anchorB() { helper(func() { coreB() }) }\n")
	if _, err := g.reachable([]string{"sample.anchorA"}); err == nil || !strings.Contains(err.Error(), "unresolved indirect closure argument") {
		t.Fatalf("indirect secretmem.Do must fail closed, got %v", err)
	}
}

func TestLeanParserSectionsLemmaAndAmbiguousOpen(t *testing.T) {
	leanSrc := `
namespace Spec.Refinement.DemoRef

open Spec.GoModel.Demo

section Helpers
def helperInside (x : UInt8) : UInt8 := stepDemoCore x
end Helpers

@[simp]
lemma demo_theorem_alias (x : UInt8) : helperInside x = x := by
  rfl

end Spec.Refinement.DemoRef
`
	mod := parseLeanModuleText(leanSrc, "DemoRef")
	thm, ok := mod.Theorems["Spec.Refinement.DemoRef.demo_theorem_alias"]
	if !ok {
		t.Fatalf("lemma after section ... end not parsed: %+v", mod.Theorems)
	}
	if !strings.Contains(thm.Conclusion, "helperInside") {
		t.Fatalf("unexpected lemma conclusion: %q", thm.Conclusion)
	}
	unitFuncs := map[string]map[string]goFuncInfo{
		"Demo":  {"stepDemoCore": {CanonicalName: module + "/demo.stepDemoCore"}},
		"Other": {"stepDemoCore": {CanonicalName: module + "/other.stepDemoCore"}},
	}
	if _, err := extractTheoremFuncs(mod, thm, unitFuncs); err != nil {
		t.Fatalf("extractTheoremFuncs single open unit: %v", err)
	}
	mod.OpenUnits["Other"] = nil
	if _, err := extractTheoremFuncs(mod, thm, unitFuncs); err == nil || !strings.Contains(err.Error(), "ambiguous unqualified GoModel symbol") {
		t.Fatalf("ambiguous opened GoModel units must fail closed, got %v", err)
	}
}

func assertReachesOnly(t *testing.T, g *probeGraph, exp reachExpectation) {
	t.Helper()
	reached, err := g.reachable([]string{exp.anchor})
	if err != nil {
		t.Fatal(err)
	}
	if !reached[exp.want] || reached[exp.forbid] {
		t.Fatalf("secretmem.Do leaked across callers from %s: reached=%v", exp.anchor, slices.Sorted(maps.Keys(reached)))
	}
}

type syntheticPkg struct {
	path, name string
	file       *ast.File
	imp        types.Importer
}

func buildSyntheticSampleGraph(t *testing.T, callerSrc string) *probeGraph {
	t.Helper()
	fset := token.NewFileSet()
	secretFile := mustParseGo(t, fset, "secret.go", "package secretmem\nfunc Do(fn func()) { fn() }\n")
	callerFile := mustParseGo(t, fset, "sample.go", callerSrc)

	prog := ssa.NewProgram(fset, ssa.InstantiateGenerics)
	secretTypes, secretInfo := mustTypeCheck(t, fset, syntheticPkg{
		path: module + "/internal/secretmem", name: "secretmem", file: secretFile,
	})
	imp := importerFunc(func(path string) (*types.Package, error) {
		if path == module+"/internal/secretmem" {
			return secretTypes, nil
		}
		return nil, fmt.Errorf("unexpected import %s", path)
	})
	callerTypes, callerInfo := mustTypeCheck(t, fset, syntheticPkg{
		path: "sample", name: "sample", file: callerFile, imp: imp,
	})
	prog.CreatePackage(secretTypes, []*ast.File{secretFile}, secretInfo, true)
	prog.CreatePackage(callerTypes, []*ast.File{callerFile}, callerInfo, true)
	prog.Build()
	funcs := ssautil.AllFunctions(prog)
	return indexVTACallGraph("sample", funcs, vta.CallGraph(funcs, nil))
}

func mustParseGo(t *testing.T, fset *token.FileSet, name, src string) *ast.File {
	t.Helper()
	file, err := parser.ParseFile(fset, name, src, 0)
	if err != nil {
		t.Fatal(err)
	}
	return file
}

func mustTypeCheck(t *testing.T, fset *token.FileSet, spec syntheticPkg) (*types.Package, *types.Info) {
	t.Helper()
	info := &types.Info{
		Types:        make(map[ast.Expr]types.TypeAndValue),
		Defs:         make(map[*ast.Ident]types.Object),
		Uses:         make(map[*ast.Ident]types.Object),
		Implicits:    make(map[ast.Node]types.Object),
		Selections:   make(map[*ast.SelectorExpr]*types.Selection),
		Instances:    make(map[*ast.Ident]types.Instance),
		FileVersions: make(map[*ast.File]string),
	}
	pkg := types.NewPackage(spec.path, spec.name)
	cfg := types.Config{Importer: spec.imp}
	if err := types.NewChecker(&cfg, fset, pkg, info).Files([]*ast.File{spec.file}); err != nil {
		t.Fatal(err)
	}
	return pkg, info
}

type importerFunc func(path string) (*types.Package, error)

func (f importerFunc) Import(path string) (*types.Package, error) {
	return f(path)
}

type dropFuncOracle struct {
	base callOracle
	drop string
}

func (d *dropFuncOracle) reachable(anchors []string) (map[string]bool, error) {
	reached, err := d.base.reachable(anchors)
	if err != nil {
		return nil, err
	}
	delete(reached, d.drop)
	return reached, nil
}

func TestExtractRealPolicyTheorems(t *testing.T) {
	repoRoot, err := resolveRepoRoot("verify/production.yml")
	if err != nil {
		t.Fatalf("resolveRepoRoot: %v", err)
	}
	m, err := readPolicy(filepath.Join(repoRoot, "verify", "production.yml"))
	if err != nil {
		t.Fatalf("readPolicy: %v", err)
	}
	extracted, err := extractPolicyTheorems(m, repoRoot)
	if err != nil {
		t.Fatalf("extractPolicyTheorems: %v", err)
	}
	if len(extracted) < 20 {
		t.Fatalf("expected at least 20 extracted refinement theorems, got %d", len(extracted))
	}
	psk := extracted["Spec.Refinement.CascadeHistory.no_psk_before_confirmation"]
	if !psk.IsCascadeTrace {
		t.Fatal("expected no_psk_before_confirmation to be a CascadeHistory trace theorem")
	}
	wantPSK := []string{module + "/cascade.canExportNextPSKCore"}
	if got := slices.Sorted(maps.Keys(psk.CascadeTargets)); !slices.Equal(got, wantPSK) {
		t.Fatalf("no_psk_before_confirmation targets = %v, want %v", got, wantPSK)
	}
	u16 := extracted["Spec.Refinement.WireTranslation.decodeU16BE_translation"]
	wantU16 := []string{module + "/internal/wire.decodeU16BE"}
	if got := slices.Sorted(maps.Keys(u16.FCore)); !slices.Equal(got, wantU16) {
		t.Fatalf("decodeU16BE_translation FCore = %v, want %v", got, wantU16)
	}
}

func TestRealRepoReachabilityAndNegativeMutations(t *testing.T) {
	if testing.Short() {
		t.Skip("skipping full VTA call graph test in -short mode")
	}
	repoRoot, err := resolveRepoRoot("verify/production.yml")
	if err != nil {
		t.Fatalf("resolveRepoRoot: %v", err)
	}
	manifestPath := filepath.Join(repoRoot, "verify", "production.yml")
	m, err := readPolicy(manifestPath)
	if err != nil {
		t.Fatalf("readPolicy: %v", err)
	}
	extracted, err := extractPolicyTheorems(m, repoRoot)
	if err != nil {
		t.Fatalf("extractPolicyTheorems: %v", err)
	}
	boxGraph, err := buildVTACallGraph(repoRoot, "boxmatrix")
	if err != nil {
		t.Fatalf("buildVTACallGraph(boxmatrix): %v", err)
	}
	peerGraph, err := buildVTACallGraph(repoRoot, "peermatrix")
	if err != nil {
		t.Fatalf("buildVTACallGraph(peermatrix): %v", err)
	}
	graphs := map[string]callOracle{"boxmatrix": boxGraph, "peermatrix": peerGraph}
	if _, err := evaluateReachability(m, graphs, extracted); err != nil {
		t.Fatalf("real verify/production.yml failed reachability gate: %v", err)
	}

	t.Run("dead decodeU16BE on secretbox.stream_read fails", func(t *testing.T) {
		mut, err := readPolicy(manifestPath)
		if err != nil {
			t.Fatal(err)
		}
		for i := range mut.Families["secretbox"] {
			if mut.Families["secretbox"][i].Group == "stream_read" {
				mut.Families["secretbox"][i].Theorems = append(mut.Families["secretbox"][i].Theorems,
					"Spec.Refinement.WireTranslation.decodeU16BE_translation")
			}
		}
		if _, err := evaluateReachability(mut, graphs, extracted); err == nil || !strings.Contains(err.Error(), "decodeU16BE") {
			t.Fatalf("expected decodeU16BE failure on secretbox.stream_read, got %v", err)
		}
	})

	t.Run("dead decodeU16BE on sealbox.stream_read fails", func(t *testing.T) {
		mut, err := readPolicy(manifestPath)
		if err != nil {
			t.Fatal(err)
		}
		for i := range mut.Families["sealbox"] {
			if mut.Families["sealbox"][i].Group == "stream_read" {
				mut.Families["sealbox"][i].Theorems = append(mut.Families["sealbox"][i].Theorems,
					"Spec.Refinement.WireTranslation.decodeU16BE_translation")
			}
		}
		if _, err := evaluateReachability(mut, graphs, extracted); err == nil || !strings.Contains(err.Error(), "decodeU16BE") {
			t.Fatalf("expected decodeU16BE failure on sealbox.stream_read, got %v", err)
		}
	})

	t.Run("uncalled stepDatagramSealCore fails bundle completeness", func(t *testing.T) {
		mutGraphs := map[string]callOracle{
			"boxmatrix":  boxGraph,
			"peermatrix": &dropFuncOracle{base: peerGraph, drop: module + "/cascade.stepDatagramSealCore"},
		}
		if _, err := evaluateReachability(m, mutGraphs, extracted); err == nil || !strings.Contains(err.Error(), "stepDatagramSealCore") {
			t.Fatalf("expected stepDatagramSealCore bundle failure, got %v", err)
		}
	})

	t.Run("receive trace theorem on cascade.ratchet fails", func(t *testing.T) {
		mut, err := readPolicy(manifestPath)
		if err != nil {
			t.Fatal(err)
		}
		for i := range mut.Families["cascade"] {
			if mut.Families["cascade"][i].Group == "ratchet" {
				mut.Families["cascade"][i].Theorems = append(mut.Families["cascade"][i].Theorems,
					"Spec.Refinement.CascadeHistory.failed_receive_no_mark_or_promote")
			}
		}
		if _, err := evaluateReachability(mut, graphs, extracted); err == nil || !strings.Contains(err.Error(), "CascadeHistory targets") {
			t.Fatalf("expected CascadeHistory failure on cascade.ratchet, got %v", err)
		}
	})
}
