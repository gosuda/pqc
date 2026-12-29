package audit

import (
	"context"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func TestMemSafeRepo(t *testing.T) {
	ctx := context.Background()
	root := filepath.Join("..", "..", "..")
	report, err := runMemSafeAudit(ctx, root)
	if err != nil {
		t.Fatalf("runMemSafeAudit error: %v", err)
	}
	assertRepoCoverage(t, report.Stats)
	logAndVerifyRepoFindings(t, report)
	if len(report.Findings) == 0 {
		if checkErr := CheckMemSafe(ctx, root); checkErr != nil {
			t.Fatalf("CheckMemSafe failed despite 0 findings: %v", checkErr)
		}
	}
}

func assertRepoCoverage(t *testing.T, stats memSafeStats) {
	t.Helper()
	t.Logf("stats: modules=%d pkgs=%d funcs=%d gobraSkipped=%d sites=%d gobraBoundaryCalls=%d",
		stats.Modules,
		stats.Packages,
		stats.Functions,
		stats.GobraSkippedFuncs,
		stats.SitesChecked,
		stats.GobraBoundaryCalls,
	)
	if stats.Modules != 1 {
		t.Fatalf("expected 1 audited module (root), got %d", stats.Modules)
	}
	if stats.Packages < 45 {
		t.Fatalf("expected >= 45 audited production packages, got %d", stats.Packages)
	}
	if stats.GobraBoundaryCalls < 700 {
		t.Fatalf("expected >= 700 checked Gobra boundary calls, got %d", stats.GobraBoundaryCalls)
	}
}

func logAndVerifyRepoFindings(t *testing.T, report memSafeReport) {
	t.Helper()
	byKind := make(map[string][]memSafeFinding)
	for _, f := range report.Findings {
		byKind[f.kind] = append(byKind[f.kind], f)
	}
	mustBeZero := []string{
		"gobra-precond",
		"unrecorded-gobra-call",
		"panic",
		"slice-to-array-ptr",
		"type-assert",
		"div-by-zero",
		"signed-div-overflow",
		"make-chan",
		"nil-deref",
		"nil-store",
		"nil-map",
	}
	for _, kind := range mustBeZero {
		if list := byKind[kind]; len(list) > 0 {
			t.Errorf("unexpected %s findings (%d), first: %s", kind, len(list), list[0].String())
		}
	}
	heuristicRatchet := map[string]int{
		"make-slice":      35,
		"nil-array-index": 251,
		"nil-array-slice": 4,
		"nil-field":       231,
		"nil-func-call":   28,
		"nil-iface-call":  54,
		"oob-index":       331,
		"oob-slice":       299,
	}
	kinds := make([]string, 0, len(byKind))
	for k := range byKind {
		kinds = append(kinds, k)
	}
	slices.Sort(kinds)
	t.Logf("total findings: %d", len(report.Findings))
	for _, k := range kinds {
		n := len(byKind[k])
		t.Logf("  kind %-22s: %d", k, n)
		limit, ok := heuristicRatchet[k]
		if !ok {
			t.Errorf("unallowed finding kind %s (%d), first: %s", k, n, byKind[k][0].String())
			continue
		}
		if n > limit {
			t.Errorf("heuristic finding regression for %s: got %d > ratchet cap %d (first: %s)", k, n, limit, byKind[k][0].String())
		}
	}
}

func makeMemSafeRepo(t *testing.T, manifestJSON string, files map[string]string) string {
	t.Helper()
	root := t.TempDir()
	writeMemSafeFile(t, root, "go.mod", "module example.com/msneg\n\ngo 1.26.0\n")
	if manifestJSON == "" {
		manifestJSON = `{"schema_version": 1, "targets": []}`
	}
	writeMemSafeFile(t, root, "verify/gobra/manifest.json", manifestJSON)
	for rel, content := range files {
		writeMemSafeFile(t, root, rel, content)
	}
	return root
}

func writeMemSafeFile(t *testing.T, root, rel, content string) {
	t.Helper()
	p := filepath.Join(root, filepath.FromSlash(rel))
	if err := os.MkdirAll(filepath.Dir(p), 0o750); err != nil {
		t.Fatalf("mkdir %s: %v", p, err)
	}
	if err := os.WriteFile(p, []byte(content), 0o600); err != nil {
		t.Fatalf("write %s: %v", p, err)
	}
}

func TestMemSafePositivePatterns(t *testing.T) {
	t.Parallel()
	ctx := context.Background()
	manifest := `{
		"schema_version": 1,
		"targets": [{
			"id": "core",
			"pkg": "example.com/msneg",
			"shard": "core",
			"module": "example.com/msneg",
			"files": ["core.go"],
			"entrypoints": [{
				"symbol": "example.com/msneg.coreAllPreconds",
				"self_validates_scalars": false,
				"caller_preconds": [
					{"param": 0, "kind": "non_nil"},
					{"param": 1, "kind": "len_eq", "len": 32},
					{"param": 2, "kind": "len_ge", "min": 16},
					{"param": 2, "kind": "len_le", "max": 64},
					{"param": 3, "other": 2, "kind": "len_eq_param"},
					{"params": [1, 2], "kind": "disjoint"},
					{"param": 4, "kind": "scalar_range", "min": 0, "max": 255},
					{"param": 5, "kind": "scalar_enum", "values": [2, 3, 4]}
				]
			}]
		}]
	}`
	files := map[string]string{
		"internal/slicealias/alias.go": `package slicealias
func AnyOverlap(a, b []byte) bool { return len(a) > 0 && len(b) > 0 && &a[0] == &b[0] }
`,
		"core.go": `package msneg
func coreAllPreconds(p *[32]byte, a, b, c []byte, n, k int) byte {
	return p[0] ^ a[0] ^ b[0] ^ c[0] ^ byte(n+k)
}
`,
		"safe.go": `package msneg

import (
	"example.com/msneg/internal/slicealias"
)

type greeter interface{ Greet() int }

func SafeOps(s, b, c []byte, p *int, g any, x, y int64) (int, []byte) {
	if p == nil || len(s) < 32 || len(b) < 16 || len(b) > 64 || len(c) != len(b) {
		return 0, nil
	}
	s32 := s[:32]
	if slicealias.AnyOverlap(s32, b) {
		return 0, nil
	}
	arr := (*[32]byte)(s32)
	acc := int(coreAllPreconds(arr, s32, b, c, 42, 3))
	for i := range len(b) {
		acc += int(b[i])
	}
	nBlocks := len(s) / 4
	for i := range nBlocks {
		off := i * 4
		blk := s[off : off+4]
		acc += int(blk[0]) + int(blk[3])
	}
	if gr, ok := g.(greeter); ok {
		acc += gr.Greet()
	}
	if y != 0 && y != -1 {
		acc += int(x / y)
	}
	buf := make([]byte, len(b), len(b)+16)
	return acc + *p, buf
}

func SafeStride(rows, cols int) byte {
	if rows <= 0 || cols <= 0 || rows > 16 || cols > 16 {
		return 0
	}
	grid := make([]byte, rows*cols)
	var sum byte
	for r := range rows {
		for c := range cols {
			sum ^= grid[r*cols+c]
		}
	}
	return sum
}
`,
	}
	root := makeMemSafeRepo(t, manifest, files)
	if err := CheckMemSafe(ctx, root); err != nil {
		t.Fatalf("expected clean CheckMemSafe on safe patterns, got:\n%v", err)
	}
}

type negMutationCase struct {
	name     string
	manifest string
	files    map[string]string
	wantSub  string
}

func corePanicMutationCases() []negMutationCase {
	return []negMutationCase{
		{
			name:    "oob_index",
			files:   map[string]string{"p.go": "package msneg\nfunc OOB(s []byte, i int) byte { return s[i] }\n"},
			wantSub: "[oob-index]",
		},
		{
			name:    "oob_slice",
			files:   map[string]string{"p.go": "package msneg\nfunc BadSlice(s []byte, n int) []byte { return s[:n] }\n"},
			wantSub: "[oob-slice]",
		},
		{
			name:    "short_slice_to_array_ptr",
			files:   map[string]string{"p.go": "package msneg\nfunc ShortCast(s []byte) *[32]byte {\n\tif len(s) < 16 { return nil }\n\treturn (*[32]byte)(s)\n}\n"},
			wantSub: "[slice-to-array-ptr]",
		},
		{
			name:    "nil_pointer_deref",
			files:   map[string]string{"p.go": "package msneg\nfunc Deref(p *int) int { return *p }\n"},
			wantSub: "[nil-deref]",
		},
		{
			name:    "nil_field_deref",
			files:   map[string]string{"p.go": "package msneg\ntype S struct{ X int }\nfunc Field(s *S) int { return s.X }\n"},
			wantSub: "[nil-field]",
		},
		{
			name:    "nil_iface_call",
			files:   map[string]string{"p.go": "package msneg\ntype I interface{ F() int }\nfunc Call(i I) int { return i.F() }\n"},
			wantSub: "[nil-iface-call]",
		},
		{
			name:    "div_by_zero",
			files:   map[string]string{"p.go": "package msneg\nfunc DivZero(a, b uint64) uint64 { return a / b }\n"},
			wantSub: "[div-by-zero]",
		},
		{
			name:    "signed_minint_div_neg_one",
			files:   map[string]string{"p.go": "package msneg\nfunc SignedDiv(a, b int64) int64 {\n\tif b == 0 { return 0 }\n\treturn a / b\n}\n"},
			wantSub: "[signed-div-overflow]",
		},
		{
			name:    "unchecked_type_assert",
			files:   map[string]string{"p.go": "package msneg\nfunc Assert(x any) int { return x.(int) }\n"},
			wantSub: "[type-assert]",
		},
		{
			name:    "negative_make_slice",
			files:   map[string]string{"p.go": "package msneg\nfunc BadMake(n int) []byte { return make([]byte, n) }\n"},
			wantSub: "[make-slice]",
		},
		{
			name:    "make_slice_len_gt_cap",
			files:   map[string]string{"p.go": "package msneg\nfunc BadMakeCap(a, b int) []byte {\n\tif a < 0 || b < 0 { return nil }\n\treturn make([]byte, a, b)\n}\n"},
			wantSub: "[make-slice]",
		},
		{
			name:    "unallowed_panic",
			files:   map[string]string{"p.go": "package msneg\nfunc Boom() { panic(\"boom\") }\n"},
			wantSub: "[panic]",
		},
	}
}

func gobraBoundaryMutationCases() []negMutationCase {
	return []negMutationCase{
		{
			name:     "gobra_precond_non_nil",
			manifest: `{"schema_version":1,"targets":[{"id":"core","pkg":"example.com/msneg","shard":"core","module":"example.com/msneg","files":["core.go"],"entrypoints":[{"symbol":"example.com/msneg.coreNeedPtr","self_validates_scalars":true,"caller_preconds":[{"param":0,"kind":"non_nil"}]}]}]}`,
			files: map[string]string{
				"core.go": "package msneg\nfunc coreNeedPtr(p *[32]byte) byte { return p[0] }\n",
				"wrap.go": "package msneg\nfunc CallBad(p *[32]byte) byte { return coreNeedPtr(p) }\n",
			},
			wantSub: "[gobra-precond]",
		},
		{
			name:     "gobra_precond_disjoint",
			manifest: `{"schema_version":1,"targets":[{"id":"core","pkg":"example.com/msneg","shard":"core","module":"example.com/msneg","files":["core.go"],"entrypoints":[{"symbol":"example.com/msneg.coreDisj","self_validates_scalars":true,"caller_preconds":[{"params":[0,1],"kind":"disjoint"}]}]}]}`,
			files: map[string]string{
				"core.go": "package msneg\nfunc coreDisj(a, b *[32]byte) { a[0] = b[0] }\n",
				"wrap.go": "package msneg\nfunc CallAlias() { var x [32]byte; coreDisj(&x, &x) }\n",
			},
			wantSub: "[gobra-precond]",
		},
		{
			name:     "gobra_precond_len_eq",
			manifest: `{"schema_version":1,"targets":[{"id":"core","pkg":"example.com/msneg","shard":"core","module":"example.com/msneg","files":["core.go"],"entrypoints":[{"symbol":"example.com/msneg.coreLen32","self_validates_scalars":true,"caller_preconds":[{"param":0,"kind":"len_eq","len":32}]}]}]}`,
			files: map[string]string{
				"core.go": "package msneg\nfunc coreLen32(b []byte) byte { return b[0] }\n",
				"wrap.go": "package msneg\nfunc CallShort(b []byte) byte { return coreLen32(b) }\n",
			},
			wantSub: "[gobra-precond]",
		},
		{
			name:     "gobra_precond_len_ge",
			manifest: `{"schema_version":1,"targets":[{"id":"core","pkg":"example.com/msneg","shard":"core","module":"example.com/msneg","files":["core.go"],"entrypoints":[{"symbol":"example.com/msneg.coreLenGe","self_validates_scalars":true,"caller_preconds":[{"param":0,"kind":"len_ge","min":16}]}]}]}`,
			files: map[string]string{
				"core.go": "package msneg\nfunc coreLenGe(b []byte) byte { return b[0] }\n",
				"wrap.go": "package msneg\nfunc CallTooShort(b []byte) byte { return coreLenGe(b) }\n",
			},
			wantSub: "[gobra-precond]",
		},
		{
			name:     "gobra_precond_len_le",
			manifest: `{"schema_version":1,"targets":[{"id":"core","pkg":"example.com/msneg","shard":"core","module":"example.com/msneg","files":["core.go"],"entrypoints":[{"symbol":"example.com/msneg.coreLenLe","self_validates_scalars":true,"caller_preconds":[{"param":0,"kind":"len_le","max":64}]}]}]}`,
			files: map[string]string{
				"core.go": "package msneg\nfunc coreLenLe(b []byte) int { return len(b) }\n",
				"wrap.go": "package msneg\nfunc CallTooLong(b []byte) int { return coreLenLe(b) }\n",
			},
			wantSub: "[gobra-precond]",
		},
		{
			name:     "gobra_precond_len_eq_param",
			manifest: `{"schema_version":1,"targets":[{"id":"core","pkg":"example.com/msneg","shard":"core","module":"example.com/msneg","files":["core.go"],"entrypoints":[{"symbol":"example.com/msneg.coreSameLen","self_validates_scalars":true,"caller_preconds":[{"param":0,"other":1,"kind":"len_eq_param"}]}]}]}`,
			files: map[string]string{
				"core.go": "package msneg\nfunc coreSameLen(a, b []byte) int { return len(a) + len(b) }\n",
				"wrap.go": "package msneg\nfunc CallMismatch(a, b []byte) int { return coreSameLen(a, b) }\n",
			},
			wantSub: "[gobra-precond]",
		},
		{
			name:     "gobra_precond_scalar_range",
			manifest: `{"schema_version":1,"targets":[{"id":"core","pkg":"example.com/msneg","shard":"core","module":"example.com/msneg","files":["core.go"],"entrypoints":[{"symbol":"example.com/msneg.coreRange","self_validates_scalars":false,"caller_preconds":[{"param":0,"kind":"scalar_range","min":0,"max":255}]}]}]}`,
			files: map[string]string{
				"core.go": "package msneg\nfunc coreRange(n int) int { return n }\n",
				"wrap.go": "package msneg\nfunc CallRange(n int) int { return coreRange(n) }\n",
			},
			wantSub: "[gobra-precond]",
		},
		{
			name:     "gobra_precond_scalar_enum",
			manifest: `{"schema_version":1,"targets":[{"id":"core","pkg":"example.com/msneg","shard":"core","module":"example.com/msneg","files":["core.go"],"entrypoints":[{"symbol":"example.com/msneg.coreEnum","self_validates_scalars":false,"caller_preconds":[{"param":0,"kind":"scalar_enum","values":[2,3,4]}]}]}]}`,
			files: map[string]string{
				"core.go": "package msneg\nfunc coreEnum(k int) int { return k }\n",
				"wrap.go": "package msneg\nfunc CallEnum() int { return coreEnum(5) }\n",
			},
			wantSub: "[gobra-precond]",
		},
		{
			name:     "unrecorded_gobra_boundary_call",
			manifest: `{"schema_version":1,"targets":[{"id":"core","pkg":"example.com/msneg","shard":"core","module":"example.com/msneg","files":["core.go"],"entrypoints":[]}]}`,
			files: map[string]string{
				"core.go": "package msneg\nfunc coreInternal(x int) int { return x }\n",
				"wrap.go": "package msneg\nfunc CallHidden(x int) int { return coreInternal(x) }\n",
			},
			wantSub: "[unrecorded-gobra-call]",
		},
	}
}

func TestMemSafeNegativeMutations(t *testing.T) {
	t.Parallel()
	ctx := context.Background()
	cases := append(corePanicMutationCases(), gobraBoundaryMutationCases()...)
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			root := makeMemSafeRepo(t, tc.manifest, tc.files)
			err := CheckMemSafe(ctx, root)
			if err == nil {
				t.Fatalf("case %s unexpectedly passed CheckMemSafe", tc.name)
			}
			if !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("case %s err = %v, want substring %q", tc.name, err, tc.wantSub)
			}
		})
	}
}
