package audit_test

import (
	"context"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"gosuda.org/pqc/tools/ctaudit/audit"
)

func TestBinsecHarnessLiveRepo(t *testing.T) {
	t.Parallel()
	ctx := context.Background()
	root := filepath.Join("..", "..", "..")
	if err := audit.CheckBinsecHarnesses(ctx, root); err != nil {
		t.Fatalf("CheckBinsecHarnesses failed on live repo: %v", err)
	}
}

type binsecFixtureFile struct {
	rel     string
	content string
}

func writeBinsecFixture(t *testing.T, files []binsecFixtureFile) string {
	t.Helper()
	root := t.TempDir()
	for _, f := range files {
		full := filepath.Join(root, filepath.FromSlash(f.rel))
		if err := os.MkdirAll(filepath.Dir(full), 0o750); err != nil {
			t.Fatalf("mkdir %s: %v", full, err)
		}
		if err := os.WriteFile(full, []byte(f.content), 0o600); err != nil {
			t.Fatalf("write %s: %v", full, err)
		}
	}
	return root
}

func validBinsecFixtureFiles() []binsecFixtureFile {
	return []binsecFixtureFile{
		{rel: "go.mod", content: "module gosuda.org/pqc\n\ngo 1.27.0\n"},
		{
			rel: "internal/subtleext/subtleext.go",
			content: `package subtleext

func SelectMaskU32(x uint32) uint32 { return x }
`,
		},
		{
			rel: "pkg/core/core.go",
			content: `package core

func AddCT(a, b uint32) uint32 { return a ^ b }
`,
		},
		{
			rel: "pkg/core/binsec_harness_test.go",
			content: `package core

//go:noinline
func binsecCoreAdd(a, b uint32) uint32 {
	return AddCT(a, b)
}
`,
		},
		{
			rel: "pkg/cons/cons.go",
			content: `package cons

func MulCT(a, b uint32) uint32 { return a & b }
`,
		},
		{
			rel: "pkg/cons/binsec_harness_test.go",
			content: `package cons

//go:noinline
func binsecConsMul(a, b uint32) uint32 {
	return MulCT(a, b)
}
`,
		},
		{
			rel: "pkg/exp/exp.go",
			content: `package exp

type State struct{ Acc uint32 }

func (s *State) Mix(x uint32) { s.Acc ^= x }

func SubCT(a, b uint32) uint32 { return a - b }
`,
		},
		{
			rel: "pkg/exp/binsec_harness_test.go",
			content: `package exp

//go:noinline
func binsecExpSub(a, b uint32) uint32 {
	return SubCT(a, b)
}

//go:noinline
func binsecExpMixPtr(st *State, x *uint32) {
	st.Mix(*x)
}
`,
		},
		{
			rel:     "verify/binsec/shards/core.txt",
			content: "purego|./pkg/core|scalar|gosuda.org/pqc/pkg/core.binsecCoreAdd|S,S\n",
		},
		{
			rel:     "verify/binsec/shards/conservative.txt",
			content: "purego|./pkg/cons|scalar|gosuda.org/pqc/pkg/cons.binsecConsMul|S,S\n",
		},
		{
			rel: "verify/binsec/shards/exp.txt",
			content: "purego|./pkg/exp|scalar|gosuda.org/pqc/pkg/exp.binsecExpSub|S,S\n" +
				"purego|./pkg/exp|ptr|gosuda.org/pqc/pkg/exp.binsecExpMixPtr|S:4,S:4\n",
		},
	}
}

func replaceFixtureFile(files []binsecFixtureFile, rel, content string) []binsecFixtureFile {
	out := slices.Clone(files)
	for i := range out {
		if out[i].rel == rel {
			out[i].content = content
			return out
		}
	}
	return append(out, binsecFixtureFile{rel: rel, content: content})
}

func TestBinsecHarnessNegativeFixtures(t *testing.T) {
	t.Parallel()
	ctx := context.Background()

	// Sanity check: unmodified synthetic fixture must pass.
	goodRoot := writeBinsecFixture(t, validBinsecFixtureFiles())
	if err := audit.CheckBinsecHarnesses(ctx, goodRoot); err != nil {
		t.Fatalf("expected valid synthetic fixture to pass, got: %v", err)
	}

	cases := []struct {
		name      string
		rel       string
		content   string
		wantError string
	}{
		{
			name: "duplicated_logic_without_production_call",
			rel:  "pkg/core/binsec_harness_test.go",
			content: `package core

func localTestOnlyHelper(a, b uint32) uint32 { return a ^ b }

//go:noinline
func binsecCoreAdd(a, b uint32) uint32 {
	return localTestOnlyHelper(a, b)
}
`,
			wantError: "zero-duplication violation",
		},
		{
			name: "cross_package_import_only_without_local_production_call",
			rel:  "pkg/core/binsec_harness_test.go",
			content: `package core

import "gosuda.org/pqc/internal/subtleext"

//go:noinline
func binsecCoreAdd(a, b uint32) uint32 {
	return subtleext.SelectMaskU32(a ^ b)
}
`,
			wantError: "zero-duplication violation",
		},
		{
			name:      "arg_spec_arity_mismatch",
			rel:       "verify/binsec/shards/core.txt",
			content:   "purego|./pkg/core|scalar|gosuda.org/pqc/pkg/core.binsecCoreAdd|S,S,S\n",
			wantError: "declares 2 parameter(s)",
		},
		{
			name: "scalar_mode_rejects_pointer_param",
			rel:  "pkg/core/binsec_harness_test.go",
			content: `package core

//go:noinline
func binsecCoreAdd(a *uint32, b uint32) uint32 {
	return AddCT(*a, b)
}
`,
			wantError: `target_mode "scalar" requires non-pointer scalar parameters`,
		},
		{
			name: "ptr_mode_rejects_scalar_param",
			rel:  "pkg/exp/binsec_harness_test.go",
			content: `package exp

//go:noinline
func binsecExpSub(a, b uint32) uint32 {
	return SubCT(a, b)
}

//go:noinline
func binsecExpMixPtr(st *State, x uint32) {
	st.Mix(x)
}
`,
			wantError: `target_mode "ptr" requires pointer parameters`,
		},
		{
			name: "missing_go_noinline",
			rel:  "pkg/core/binsec_harness_test.go",
			content: `package core

func binsecCoreAdd(a, b uint32) uint32 {
	return AddCT(a, b)
}
`,
			wantError: "missing required //go:noinline",
		},
		{
			name: "unregistered_binsec_function",
			rel:  "pkg/core/binsec_harness_test.go",
			content: `package core

//go:noinline
func binsecCoreAdd(a, b uint32) uint32 {
	return AddCT(a, b)
}

//go:noinline
func binsecCoreExtra(a, b uint32) uint32 {
	return AddCT(a, b)
}
`,
			wantError: "unregistered binsec* harness",
		},
		{
			name: "stale_manifest_entry_missing_in_test",
			rel:  "verify/binsec/shards/core.txt",
			content: "purego|./pkg/core|scalar|gosuda.org/pqc/pkg/core.binsecCoreAdd|S,S\n" +
				"purego|./pkg/core|scalar|gosuda.org/pqc/pkg/core.binsecMissing|S,S\n",
			wantError: "not found in ./pkg/core/*_test.go",
		},
		{
			name: "excessive_wrapper_statement_count",
			rel:  "pkg/core/binsec_harness_test.go",
			content: `package core

//go:noinline
func binsecCoreAdd(a, b uint32) uint32 {
	x := AddCT(a, b)
	x ^= 1
	x ^= 2
	x ^= 3
	x ^= 4
	x ^= 5
	x ^= 6
	x ^= 7
	x ^= 8
	x ^= 9
	x ^= 10
	x ^= 11
	x ^= 12
	x ^= 13
	x ^= 14
	x ^= 15
	x ^= 16
	return x
}
`,
			wantError: "thin-wrapper limit exceeded",
		},
		{
			name: "duplicate_manifest_entry",
			rel:  "verify/binsec/shards/core.txt",
			content: "purego|./pkg/core|scalar|gosuda.org/pqc/pkg/core.binsecCoreAdd|S,S\n" +
				"purego|./pkg/core|scalar|gosuda.org/pqc/pkg/core.binsecCoreAdd|S,S\n",
			wantError: "duplicate entry",
		},
		{
			name:      "empty_shard_manifest",
			rel:       "verify/binsec/shards/exp.txt",
			content:   "# empty shard\n\n",
			wantError: "is empty",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			files := replaceFixtureFile(validBinsecFixtureFiles(), tc.rel, tc.content)
			root := writeBinsecFixture(t, files)
			err := audit.CheckBinsecHarnesses(ctx, root)
			if err == nil {
				t.Fatalf("expected error containing %q, got nil", tc.wantError)
			}
			if !strings.Contains(err.Error(), tc.wantError) {
				t.Fatalf("expected error containing %q, got %q", tc.wantError, err.Error())
			}
		})
	}
}

func TestBinsecHarnessDualBuildModeSameSymbolAllowed(t *testing.T) {
	t.Parallel()
	ctx := context.Background()
	files := replaceFixtureFile(
		validBinsecFixtureFiles(),
		"verify/binsec/shards/core.txt",
		"purego|./pkg/core|scalar|gosuda.org/pqc/pkg/core.binsecCoreAdd|S,S\n"+
			"default|./pkg/core|scalar|gosuda.org/pqc/pkg/core.binsecCoreAdd|S,S\n",
	)
	root := writeBinsecFixture(t, files)
	if err := audit.CheckBinsecHarnesses(ctx, root); err != nil {
		t.Fatalf("expected same harness symbol in purego and default modes to pass, got: %v", err)
	}
}
