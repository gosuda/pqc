package audit

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func testRepoRoot(t *testing.T) string {
	t.Helper()
	return filepath.Join("..", "..", "..")
}

func readRealCIYAML(t *testing.T, repoRoot string) string {
	t.Helper()
	raw, err := os.ReadFile(filepath.Join(repoRoot, ".github", "workflows", "ci.yml"))
	if err != nil {
		t.Fatalf("read .github/workflows/ci.yml: %v", err)
	}
	return string(raw)
}

func findStepIDLine(t *testing.T, lines []string, stepID string) int {
	t.Helper()
	idNeedle := "id: " + stepID
	dashIDNeedle := "- id: " + stepID
	for i, line := range lines {
		if trimmed := strings.TrimSpace(line); trimmed == idNeedle || trimmed == dashIDNeedle {
			return i
		}
	}
	t.Fatalf("step id %q not found in ci.yml", stepID)
	return -1
}

func findYAMLStepRange(t *testing.T, lines []string, stepID string) (int, int) {
	t.Helper()
	idIdx := findStepIDLine(t, lines, stepID)
	start := idIdx
	for start > 0 && !isYAMLSeqLine(strings.TrimSpace(lines[start])) {
		start--
	}
	dashIndent := leadingSpaces(lines[start])
	end := idIdx + 1
	for end < len(lines) {
		trimmed := strings.TrimSpace(lines[end])
		if trimmed != "" && trimmed[0] != '#' && leadingSpaces(lines[end]) <= dashIndent {
			break
		}
		end++
	}
	return start, end
}

type stepReplacement struct {
	stepID      string
	old         string
	replacement string
}

func replaceInYAMLStep(t *testing.T, ciYAML string, edit stepReplacement) string {
	t.Helper()
	lines := strings.Split(strings.ReplaceAll(ciYAML, "\r\n", "\n"), "\n")
	start, end := findYAMLStepRange(t, lines, edit.stepID)
	block := strings.Join(lines[start:end], "\n")
	if n := strings.Count(block, edit.old); n != 1 {
		t.Fatalf("expected exactly 1 occurrence of %q in step %q, found %d", edit.old, edit.stepID, n)
	}
	mutatedBlock := strings.Replace(block, edit.old, edit.replacement, 1)
	out := make([]string, 0, len(lines))
	out = append(out, lines[:start]...)
	out = append(out, strings.Split(mutatedBlock, "\n")...)
	out = append(out, lines[end:]...)
	return strings.Join(out, "\n")
}

func removeYAMLStepByID(t *testing.T, ciYAML, stepID string) string {
	t.Helper()
	lines := strings.Split(strings.ReplaceAll(ciYAML, "\r\n", "\n"), "\n")
	start, end := findYAMLStepRange(t, lines, stepID)
	kept := make([]string, 0, len(lines)-(end-start))
	kept = append(kept, lines[:start]...)
	kept = append(kept, lines[end:]...)
	return strings.Join(kept, "\n")
}

func TestCICacheRealRepo(t *testing.T) {
	t.Parallel()
	ctx := context.Background()
	if err := CheckCICache(ctx, testRepoRoot(t)); err != nil {
		t.Fatalf("CheckCICache failed on real repository: %v", err)
	}
}

func TestCICacheNegativeMutations(t *testing.T) {
	t.Parallel()
	root := testRepoRoot(t)
	origYAML := readRealCIYAML(t, root)

	cases := []struct {
		name         string
		mutate       func(t *testing.T, yaml string) string
		wantContains []string
	}{
		{
			name: "remove_pqctv_verified_pkg_dir",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-pqctv-proofs", ", 'internal/subtleext/**'", ""})
			},
			wantContains: []string{"cache-pqctv-proofs", "internal/subtleext/"},
		},
		{
			name: "remove_pqctv_smt_asm_pkg_dir",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-pqctv-proofs", ", 'aead/aegis256/**'", ""})
			},
			wantContains: []string{"cache-pqctv-proofs", "aead/aegis256/"},
		},
		{
			name: "remove_pqctv_smt2_glob",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-pqctv-proofs", ", 'spec/generated/*.smt2'", ""})
			},
			wantContains: []string{"cache-pqctv-proofs", "spec/generated/"},
		},
		{
			name: "remove_gobra_stateful_lean_exporter",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-gobra-stateful-proofs", ", 'spec/lean4/Spec/ExportBitopsRoot.lean'", ""})
			},
			wantContains: []string{"cache-gobra-stateful-proofs", "spec/lean4/Spec/ExportBitopsRoot.lean"},
		},
		{
			name: "remove_gobra_stateful_kem_dir",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-gobra-stateful-proofs", ", 'kem/sntrup/**'", ""})
			},
			wantContains: []string{"cache-gobra-stateful-proofs", "kem/sntrup/"},
		},
		{
			name: "remove_gobra_cascade_exp_sign_dir",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-gobra-cascade-exp-proofs", ", 'sign/exp/**'", ""})
			},
			wantContains: []string{"cache-gobra-cascade-exp-proofs", "sign/exp/"},
		},
		{
			name: "remove_cryptoline_simd_contracts",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-cryptoline-proofs", ", 'spec/generated/simd_contracts.json'", ""})
			},
			wantContains: []string{"cache-cryptoline-proofs", "spec/generated/simd_contracts.json"},
		},
		{
			name: "remove_binsec_conservative_target_pkg_dir",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-binsec-conservative-proofs", ", 'kem/sntrup/**'", ""})
			},
			wantContains: []string{"cache-binsec-conservative-proofs", "kem/sntrup/"},
		},
		{
			name: "remove_binsec_exp_target_pkg_dir",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-binsec-exp-proofs", ", 'sign/exp/mayo/**'", ""})
			},
			wantContains: []string{"cache-binsec-exp-proofs", "sign/exp/mayo/"},
		},
		{
			name: "remove_proverif_generated_go",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-proverif-proofs", ", 'cascade/protocol_gen.go'", ""})
			},
			wantContains: []string{"cache-proverif-proofs", "cascade/protocol_gen.go"},
		},
		{
			name: "remove_proverif_authbox_domains_gen",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-proverif-proofs", ", 'authbox/domains_gen.go'", ""})
			},
			wantContains: []string{"cache-proverif-proofs", "authbox/domains_gen.go"},
		},
		{
			name: "remove_proverif_go_mod",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-proverif-proofs", ", 'go.mod'", ""})
			},
			wantContains: []string{"cache-proverif-proofs", "go.mod"},
		},
		{
			name: "remove_proverif_go2pv_cmd",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-proverif-proofs", ", 'tools/ctaudit/cmd/go2pv/**'", ""})
			},
			wantContains: []string{"cache-proverif-proofs", "tools/ctaudit/cmd/go2pv/"},
		},
		{
			name: "remove_proverif_go2pv_internal",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-proverif-proofs", ", 'tools/ctaudit/internal/go2pv/**'", ""})
			},
			wantContains: []string{"cache-proverif-proofs", "tools/ctaudit/internal/go2pv/"},
		},
		{
			name: "remove_proverif_ssagraph_internal",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-proverif-proofs", ", 'tools/ctaudit/internal/ssagraph/**'", ""})
			},
			wantContains: []string{"cache-proverif-proofs", "tools/ctaudit/internal/ssagraph/"},
		},
		{
			name: "remove_proverif_protocol_traces_script",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-proverif-proofs", ", 'scripts/check_protocol_traces.py'", ""})
			},
			wantContains: []string{"cache-proverif-proofs", "scripts/check_protocol_traces.py"},
		},
		{
			name: "remove_cryptoverif_traces_script",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-cryptoverif-proofs", ", 'scripts/check_cryptoverif_traces.py'", ""})
			},
			wantContains: []string{"cache-cryptoverif-proofs", "scripts/check_cryptoverif_traces.py"},
		},
		{
			name: "remove_cryptoverif_ssa_schedule",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-cryptoverif-proofs", ", 'verify/proverif/generated/ssa-schedule.json'", ""})
			},
			wantContains: []string{"cache-cryptoverif-proofs", "verify/proverif/generated/ssa-schedule.json"},
		},
		{
			name: "remove_cryptoverif_deviations",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-cryptoverif-proofs", ", 'verify/deviations.json'", ""})
			},
			wantContains: []string{"cache-cryptoverif-proofs", "verify/deviations.json"},
		},
		{
			name: "remove_binsec_core_test_only_kemtest_import",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-binsec-core-proofs", ", 'internal/kemtest/**'", ""})
			},
			wantContains: []string{"cache-binsec-core-proofs", "internal/kemtest/"},
		},
		{
			name: "remove_binsec_conservative_test_only_kemtest_import",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-binsec-conservative-proofs", ", 'internal/kemtest/**'", ""})
			},
			wantContains: []string{"cache-binsec-conservative-proofs", "internal/kemtest/"},
		},
		{
			name: "remove_binsec_exp_test_only_sigtest_import",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-binsec-exp-proofs", ", 'sign/exp/internal/sigtest/**'", ""})
			},
			wantContains: []string{"cache-binsec-exp-proofs", "sign/exp/internal/sigtest/"},
		},
		{
			name: "remove_cryptoverif_query_inventory",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-cryptoverif-proofs", ", 'scripts/cv_inventory.py'", ""})
			},
			wantContains: []string{"cache-cryptoverif-proofs", "scripts/cv_inventory.py"},
		},
		{
			name: "remove_cryptoverif_comment_parser",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-cryptoverif-proofs", ", 'scripts/cv_syntax.py'", ""})
			},
			wantContains: []string{"cache-cryptoverif-proofs", "scripts/cv_syntax.py"},
		},
		{
			name: "remove_cryptoverif_generated_go",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-cryptoverif-proofs", ", 'cascade/protocol_gen.go'", ""})
			},
			wantContains: []string{"cache-cryptoverif-proofs", "cascade/protocol_gen.go"},
		},
		{
			name: "remove_cryptoverif_dir",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-cryptoverif-proofs", ", 'verify/cryptoverif/**'", ""})
			},
			wantContains: []string{"cache-cryptoverif-proofs", "verify/cryptoverif/"},
		},
		{
			name: "remove_lean4_ci_script",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-lean4-specs-build", ", 'scripts/lean4_ci.sh'", ""})
			},
			wantContains: []string{"cache-lean4-specs-build", "scripts/lean4_ci.sh"},
		},
		{
			name: "remove_lean4_nonvacuity_script",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-lean4-refinement-build", ", 'scripts/check_lean_nonvacuity.py'", ""})
			},
			wantContains: []string{"cache-lean4-refinement-build", "scripts/check_lean_nonvacuity.py"},
		},
		{
			name: "remove_pqctv_transitive_prehash_pkg_dir",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-pqctv-proofs", ", 'internal/prehash/**'", ""})
			},
			wantContains: []string{"cache-pqctv-proofs", "internal/prehash/"},
		},
		{
			name: "remove_gobra_core_go_sum",
			mutate: func(t *testing.T, y string) string {
				return replaceInYAMLStep(t, y, stepReplacement{"cache-gobra-core-proofs", ", 'go.sum'", ""})
			},
			wantContains: []string{"cache-gobra-core-proofs", "go.sum"},
		},
		{
			name: "add_unknown_formal_cache_step",
			mutate: func(_ *testing.T, y string) string {
				return y + `
  formal-mystery:
    steps:
      - id: cache-mystery-proofs
        uses: actions/cache@v4
        with:
          key: mystery-${{ hashFiles('Makefile') }}
`
			},
			wantContains: []string{"unrecognized formal cache step", "cache-mystery-proofs"},
		},
		{
			name: "bump_gobra_image_without_updating_cache_key",
			mutate: func(t *testing.T, y string) string {
				const oldPin = "GOBRA_IMAGE: ghcr.io/viperproject/gobra@sha256:5e96431b06c2e6209aa767df9153bb4cf8b2620598598f1d7d3f3a74c09c14f9"
				const newPin = "GOBRA_IMAGE: ghcr.io/viperproject/gobra@sha256:deadbeef06c2e6209aa767df9153bb4cf8b2620598598f1d7d3f3a74c09c14f9"
				if !strings.Contains(y, oldPin) {
					t.Fatalf("expected %q in ci.yml", oldPin)
				}
				return strings.Replace(y, oldPin, newPin, 1)
			},
			wantContains: []string{"cache-gobra-core-proofs", "GOBRA_IMAGE", "deadbeef"},
		},
		{
			name: "bump_binsec_image_without_updating_cache_key",
			mutate: func(t *testing.T, y string) string {
				const oldPin = "BINSEC_IMAGE: binsec/binsec@sha256:2a51e455f055874d71cbf030a778e8be19455876bcd57c1845c163fed6fc482f"
				const newPin = "BINSEC_IMAGE: binsec/binsec@sha256:cafebabef055874d71cbf030a778e8be19455876bcd57c1845c163fed6fc482f"
				if !strings.Contains(y, oldPin) {
					t.Fatalf("expected %q in ci.yml", oldPin)
				}
				return strings.Replace(y, oldPin, newPin, 1)
			},
			wantContains: []string{"cache-binsec-core-proofs", "BINSEC_IMAGE", "cafebabe"},
		},
		{
			name: "bump_cryptoline_commit_without_updating_cache_key",
			mutate: func(t *testing.T, y string) string {
				const oldPin = "CRYPTOLINE_COMMIT: 4e56a0bdb1933838533d333fedc48a45d22d8455"
				const newPin = "CRYPTOLINE_COMMIT: feedfaceb1933838533d333fedc48a45d22d8455"
				if !strings.Contains(y, oldPin) {
					t.Fatalf("expected %q in ci.yml", oldPin)
				}
				return strings.Replace(y, oldPin, newPin, 1)
			},
			wantContains: []string{"cache-cryptoline-proofs", "CRYPTOLINE_COMMIT", "feedface"},
		},
		{
			name: "remove_entire_proverif_cache_step",
			mutate: func(t *testing.T, y string) string {
				return removeYAMLStepByID(t, y, "cache-proverif-proofs")
			},
			wantContains: []string{"missing required formal cache step", "cache-proverif-proofs"},
		},
		{
			name: "remove_entire_cryptoverif_cache_step",
			mutate: func(t *testing.T, y string) string {
				return removeYAMLStepByID(t, y, "cache-cryptoverif-proofs")
			},
			wantContains: []string{"missing required formal cache step", "cache-cryptoverif-proofs"},
		},
		{
			name: "remove_entire_gobra_core_cache_step",
			mutate: func(t *testing.T, y string) string {
				return removeYAMLStepByID(t, y, "cache-gobra-core-proofs")
			},
			wantContains: []string{"missing required formal cache step", "cache-gobra-core-proofs"},
		},
		{
			name: "remove_entire_lean4_cache_steps",
			mutate: func(t *testing.T, y string) string {
				y = removeYAMLStepByID(t, y, "cache-lean4-specs-build")
				return removeYAMLStepByID(t, y, "cache-lean4-refinement-build")
			},
			wantContains: []string{"missing required formal cache step", "cache-lean4-*"},
		},
		{
			name: "remove_entire_binsec_exp_cache_step",
			mutate: func(t *testing.T, y string) string {
				return removeYAMLStepByID(t, y, "cache-binsec-exp-proofs")
			},
			wantContains: []string{"missing required formal cache step", "cache-binsec-exp-proofs"},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			mutated := tc.mutate(t, origYAML)
			err := checkCICacheWithYAML(root, mutated)
			if err == nil {
				t.Fatalf("mutation %s unexpectedly passed checkCICacheWithYAML", tc.name)
			}
			msg := err.Error()
			for _, want := range tc.wantContains {
				if !strings.Contains(msg, want) {
					t.Errorf("mutation %s error %q missing expected substring %q", tc.name, msg, want)
				}
			}
		})
	}
}

func TestCICacheGlobMatcher(t *testing.T) {
	t.Parallel()
	cases := []struct {
		pattern string
		path    string
		want    bool
	}{
		{"Makefile", "Makefile", true},
		{"Makefile", "sub/Makefile", false},
		{"*.go", "doc.go", true},
		{"*.go", "internal/kernels/mvp.go", false},
		{"dir/*.ext", "dir/a.ext", true},
		{"dir/*.ext", "dir/sub/a.ext", false},
		{"dir/**", "dir/a.go", true},
		{"dir/**", "dir/a/b/c.go", true},
		{"dir/**", "dir", false},
		{"dir/**", "dir2/a.go", false},
		{"verify/pqctv*.yml", "verify/pqctv.yml", true},
		{"verify/pqctv*.yml", "verify/pqctv_root_bitops.yml", true},
		{"verify/pqctv*.yml", "verify/sub/pqctv.yml", false},
		{"spec/lean4/Spec/**/*.lean", "spec/lean4/Spec/MLKEM.lean", true},
		{"spec/lean4/Spec/**/*.lean", "spec/lean4/Spec/Sub/Foo.lean", true},
		{"spec/lean4/Spec/**/*.lean", "spec/lean4/Spec/Sub/Foo.txt", false},
		{"**/go.mod", "go.mod", true},
		{"**/go.mod", "tools/ctaudit/go.mod", true},
		{"a/?.go", "a/x.go", true},
		{"a/?.go", "a/xy.go", false},
		{"./Makefile", "Makefile", true},
		{"", "Makefile", false},
		{"Makefile", "", false},
	}
	for _, tc := range cases {
		if got := matchHashFilesGlob(tc.pattern, tc.path); got != tc.want {
			t.Errorf("matchHashFilesGlob(%q, %q) = %v, want %v", tc.pattern, tc.path, got, tc.want)
		}
	}
	if hashFilesCallMatches([]string{"dir/**", "!dir/secret.go"}, "dir/secret.go") {
		t.Fatal("negation pattern !dir/secret.go should exclude dir/secret.go")
	}
	if !hashFilesCallMatches([]string{"dir/**", "!dir/secret.go"}, "dir/public.go") {
		t.Fatal("negation pattern !dir/secret.go should still match dir/public.go")
	}
}

func TestCICacheParserFeatures(t *testing.T) {
	t.Parallel()
	yamlDoc := `
jobs:
  multi:
    steps:
      - name: Script containing misleading text
        run: |
          id: cache-fake-proofs
          uses: actions/cache@v4
          key: ${{ hashFiles('nope') }}
      - id: cache-pqctv-proofs
        uses: actions/cache@v4
        with:
          path: ~/.cache/test
          key: >-
            prefix-${{ hashFiles('Makefile', 'go.work') }}-${{ hashFiles("go.mod") }}
          restore-keys: |
            prefix-${{ hashFiles('ignored.txt') }}
`
	steps, err := parseFormalCacheSteps(yamlDoc)
	if err != nil {
		t.Fatalf("parseFormalCacheSteps unexpected error: %v", err)
	}
	if _, fake := steps["cache-fake-proofs"]; fake {
		t.Fatal("parser erroneously extracted step from inside run: | block")
	}
	step, ok := steps["cache-pqctv-proofs"]
	if !ok || len(step.HashFilesCalls) != 2 {
		t.Fatalf("expected cache-pqctv-proofs with 2 hashFiles calls, got ok=%v calls=%v", ok, step.HashFilesCalls)
	}
	for _, wantFile := range []string{"Makefile", "go.work", "go.mod"} {
		if !stepMatchesFile(step, wantFile) {
			t.Errorf("expected step to match %q", wantFile)
		}
	}
	if stepMatchesFile(step, "ignored.txt") {
		t.Error("restore-keys hashFiles leaked into key globs")
	}
}

func TestCICacheParserErrors(t *testing.T) {
	t.Parallel()
	badKeys := []string{
		"prefix-${{ hashFiles() }}",
		"prefix-${{ hashFiles('Makefile',) }}",
		"prefix-${{ hashFiles('Makefile' }}",
		"prefix-${{ hashFiles(Makefile) }}",
		"prefix-${{ hashFiles('') }}",
	}
	for _, bad := range badKeys {
		if _, err := extractHashFilesCalls(bad); err == nil {
			t.Errorf("extractHashFilesCalls(%q) unexpectedly succeeded", bad)
		}
	}
}

func TestCICacheEnvExprFallbackAccepted(t *testing.T) {
	t.Parallel()
	root := testRepoRoot(t)
	mutated := replaceInYAMLStep(t, readRealCIYAML(t, root), stepReplacement{
		"cache-cryptoline-proofs",
		"cryptoline-proofs-4e56a0bd-",
		"cryptoline-proofs-${{ env.CRYPTOLINE_COMMIT }}-",
	})
	if err := checkCICacheWithYAML(root, mutated); err != nil {
		t.Fatalf("cache key referencing ${{ env.CRYPTOLINE_COMMIT }} unexpectedly failed: %v", err)
	}
}

func TestCICacheShardedBinsec(t *testing.T) {
	t.Parallel()
	root := testRepoRoot(t)
	origYAML := readRealCIYAML(t, root)
	if err := checkCICacheWithYAML(root, origYAML); err != nil {
		t.Fatalf("real sharded binsec layout failed: %v", err)
	}
	missingExpShard := removeYAMLStepByID(t, origYAML, "cache-binsec-exp-proofs")
	if err := checkCICacheWithYAML(root, missingExpShard); err == nil || !strings.Contains(err.Error(), "cache-binsec-exp-proofs") {
		t.Fatalf("missing sharded binsec exp step err = %v, want cache-binsec-exp-proofs error", err)
	}
	missingHQC := replaceInYAMLStep(t, origYAML, stepReplacement{"cache-binsec-conservative-proofs", ", 'kem/hqc/**'", ""})
	if err := checkCICacheWithYAML(root, missingHQC); err == nil || !strings.Contains(err.Error(), "kem/hqc/") {
		t.Fatalf("missing hqc in sharded binsec err = %v, want kem/hqc/ error", err)
	}

	shardTxt := "# comment\npurego|./kem/sntrup|scalar|gosuda.org/pqc/internal/kernels.SNTRUPFqReduce64_4591|S\npurego|./sign/exp/mayo|ptr|gosuda.org/pqc/sign/exp/mayo.binsecMayoGF16Arith|S:1,S:1\n"
	gotPkgs := extractBinsecShardTxtPackages(shardTxt)
	wantPkgs := []string{"internal/kernels", "kem/sntrup", "sign/exp/mayo"}
	if strings.Join(gotPkgs, ",") != strings.Join(wantPkgs, ",") {
		t.Fatalf("extractBinsecShardTxtPackages = %v, want %v", gotPkgs, wantPkgs)
	}
}

func TestCICacheShardedLean4(t *testing.T) {
	t.Parallel()
	root := testRepoRoot(t)
	origYAML := readRealCIYAML(t, root)
	if err := checkCICacheWithYAML(root, origYAML); err != nil {
		t.Fatalf("real sharded lean4 layout failed: %v", err)
	}
	cases := []struct {
		name  string
		yaml  string
		wants []string
	}{
		{
			name:  "missing_go2lean_in_refinement_shard",
			yaml:  replaceInYAMLStep(t, origYAML, stepReplacement{"cache-lean4-refinement-build", ", 'tools/go2lean/**'", ""}),
			wants: []string{"tools/go2lean/"},
		},
		{
			name:  "missing_gomodel_in_specs_shard",
			yaml:  replaceInYAMLStep(t, origYAML, stepReplacement{"cache-lean4-specs-build", ", 'spec/lean4/Spec/GoModel/**'", ""}),
			wants: []string{"cache-lean4-specs-build", "spec/lean4/Spec/GoModel/"},
		},
		{
			name:  "refinement_shard_missing_non_refinement_specs",
			yaml:  replaceInYAMLStep(t, origYAML, stepReplacement{"cache-lean4-refinement-build", "'spec/lean4/Spec/**'", "'spec/lean4/Spec/Refinement/**'"}),
			wants: []string{"cache-lean4-refinement-build", "spec/lean4/Spec/"},
		},
		{
			name:  "missing_specs_shard_step",
			yaml:  removeYAMLStepByID(t, origYAML, "cache-lean4-specs-build"),
			wants: []string{"missing required formal cache step", "cache-lean4-specs-build"},
		},
		{
			name:  "missing_refinement_shard_step",
			yaml:  removeYAMLStepByID(t, origYAML, "cache-lean4-refinement-build"),
			wants: []string{"missing required formal cache step", "cache-lean4-refinement-build"},
		},
	}
	for _, tc := range cases {
		err := checkCICacheWithYAML(root, tc.yaml)
		if err == nil {
			t.Fatalf("%s unexpectedly passed", tc.name)
		}
		for _, want := range tc.wants {
			if !strings.Contains(err.Error(), want) {
				t.Errorf("%s err = %q, want substring %q", tc.name, err.Error(), want)
			}
		}
	}
}

func TestCICacheMissingWorkflowFileAndCanceledContext(t *testing.T) {
	t.Parallel()
	ctx := context.Background()
	if err := CheckCICache(ctx, t.TempDir()); err == nil {
		t.Fatal("CheckCICache on empty TempDir unexpectedly succeeded")
	}
	canceled, cancel := context.WithCancel(ctx)
	cancel()
	if err := CheckCICache(canceled, testRepoRoot(t)); err == nil {
		t.Fatal("CheckCICache with canceled context unexpectedly succeeded")
	}
}
