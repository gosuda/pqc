package audit

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestDeclassifyRealRepo(t *testing.T) {
	t.Parallel()
	ctx := context.Background()
	if err := CheckDeclassify(ctx, testRepoRoot(t)); err != nil {
		t.Fatalf("CheckDeclassify failed on real repository: %v", err)
	}
}

func writeFixtureFile(t *testing.T, root, rel, content string) {
	t.Helper()
	full := filepath.Join(root, filepath.FromSlash(rel))
	if err := os.MkdirAll(filepath.Dir(full), 0o750); err != nil {
		t.Fatalf("mkdir %s: %v", rel, err)
	}
	if err := os.WriteFile(full, []byte(content), 0o600); err != nil {
		t.Fatalf("write %s: %v", rel, err)
	}
}

const validLeanFixture = `namespace Spec.ProbabilisticCT

theorem demo_thm : True := trivial

#print axioms demo_thm

end Spec.ProbabilisticCT
`

func TestDeclassifyNegativeFixtures(t *testing.T) {
	t.Parallel()

	cases := []struct {
		name         string
		leanSrc      string
		goSrc        string
		wantContains string
	}{
		{
			name:    "unannotated_callsite",
			leanSrc: validLeanFixture,
			goSrc: `package sample
import "gosuda.org/pqc/internal/subtleext"
func f(v bool) bool {
	return subtleext.DeclassifyBool(v, "reason")
}
`,
			wantContains: "missing // pqc:declassify=<theorem>",
		},
		{
			name:    "unannotated_bare_callsite",
			leanSrc: validLeanFixture,
			goSrc: `package subtleext
func g(v bool) bool {
	return DeclassifyBool(v, "bare")
}
`,
			wantContains: "missing // pqc:declassify=<theorem>",
		},
		{
			name:    "unknown_theorem",
			leanSrc: validLeanFixture,
			goSrc: `package sample
import "gosuda.org/pqc/internal/subtleext"
func f(v bool) bool {
	return subtleext.DeclassifyBool(v, "reason") // pqc:declassify=nonexistent_theorem
}
`,
			wantContains: `unknown theorem "nonexistent_theorem"`,
		},
		{
			name:    "private_theorem_rejected",
			leanSrc: "namespace Spec.ProbabilisticCT\nprivate theorem secret_helper : True := trivial\ntheorem demo_thm : True := trivial\n#print axioms demo_thm\nend Spec.ProbabilisticCT\n",
			goSrc: `package sample
import "gosuda.org/pqc/internal/subtleext"
func f(v bool) bool {
	return subtleext.DeclassifyBool(v, "reason") // pqc:declassify=secret_helper
}
`,
			wantContains: `unknown theorem "secret_helper"`,
		},
		{
			name:    "missing_print_axioms_in_lean",
			leanSrc: "namespace Spec.ProbabilisticCT\ntheorem demo_thm : True := trivial\nend Spec.ProbabilisticCT\n",
			goSrc: `package sample
import "gosuda.org/pqc/internal/subtleext"
func f(v bool) bool {
	return subtleext.DeclassifyBool(v, "reason") // pqc:declassify=demo_thm
}
`,
			wantContains: "missing #print axioms: demo_thm",
		},
		{
			name:    "commented_out_print_axioms_rejected",
			leanSrc: "namespace Spec.ProbabilisticCT\ntheorem demo_thm : True := trivial\n-- #print axioms demo_thm\nend Spec.ProbabilisticCT\n",
			goSrc: `package sample
import "gosuda.org/pqc/internal/subtleext"
func f(v bool) bool {
	return subtleext.DeclassifyBool(v, "reason") // pqc:declassify=demo_thm
}
`,
			wantContains: "missing #print axioms: demo_thm",
		},
		{
			name:    "sorry_in_lean_rejected",
			leanSrc: "namespace Spec.ProbabilisticCT\ntheorem demo_thm : True := by sorry\n#print axioms demo_thm\nend Spec.ProbabilisticCT\n",
			goSrc: `package sample
import "gosuda.org/pqc/internal/subtleext"
func f(v bool) bool {
	return subtleext.DeclassifyBool(v, "reason") // pqc:declassify=demo_thm
}
`,
			wantContains: `forbidden token "sorry"`,
		},
		{
			name:    "admit_in_lean_rejected",
			leanSrc: "namespace Spec.ProbabilisticCT\ntheorem demo_thm : True := by admit\n#print axioms demo_thm\nend Spec.ProbabilisticCT\n",
			goSrc: `package sample
import "gosuda.org/pqc/internal/subtleext"
func f(v bool) bool {
	return subtleext.DeclassifyBool(v, "reason") // pqc:declassify=demo_thm
}
`,
			wantContains: `forbidden token "admit"`,
		},
		{
			name:    "partial_in_lean_rejected",
			leanSrc: "namespace Spec.ProbabilisticCT\npartial def loop (n : Nat) : Nat := loop n\ntheorem demo_thm : True := trivial\n#print axioms demo_thm\nend Spec.ProbabilisticCT\n",
			goSrc: `package sample
import "gosuda.org/pqc/internal/subtleext"
func f(v bool) bool {
	return subtleext.DeclassifyBool(v, "reason") // pqc:declassify=demo_thm
}
`,
			wantContains: `forbidden token "partial"`,
		},
		{
			name:    "string_comment_marker_does_not_hide_sorry",
			leanSrc: "namespace Spec.ProbabilisticCT\ndef s : String := \"--\" ++ \"/-\"\ntheorem demo_thm : True := by sorry\n#print axioms demo_thm\nend Spec.ProbabilisticCT\n",
			goSrc: `package sample
import "gosuda.org/pqc/internal/subtleext"
func f(v bool) bool {
	return subtleext.DeclassifyBool(v, "reason") // pqc:declassify=demo_thm
}
`,
			wantContains: `forbidden token "sorry"`,
		},
		{
			name:    "block_comment_tag_rejected",
			leanSrc: validLeanFixture,
			goSrc: `package sample
import "gosuda.org/pqc/internal/subtleext"
func f(v bool) bool {
	return subtleext.DeclassifyBool(v, "reason") /* pqc:declassify=demo_thm */
}
`,
			wantContains: "block comment cannot carry pqc:declassify annotation",
		},
		{
			name:    "function_value_aliasing_rejected",
			leanSrc: validLeanFixture,
			goSrc: `package sample
import "gosuda.org/pqc/internal/subtleext"
func f(v bool) bool {
	fn := subtleext.DeclassifyBool
	return fn(v, "reason")
}
`,
			wantContains: "non-call function value",
		},
		{
			name:    "shared_same_line_annotation_across_two_calls_rejected",
			leanSrc: validLeanFixture,
			goSrc: `package sample
import "gosuda.org/pqc/internal/subtleext"
func f(a, b bool) bool {
	return subtleext.DeclassifyBool(a, "r1") || subtleext.DeclassifyBool(b, "r2") // pqc:declassify=demo_thm
}
`,
			wantContains: "cannot be shared",
		},
		{
			name:    "shared_preceding_line_annotation_across_two_calls_rejected",
			leanSrc: validLeanFixture,
			goSrc: `package sample
import "gosuda.org/pqc/internal/subtleext"
func f(a, b bool) bool {
	// pqc:declassify=demo_thm
	return subtleext.DeclassifyBool(a, "r1") && subtleext.DeclassifyBool(b, "r2")
}
`,
			wantContains: "cannot be shared",
		},
		{
			name:    "trailing_comment_on_previous_statement_not_inherited",
			leanSrc: validLeanFixture,
			goSrc: `package sample
import "gosuda.org/pqc/internal/subtleext"
func f(a, b bool) bool {
	x := subtleext.DeclassifyBool(a, "r1") // pqc:declassify=demo_thm
	return x || subtleext.DeclassifyBool(b, "r2")
}
`,
			wantContains: "missing // pqc:declassify=<theorem>",
		},
		{
			name:    "orphaned_theorem_rejected",
			leanSrc: "namespace Spec.ProbabilisticCT\ntheorem demo_thm : True := trivial\ntheorem orphan_thm : True := trivial\n#print axioms demo_thm\n#print axioms orphan_thm\nend Spec.ProbabilisticCT\n",
			goSrc: `package sample
import "gosuda.org/pqc/internal/subtleext"
func f(v bool) bool {
	return subtleext.DeclassifyBool(v, "reason") // pqc:declassify=demo_thm
}
`,
			wantContains: "orphaned public theorem(s)",
		},
		{
			name:    "axiom_in_lean_rejected",
			leanSrc: "namespace Spec.ProbabilisticCT\naxiom bogus : True\ntheorem demo_thm : True := bogus\n#print axioms demo_thm\nend Spec.ProbabilisticCT\n",
			goSrc: `package sample
import "gosuda.org/pqc/internal/subtleext"
func f(v bool) bool {
	return subtleext.DeclassifyBool(v, "reason") // pqc:declassify=demo_thm
}
`,
			wantContains: "forbidden axiom declaration",
		},
		{
			name:    "zero_callsites_fails_closed",
			leanSrc: validLeanFixture,
			goSrc: `package sample
func f(v bool) bool { return v }
`,
			wantContains: "found 0 DeclassifyBool callsites",
		},
		{
			name:    "malformed_empty_annotation",
			leanSrc: validLeanFixture,
			goSrc: `package sample
import "gosuda.org/pqc/internal/subtleext"
func f(v bool) bool {
	return subtleext.DeclassifyBool(v, "reason") // pqc:declassify=
}
`,
			wantContains: "malformed pqc:declassify annotation",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			dir := t.TempDir()
			writeFixtureFile(t, dir, probabilisticCTRelPath, tc.leanSrc)
			writeFixtureFile(t, dir, "pkg/sample.go", tc.goSrc)
			err := CheckDeclassify(context.Background(), dir)
			if err == nil {
				t.Fatalf("expected CheckDeclassify failure containing %q, got nil", tc.wantContains)
			}
			if !strings.Contains(err.Error(), tc.wantContains) {
				t.Fatalf("expected error containing %q, got: %v", tc.wantContains, err)
			}
		})
	}
}

func TestDeclassifyValidPrecedingAndSameLineFixture(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	writeFixtureFile(t, dir, probabilisticCTRelPath, validLeanFixture)
	writeFixtureFile(t, dir, "internal/subtleext/subtleext_zeroize.go", `package subtleext
func DeclassifyBool(v bool, _ string) bool { return v }
`)
	writeFixtureFile(t, dir, "pkg/sample.go", `package sample
import "gosuda.org/pqc/internal/subtleext"
func f(a, b bool) bool {
	// pqc:declassify=demo_thm
	if subtleext.DeclassifyBool(a, "preceding") {
		return subtleext.DeclassifyBool(b, "same-line") // pqc:declassify=demo_thm
	}
	return false
}
`)
	if err := CheckDeclassify(context.Background(), dir); err != nil {
		t.Fatalf("expected valid fixture to pass, got: %v", err)
	}
}
