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
			err := checkDeclassify(context.Background(), dir, nil)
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
	if err := checkDeclassify(context.Background(), dir, nil); err != nil {
		t.Fatalf("expected valid fixture to pass, got: %v", err)
	}
}

func buildFullDeclassifyBindingFixture(t *testing.T, skip *declassifyBinding) string {
	t.Helper()
	dir := t.TempDir()
	leanPath := filepath.Join(testRepoRoot(t), filepath.FromSlash(probabilisticCTRelPath))
	rawLean, err := os.ReadFile(leanPath)
	if err != nil {
		t.Fatalf("read %s: %v", leanPath, err)
	}
	writeFixtureFile(t, dir, probabilisticCTRelPath, string(rawLean))

	byPkg := groupBindingsByPkg(skip)
	for relPkg, bs := range byPkg {
		writeFixtureFile(t, dir, relPkg+"/fixture.go", renderDeclassifyFixturePkg(filepath.Base(relPkg), bs))
	}
	return dir
}

func groupBindingsByPkg(skip *declassifyBinding) map[string][]declassifyBinding {
	byPkg := map[string][]declassifyBinding{}
	for b := range expectedDeclassifyBindings {
		if skip != nil && b == *skip {
			continue
		}
		byPkg[b.relPkg] = append(byPkg[b.relPkg], b)
	}
	return byPkg
}

func renderDeclassifyFixturePkg(pkgName string, bs []declassifyBinding) string {
	var sb strings.Builder
	sb.WriteString("package " + pkgName + "\n\nimport \"gosuda.org/pqc/internal/subtleext\"\n\n")
	byFunc := map[string][]string{}
	recvTypes := map[string]bool{}
	for _, b := range bs {
		byFunc[b.funcName] = append(byFunc[b.funcName], b.theorem)
		if rt, _, ok := splitPtrMethodName(b.funcName); ok {
			recvTypes[rt] = true
		}
	}
	for rt := range recvTypes {
		sb.WriteString("type " + rt + " struct{}\n")
	}
	for fn, thms := range byFunc {
		writeDeclassifyFixtureFunc(&sb, fn, thms)
	}
	return sb.String()
}

func splitPtrMethodName(fn string) (recvType, method string, ok bool) {
	if !strings.HasPrefix(fn, "(*") {
		return "", "", false
	}
	end := strings.Index(fn, ").")
	if end < 0 {
		return "", "", false
	}
	return fn[2:end], fn[end+2:], true
}

func writeDeclassifyFixtureFunc(sb *strings.Builder, fn string, thms []string) {
	if rt, mname, ok := splitPtrMethodName(fn); ok {
		sb.WriteString("func (x *" + rt + ") " + mname + "(v bool) {\n")
	} else {
		sb.WriteString("func " + fn + "(v bool) {\n")
	}
	for _, thm := range thms {
		sb.WriteString("\t_ = subtleext.DeclassifyBool(v, \"ok\") // pqc:declassify=" + thm + "\n")
	}
	sb.WriteString("}\n")
}

func TestDeclassifyBindingEnforcement(t *testing.T) {
	t.Parallel()
	ctx := context.Background()

	// Baseline: all approved bindings in expected functions must pass public CheckDeclassify.
	baseDir := buildFullDeclassifyBindingFixture(t, nil)
	if err := CheckDeclassify(ctx, baseDir); err != nil {
		t.Fatalf("CheckDeclassify failed on valid %d-binding fixture: %v", len(expectedDeclassifyBindings), err)
	}

	cases := []struct {
		name      string
		extraPath string
		extraSrc  string
		drop      *declassifyBinding
		wantSub   string
	}{
		{
			name:      "moved_callsite_to_unapproved_function_rejected",
			extraPath: "kem/hqc/rogue.go",
			extraSrc: `package hqc
import "gosuda.org/pqc/internal/subtleext"
func rogueUnverifiedFunc(v bool) bool {
	return subtleext.DeclassifyBool(v, "moved") // pqc:declassify=hqc_uniform_rejection_independent
}
`,
			wantSub: "not in approved binding table",
		},
		{
			name:      "wrong_theorem_for_approved_function_rejected",
			extraPath: "sign/mldsa/wrong.go",
			extraSrc: `package mldsa
import "gosuda.org/pqc/internal/subtleext"
func (x *signScratch) finishAttempt(v bool) bool {
	return subtleext.DeclassifyBool(v, "wrong") // pqc:declassify=mldsa_z_rejection_independent
}
`,
			wantSub: "not in approved binding table",
		},
		{
			name:      "duplicate_callsite_in_approved_function_rejected",
			extraPath: "kem/hqc/extra.go",
			extraSrc: `package hqc
import "gosuda.org/pqc/internal/subtleext"
func sampleUniformIndex24(v bool) bool {
	return subtleext.DeclassifyBool(v, "dup") // pqc:declassify=hqc_uniform_rejection_independent
}
`,
			wantSub: "got 2, want 1",
		},
		{
			name: "missing_approved_binding_rejected",
			drop: &declassifyBinding{
				relPkg:   "kem/mceliece",
				funcName: "readSortedPerm",
				theorem:  "mceliece_keygen_singular_retry_independent",
			},
			wantSub: "got 0, want 1",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			dir := buildFullDeclassifyBindingFixture(t, tc.drop)
			if tc.extraPath != "" {
				writeFixtureFile(t, dir, tc.extraPath, tc.extraSrc)
			}
			err := CheckDeclassify(ctx, dir)
			if err == nil || !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("CheckDeclassify err = %v, want substring %q", err, tc.wantSub)
			}
		})
	}
}
