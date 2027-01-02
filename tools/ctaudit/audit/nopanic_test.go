package audit

import (
	"context"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestCheckNoPanicLiveRepoAuditedInternalPkgs(t *testing.T) {
	t.Parallel()
	ctx := context.Background()
	root := testRepoRoot(t)
	if err := CheckNoPanic(ctx, root, []string{"./internal/ctxaead", "./internal/keccak"}); err != nil {
		t.Fatalf("CheckNoPanic failed on audited internal packages: %v", err)
	}
}

func writeNoPanicFile(t *testing.T, dir, name, content string) string {
	t.Helper()
	p := filepath.Join(dir, name)
	if err := os.WriteFile(p, []byte(content), 0o600); err != nil {
		t.Fatalf("write %s: %v", p, err)
	}
	return p
}

func TestFilterNoPanicPatterns(t *testing.T) {
	t.Parallel()
	got := filterNoPanicPatterns([]string{
		"./kem/mlkem",
		"./internal/ctxaead",
		"./internal/keccak",
		"gosuda.org/pqc/internal/ctxaead",
		"gosuda.org/pqc/internal/keccak",
		"./internal/kernels",
		"./internal/boxaead",
		"./tools/ctaudit",
	})
	want := []string{
		"./kem/mlkem",
		"./internal/ctxaead",
		"./internal/keccak",
		"gosuda.org/pqc/internal/ctxaead",
		"gosuda.org/pqc/internal/keccak",
	}
	if strings.Join(got, ",") != strings.Join(want, ",") {
		t.Fatalf("filterNoPanicPatterns = %v, want %v", got, want)
	}
}

func TestNoPanicScanFileInternalPackages(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name       string
		importPath string
		fileName   string
		src        string
		wantCount  int
		wantSubstr string
	}{
		{
			name:       "keccak_annotated_invariant_allowed",
			importPath: "gosuda.org/pqc/internal/keccak",
			fileName:   "keccak.go",
			src: `package keccak
func step(n int) {
	if n < 0 {
		panic("keccak: bad rate") // nopanic:allow-internal-keccak-invariant
	}
}
`,
			wantCount: 0,
		},
		{
			name:       "keccak_unannotated_panic_rejected",
			importPath: "gosuda.org/pqc/internal/keccak",
			fileName:   "keccak.go",
			src: `package keccak
func step(n int) {
	if n < 0 {
		panic("keccak: unreviewed panic")
	}
}
`,
			wantCount:  1,
			wantSubstr: "forbidden panic() in package gosuda.org/pqc/internal/keccak",
		},
		{
			name:       "keccak_preceding_line_tag_not_accepted",
			importPath: "gosuda.org/pqc/internal/keccak",
			fileName:   "keccak.go",
			src: `package keccak
func step(n int) {
	// nopanic:allow-internal-keccak-invariant
	panic("keccak: wrong line")
}
`,
			wantCount:  1,
			wantSubstr: "forbidden panic()",
		},
		{
			name:       "keccak_same_line_double_panic_rejected",
			importPath: "gosuda.org/pqc/internal/keccak",
			fileName:   "keccak.go",
			src: `package keccak
func step(n int) {
	if n < 0 { panic("a"); panic("b") } // nopanic:allow-internal-keccak-invariant
}
`,
			wantCount:  2,
			wantSubstr: "forbidden panic()",
		},
		{
			name:       "keccak_marker_rejected_in_other_packages",
			importPath: "gosuda.org/pqc/internal/ctxaead",
			fileName:   "ctxaead.go",
			src: `package ctxaead
func helper() {
	panic("ctxaead: leaked keccak marker") // nopanic:allow-internal-keccak-invariant
}
`,
			wantCount:  1,
			wantSubstr: "forbidden panic() in package gosuda.org/pqc/internal/ctxaead",
		},
		{
			name:       "ctxaead_seal_allowed_and_non_seal_rejected",
			importPath: "gosuda.org/pqc/internal/ctxaead",
			fileName:   "ctxaead.go",
			src: `package ctxaead
type wrapper struct{}
// nopanic:allow-stdlib-aead-seal
func (w *wrapper) Seal(dst, nonce, plaintext, additionalData []byte) []byte {
	panic("bad nonce")
}
func (w *wrapper) Open(dst, nonce, ciphertext, additionalData []byte) ([]byte, error) {
	panic("bad open")
}
`,
			wantCount:  1,
			wantSubstr: "(Open)",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			p := writeNoPanicFile(t, t.TempDir(), tc.fileName, tc.src)
			vs, err := scanFileNoPanic(tc.importPath, p)
			if err != nil {
				t.Fatalf("scanFileNoPanic error: %v", err)
			}
			if len(vs) != tc.wantCount {
				t.Fatalf("violations count = %d (%v), want %d", len(vs), vs, tc.wantCount)
			}
			if tc.wantSubstr != "" && !strings.Contains(vs[0], tc.wantSubstr) {
				t.Fatalf("violation %q missing %q", vs[0], tc.wantSubstr)
			}
		})
	}
}

func TestNoPanicScanListOutputSkipsOtherInternal(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	_ = writeNoPanicFile(t, dir, "bad.go", "package bad\nfunc boom() { panic(\"boom\") }\n")
	listOut := strings.Join([]string{
		"gosuda.org/pqc/internal/other|" + dir + "|bad.go",
		"gosuda.org/pqc/internal/keccak|" + dir + "|bad.go",
	}, "\n")
	vs, err := scanNoPanicListOutput(listOut, make(map[string]bool))
	if err != nil {
		t.Fatalf("scanNoPanicListOutput error: %v", err)
	}
	if len(vs) != 1 || !strings.Contains(vs[0], "gosuda.org/pqc/internal/keccak") {
		t.Fatalf("expected exactly 1 violation from internal/keccak, got: %v", vs)
	}
}

func TestMemSafeKeccakPanicEnforcement(t *testing.T) {
	t.Parallel()
	if isDocumentedInternalMisusePkg(keccakInternalPkg) {
		t.Fatal("internal/keccak must not be blanket-exempt in isDocumentedInternalMisusePkg")
	}
	src := `package keccak
func step(n int) {
	if n < 0 {
		panic("allowed") // nopanic:allow-internal-keccak-invariant
	}
	if n > 10 {
		panic("unannotated")
	}
}
`
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "keccak.go", src, parser.ParseComments)
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	allowedSpec := panicSiteSpec{
		pkgPath:   keccakInternalPkg,
		fnName:    "step",
		targetPos: token.Position{Filename: "keccak.go", Line: 4},
	}
	if !fileHasAllowedPanic(fset, file, allowedSpec) {
		t.Fatal("expected annotated internal/keccak panic line to be allowed in memsafe")
	}
	unannotatedSpec := panicSiteSpec{
		pkgPath:   keccakInternalPkg,
		fnName:    "step",
		targetPos: token.Position{Filename: "keccak.go", Line: 7},
	}
	if fileHasAllowedPanic(fset, file, unannotatedSpec) {
		t.Fatal("expected unannotated internal/keccak panic line to be rejected in memsafe")
	}
}
