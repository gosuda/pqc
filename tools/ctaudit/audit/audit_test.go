package audit_test

import (
	"context"
	"os"
	"path/filepath"
	"testing"

	"gosuda.org/pqc/tools/ctaudit/audit"
)

func TestRepoPassesAllGates(t *testing.T) {
	ctx := context.Background()
	root := filepath.Join("..", "..", "..")
	bcePkgs := []string{"./internal/kernels", "./internal/subtleext", "./internal/keccak", "./internal/aegis256"}
	allCorePkgs := []string{".", "./internal/kernels", "./internal/subtleext", "./internal/keccak", "./internal/aegis256", "./internal/cpu", "./internal/wire", "./internal/secretmem"}

	if err := audit.CheckBCE(ctx, root, bcePkgs); err != nil {
		t.Fatalf("CheckBCE failed on repo: %v", err)
	}
	if err := audit.CheckObjdump(ctx, root, bcePkgs); err != nil {
		t.Fatalf("CheckObjdump failed on repo: %v", err)
	}
	if err := audit.CheckGlobals(ctx, root, allCorePkgs); err != nil {
		t.Fatalf("CheckGlobals failed on repo: %v", err)
	}
	if err := audit.CheckFixedWidth(ctx, root, bcePkgs); err != nil {
		t.Fatalf("CheckFixedWidth failed on repo: %v", err)
	}
}

func makeTempModule(t *testing.T, files map[string]string) string {
	t.Helper()
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module example.com/ctneg\n\ngo 1.26.0\n"), 0o600); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}
	for name, src := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0o600); err != nil {
			t.Fatalf("write %s: %v", name, err)
		}
	}
	return dir
}

func TestNegativeBCEAndStaleAnnotation(t *testing.T) {
	ctx := context.Background()
	dirBCE := makeTempModule(t, map[string]string{
		"neg.go": "package ctneg\nfunc Unannotated(s []byte, i int) byte { return s[i] }\n",
	})
	if err := audit.CheckBCE(ctx, dirBCE, []string{"."}); err == nil {
		t.Fatal("unannotated BCE unexpectedly passed")
	}

	dirStale := makeTempModule(t, map[string]string{
		"neg.go": "package ctneg\nfunc Stale(a *[4]byte) byte {\n\treturn a[0] // bce:allow-entry-guard(stale)\n}\n",
	})
	if err := audit.CheckBCE(ctx, dirStale, []string{"."}); err == nil {
		t.Fatal("stale BCE annotation unexpectedly passed")
	}
}

func TestNegativeObjdumpBothArches(t *testing.T) {
	ctx := context.Background()
	dirDiv := makeTempModule(t, map[string]string{
		"neg.go": "package ctneg\n//go:noinline\nfunc BadDiv(a, b uint32) uint32 { return a / b }\n",
	})
	for _, arch := range []string{"amd64", "arm64"} {
		if err := audit.CheckObjdumpArch(ctx, dirDiv, []string{"."}, arch); err == nil {
			t.Fatalf("injected uint32 DIV unexpectedly passed on %s", arch)
		}
	}

	dirBranch := makeTempModule(t, map[string]string{
		"neg.go": "package ctneg\n//ct:strict\n//go:noinline\nfunc BadStrict(a int16) int16 {\n\tif a < 0 {\n\t\treturn -a\n\t}\n\treturn a\n}\n",
	})
	for _, arch := range []string{"amd64", "arm64"} {
		if err := audit.CheckObjdumpArch(ctx, dirBranch, []string{"."}, arch); err == nil {
			t.Fatalf("secret branch in //ct:strict unexpectedly passed on %s", arch)
		}
	}
}

func TestNegativeObjdumpCalleeLoopAndDSE(t *testing.T) {
	ctx := context.Background()
	cases := []struct {
		name string
		src  string
	}{
		{"copy-builtin", "package ctneg\n//ct:strict\n//go:noinline\nfunc BadCopy(a, b *[4]byte) { copy(a[:], b[:]) }\n"},
		{"non-strict-callee", "package ctneg\n//go:noinline\nfunc helper(x uint32) uint32 { if x > 0 { return 1 }; return 0 }\n//ct:strict\n//go:noinline\nfunc BadCall(x uint32) uint32 { return helper(x) }\n"},
		{"variable-public-loop", "package ctneg\n//ct:strict\n//go:noinline\nfunc BadLoop(n uint32) uint32 {\n\tvar s uint32\n\tfor i := uint32(0); i < n; i++ { // ct:public-loop\n\t\ts ^= i\n\t}\n\treturn s\n}\n"},
		{"secret-init-loop", "package ctneg\n//ct:strict\n//go:noinline\nfunc BadLoopInit(n uint32) uint32 {\n\tvar s uint32\n\tfor i := n; i < 8; i++ { // ct:public-loop\n\t\ts ^= i\n\t}\n\treturn s\n}\n"},
		{"cond-only-loop", "package ctneg\n//ct:strict\n//go:noinline\nfunc BadLoopCond(n uint32) uint32 {\n\tvar s uint32\n\tfor ; n < 8; { // ct:public-loop\n\t\ts ^= n\n\t\tn++\n\t}\n\treturn s\n}\n"},
		{"secret-step-loop", "package ctneg\n//ct:strict\n//go:noinline\nfunc BadLoopStep(n uint32) uint32 {\n\tvar s uint32\n\tfor i := uint32(0); i < 8; i += n { // ct:public-loop\n\t\ts ^= i\n\t}\n\treturn s\n}\n"},
		{"body-mutates-loop-var", "package ctneg\n//ct:strict\n//go:noinline\nfunc BadLoopBody(n uint32) uint32 {\n\tvar s uint32\n\tfor i := uint32(0); i < 8; i++ { // ct:public-loop\n\t\ts ^= i\n\t\ti += n\n\t}\n\treturn s\n}\n"},
		{"preloop-alias-loop", "package ctneg\n//ct:strict\n//go:noinline\nfunc BadLoopAlias(n uint32) uint32 {\n\tvar s, i uint32\n\tp := &i\n\tfor i = 0; i < 8; i++ { // ct:public-loop\n\t\ts ^= i\n\t\t*p += n\n\t}\n\treturn s\n}\n"},
		{"for-early-exit", "package ctneg\n//ct:strict\n//go:noinline\nfunc BadForBreak(n uint32) uint32 {\n\tvar s uint32\n\tfor i := uint32(0); i < 8; i++ { // ct:public-loop\n\t\ts ^= n\n\t\tbreak\n\t}\n\treturn s\n}\n"},
		{"range-early-exit", "package ctneg\n//ct:strict\n//go:noinline\nfunc BadRangeBreak(n uint32) uint32 {\n\tvar s uint32\n\tfor i := range 8 { // ct:public-loop\n\t\ts ^= uint32(i) ^ n\n\t\tbreak\n\t}\n\treturn s\n}\n"},
		{"dse-empty-clear", "package ctneg\n//go:noinline\nfunc ClearBytes(b []byte) { _ = b }\n"},
	}
	for _, tc := range cases {
		dir := makeTempModule(t, map[string]string{"neg.go": tc.src})
		if err := audit.CheckObjdumpArch(ctx, dir, []string{"."}, "amd64"); err == nil {
			t.Fatalf("objdump negative fixture %s unexpectedly passed", tc.name)
		}
	}
}

func TestNegativeGlobalsCrossFileAsmAndEscapes(t *testing.T) {
	ctx := context.Background()
	cases := []struct {
		name  string
		files map[string]string
	}{
		{
			name:  "sync-pool",
			files: map[string]string{"neg.go": "package ctneg\nimport \"sync\"\nvar badPool sync.Pool\nfunc Touch() any { return badPool.Get() }\n"},
		},
		{
			name: "cross-file-mutation",
			files: map[string]string{
				"a.go": "package ctneg\nvar table = [4]byte{1, 2, 3, 4}\n",
				"b.go": "package ctneg\nfunc Mut() { table[0] = 9 }\n",
			},
		},
		{
			name:  "addr-escape",
			files: map[string]string{"neg.go": "package ctneg\nvar table = [4]byte{1, 2, 3, 4}\nfunc Leak() *[4]byte { return &table }\n"},
		},
		{
			name:  "var-blank-init-mutation",
			files: map[string]string{"neg.go": "package ctneg\nvar table = [4]byte{1, 2, 3, 4}\nvar _ = func() int { table[0] = 7; return 0 }()\n"},
		},
		{
			name:  "ptr-receiver-method-call",
			files: map[string]string{"neg.go": "package ctneg\ntype cell struct { v byte }\nfunc (c *cell) Set(x byte) { c.v = x }\nvar table = [4]cell{}\nfunc Bad() { table[0].Set(1) }\n"},
		},
		{
			name:  "ptr-receiver-method-value",
			files: map[string]string{"neg.go": "package ctneg\ntype cell struct { v byte }\nfunc (c *cell) Set(x byte) { c.v = x }\nvar table = [4]cell{}\nfunc Bad() func(byte) { return table[0].Set }\n"},
		},
		{
			name: "tab-separated-asm-globl",
			files: map[string]string{
				"neg.go":  "package ctneg\nfunc Stub() int { return 0 }\n",
				"bad_a.s": "DATA\tbadSym+0(SB)/8, $1\nGLOBL\tbadSym(SB), $8 // not RODATA\n",
			},
		},
	}
	for _, tc := range cases {
		dir := makeTempModule(t, tc.files)
		if err := audit.CheckGlobals(ctx, dir, []string{"."}); err == nil {
			t.Fatalf("globals negative fixture %s unexpectedly passed", tc.name)
		}
	}
}

func TestNegativeFixedWidthAndMetaAndEdgegen(t *testing.T) {
	ctx := context.Background()
	cases := []struct {
		name string
		src  string
	}{
		{"int-cast", "package ctneg\n//ct:strict\n//go:noinline\nfunc Bad(a int16) int16 { x := int(a) * 3; return int16(x) }\n"},
		{"struct-int", "package ctneg\ntype BadS struct { coeff int }\n"},
		{"zero-mask", "package ctneg\nfunc Mask() int { return ^0 }\n"},
	}
	for _, tc := range cases {
		dir := makeTempModule(t, map[string]string{"neg.go": tc.src})
		if err := audit.CheckFixedWidth(ctx, dir, []string{"."}); err == nil {
			t.Fatalf("fixedwidth negative fixture %s unexpectedly passed", tc.name)
		}
	}

	tmpDir := t.TempDir()
	validMeta := filepath.Join(tmpDir, "META.yml")
	metaText := "scheme: ML-KEM-768\ntier: 1\nassurance: FIPS-203\nsizes:\n  pk: 1184\nkat-source: NIST-ACVP\ntestvectors-sha256: 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\npqclean-compat: mlkem-native\nfinal-spec-delta: none\n"
	if err := os.WriteFile(validMeta, []byte(metaText), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := audit.ValidateMetaFile(validMeta); err != nil {
		t.Fatalf("valid META.yml rejected: %v", err)
	}
	emptyScalarMeta := filepath.Join(tmpDir, "EMPTY.yml")
	emptyText := "scheme:\ntier: 1\nassurance: FIPS-203\nsizes:\n  pk: 1184\nkat-source: NIST-ACVP\ntestvectors-sha256: 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\npqclean-compat: mlkem-native\nfinal-spec-delta: none\n"
	if err := os.WriteFile(emptyScalarMeta, []byte(emptyText), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := audit.ValidateMetaFile(emptyScalarMeta); err == nil {
		t.Fatal("META.yml with empty scalar key unexpectedly passed")
	}

	n, err := audit.GenerateEdgeCorpora(tmpDir)
	if err != nil || n != 5 {
		t.Fatalf("GenerateEdgeCorpora = (%d, %v), want (5, nil)", n, err)
	}
}
