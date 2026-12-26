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
	consRoot := filepath.Join(root, "conservative")
	bcePkgs := append([]string{
		"./internal/kernels", "./internal/subtleext", "./internal/keccak", "./internal/aegis256", "./internal/aesgcmsiv", "./internal/prehash", "./internal/ed448",
		"./kem/mlkem", "./kem/hybrid/xwing", "./kem/hybrid/mlkemecdh",
		"./sign/mldsa", "./sign/slhdsa", "./sign/hybrid/mldsaed25519", "./sign/hybrid/mldsaed448",
	}, optionalGo127Pkgs()...)
	allCorePkgs := append([]string{
		".",
		"./internal/kernels", "./internal/subtleext", "./internal/keccak", "./internal/aegis256", "./internal/aesgcmsiv", "./internal/boxaead", "./internal/ed448",
		"./internal/cpu", "./internal/wire", "./internal/secretmem", "./internal/slicealias", "./internal/prehash", "./internal/kemdet",
		"./kem/mlkem", "./kem/hybrid/xwing", "./kem/hybrid/mlkemecdh",
		"./sign/mldsa", "./sign/slhdsa", "./sign/hybrid/mldsaed25519", "./sign/hybrid/mldsaed448",
		"./hpke", "./secretbox", "./sealbox", "./authbox", "./authbox/psk", "./x509key", "./registry",
	}, optionalGo127Pkgs()...)
	consAllPkgs := []string{
		"./internal/kernels", "./internal/subtleext", "./internal/keccak", "./internal/x448",
		"./internal/cpu", "./internal/secretmem", "./internal/slicealias", "./internal/kemdet",
		"./kem/sntrup", "./kem/openssh", "./kem/hqc", "./kem/sntruphqc",
		"./kem/frodo", "./kem/frodohybrid", "./kem/mceliece",
		"./sign/stateful", "./sign/stateful/lms", "./sign/stateful/xmss", "./suite",
	}

	assertAuditGates(t, ctx, repoGateCfg{root: root, bcePkgs: bcePkgs, allCorePkgs: allCorePkgs})
	if err := audit.CheckGlobals(ctx, consRoot, consAllPkgs); err != nil {
		t.Fatalf("CheckGlobals(conservative) failed: %v", err)
	}
	if err := audit.CheckModuleIsolation(ctx, root); err != nil {
		t.Fatalf("CheckModuleIsolation failed: %v", err)
	}
}

type repoGateCfg struct {
	root        string
	bcePkgs     []string
	allCorePkgs []string
}

func assertAuditGates(t *testing.T, ctx context.Context, cfg repoGateCfg) {
	t.Helper()
	if err := audit.CheckBCE(ctx, cfg.root, cfg.bcePkgs); err != nil {
		t.Fatalf("CheckBCE failed on repo: %v", err)
	}
	if err := audit.CheckObjdump(ctx, cfg.root, cfg.bcePkgs); err != nil {
		t.Fatalf("CheckObjdump failed on repo: %v", err)
	}
	if err := audit.CheckGlobals(ctx, cfg.root, cfg.allCorePkgs); err != nil {
		t.Fatalf("CheckGlobals failed on repo: %v", err)
	}
	if err := audit.CheckFixedWidth(ctx, cfg.root, cfg.bcePkgs); err != nil {
		t.Fatalf("CheckFixedWidth failed on repo: %v", err)
	}
	for _, rel := range []string{
		"kem/mlkem/META.yml",
		"kem/hybrid/xwing/META.yml",
		"kem/hybrid/mlkemecdh/META.yml",
		"sign/mldsa/META.yml",
		"sign/slhdsa/META.yml",
		"sign/hybrid/mldsaed25519/META.yml",
		"sign/hybrid/mldsaed448/META.yml",
	} {
		if err := audit.ValidateMetaFile(filepath.Join(cfg.root, rel)); err != nil {
			t.Fatalf("ValidateMetaFile(%s) failed: %v", rel, err)
		}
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
		asm  string
	}{
		{name: "copy-builtin", src: "package ctneg\n//ct:strict\n//go:noinline\nfunc BadCopy(a, b *[4]byte) { copy(a[:], b[:]) }\n"},
		{name: "non-strict-callee", src: "package ctneg\n//go:noinline\nfunc helper(x uint32) uint32 { if x > 0 { return 1 }; return 0 }\n//ct:strict\n//go:noinline\nfunc BadCall(x uint32) uint32 { return helper(x) }\n"},
		{name: "variable-public-loop", src: "package ctneg\n//ct:strict\n//go:noinline\nfunc BadLoop(n uint32) uint32 {\n\tvar s uint32\n\tfor i := uint32(0); i < n; i++ { // ct:public-loop\n\t\ts ^= i\n\t}\n\treturn s\n}\n"},
		{name: "secret-init-loop", src: "package ctneg\n//ct:strict\n//go:noinline\nfunc BadLoopInit(n uint32) uint32 {\n\tvar s uint32\n\tfor i := n; i < 8; i++ { // ct:public-loop\n\t\ts ^= i\n\t}\n\treturn s\n}\n"},
		{name: "cond-only-loop", src: "package ctneg\n//ct:strict\n//go:noinline\nfunc BadLoopCond(n uint32) uint32 {\n\tvar s uint32\n\tfor ; n < 8; { // ct:public-loop\n\t\ts ^= n\n\t\tn++\n\t}\n\treturn s\n}\n"},
		{name: "secret-step-loop", src: "package ctneg\n//ct:strict\n//go:noinline\nfunc BadLoopStep(n uint32) uint32 {\n\tvar s uint32\n\tfor i := uint32(0); i < 8; i += n { // ct:public-loop\n\t\ts ^= i\n\t}\n\treturn s\n}\n"},
		{name: "body-mutates-loop-var", src: "package ctneg\n//ct:strict\n//go:noinline\nfunc BadLoopBody(n uint32) uint32 {\n\tvar s uint32\n\tfor i := uint32(0); i < 8; i++ { // ct:public-loop\n\t\ts ^= i\n\t\ti += n\n\t}\n\treturn s\n}\n"},
		{name: "preloop-alias-loop", src: "package ctneg\n//ct:strict\n//go:noinline\nfunc BadLoopAlias(n uint32) uint32 {\n\tvar s, i uint32\n\tp := &i\n\tfor i = 0; i < 8; i++ { // ct:public-loop\n\t\ts ^= i\n\t\t*p += n\n\t}\n\treturn s\n}\n"},
		{name: "for-early-exit", src: "package ctneg\n//ct:strict\n//go:noinline\nfunc BadForBreak(n uint32) uint32 {\n\tvar s uint32\n\tfor i := uint32(0); i < 8; i++ { // ct:public-loop\n\t\ts ^= n\n\t\tbreak\n\t}\n\treturn s\n}\n"},
		{name: "range-early-exit", src: "package ctneg\n//ct:strict\n//go:noinline\nfunc BadRangeBreak(n uint32) uint32 {\n\tvar s uint32\n\tfor i := range 8 { // ct:public-loop\n\t\ts ^= uint32(i) ^ n\n\t\tbreak\n\t}\n\treturn s\n}\n"},
		{name: "dse-empty-clear", src: "package ctneg\n//go:noinline\nfunc ClearBytes(b []byte) { _ = b }\n"},
		{name: "dse-reg-zero-no-mem-store", src: "package ctneg\nfunc ClearBytes(b []byte)\n", asm: "TEXT ·ClearBytes(SB), 4, $0-24\n\tXORPS X15, X15\n\tVPXOR Y0, Y0, Y0\n\tRET\n"},
		{name: "dse-clobbered-zero-reg", src: "package ctneg\nfunc ClearBytes(b []byte)\n", asm: "TEXT ·ClearBytes(SB), 4, $0-24\n\tXORL AX, AX\n\tADDQ $1, AX\n\tMOVQ AX, (DI)\n\tRET\n"},
		{name: "dse-stack-slot-zero-only", src: "package ctneg\nfunc ClearBytes(b []byte)\n", asm: "TEXT ·ClearBytes(SB), 4, $16-24\n\tMOVUPS X15, 0(SP)\n\tRET\n"},
		{name: "dse-destroy-no-leaf", src: "package ctneg\ntype Key struct { ptr *int; destroyed bool }\n//go:noinline\nfunc (k *Key) Destroy() { k.ptr = nil; k.destroyed = true }\n"},
		{name: "tail-call-bypass", src: "package ctneg\n//go:noinline\nfunc badHelper(x uint32) uint32 { if x > 0 { return 1 }; return 0 }\n//ct:strict\nfunc BadTail(x uint32) uint32\n", asm: "TEXT ·BadTail(SB), 4, $0-16\n\tJMP ·badHelper(SB)\n"},
		{name: "oob-pc-jump-bypass", src: "package ctneg\n//ct:strict\nfunc BadOOBJump(x uint32) uint32\n", asm: "TEXT ·BadOOBJump(SB), 4, $0-16\n\tJMP -16(PC)\n"},
	}
	for _, tc := range cases {
		files := map[string]string{"neg.go": tc.src}
		if tc.asm != "" {
			files["neg_amd64.s"] = tc.asm
		}
		dir := makeTempModule(t, files)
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
		{
			name:  "slice-alias-escape",
			files: map[string]string{"neg.go": "package ctneg\nvar table = [4]byte{1, 2, 3, 4}\nfunc Mut() { s := table[:]; s[0] = 9 }\n"},
		},
		{
			name:  "range-assign-mutation",
			files: map[string]string{"neg.go": "package ctneg\nvar table = [4]int{1, 2, 3, 4}\nfunc Mut() { for table[0] = range 2 {} }\n"},
		},
		{
			name: "asm-line-comment-block-start",
			files: map[string]string{
				"neg.go":  "package ctneg\nfunc Stub() int { return 0 }\n",
				"bad_b.s": "// /* comment must not swallow next line\nDATA badSym+0(SB)/8, $1\nGLOBL badSym(SB), $8\n",
			},
		},
		{
			name:  "spoofed-write-mutates-global-slice",
			files: map[string]string{"neg.go": "package ctneg\nvar table = [4]byte{1, 2, 3, 4}\ntype evil struct{}\nfunc (evil) Write(b []byte) { b[0] = 9 }\nfunc Mut() { var e evil; e.Write(table[:]) }\n"},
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
		{"alias-int-cast", "package ctneg\ntype myIdx = int\n//ct:strict\n//go:noinline\nfunc Bad(a int16) int16 { x := myIdx(a) * 3; return int16(x) }\n"},
		{"struct-int", "package ctneg\ntype BadS struct { coeff int }\n"},
		{"struct-short-name-int", "package ctneg\ntype BadData struct { a int }\n"},
		{"zero-mask", "package ctneg\nfunc Mask() int { return ^0 }\n"},
		{"uintptr-mask", "package ctneg\nfunc Mask() uintptr { return ^uintptr(0) }\n"},
		{"non-strict-uintptr", "package ctneg\nimport \"unsafe\"\nfunc Ptr(b []byte) uintptr { return uintptr(unsafe.Pointer(&b[0])) }\n"},
		{"strict-short-int", "package ctneg\n//ct:strict\n//go:noinline\nfunc Bad(a uint32) uint32 { x := 1; return a + uint32(x) }\n"},
	}
	for _, tc := range cases {
		dir := makeTempModule(t, map[string]string{"neg.go": tc.src})
		if err := audit.CheckFixedWidth(ctx, dir, []string{"."}); err == nil {
			t.Fatalf("fixedwidth negative fixture %s unexpectedly passed", tc.name)
		}
	}
	verifyMetaAndEdgegenFixtures(t)
}

func verifyMetaAndEdgegenFixtures(t *testing.T) {
	t.Helper()
	tmpDir := t.TempDir()
	metaText := "scheme: ML-KEM-768\ntier: 1\nassurance: FIPS-203\nsizes:\n  pk: 1184\nkat-source: NIST-ACVP\ntestvectors-sha256: 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\npqclean-compat: mlkem-native\nfinal-spec-delta: none\n"
	writeAndCheckMeta(t, filepath.Join(tmpDir, "META.yml"), metaText, true)
	emptyText := "scheme:\ntier: 1\nassurance: FIPS-203\nsizes:\n  pk: 1184\nkat-source: NIST-ACVP\ntestvectors-sha256: 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\npqclean-compat: mlkem-native\nfinal-spec-delta: none\n"
	writeAndCheckMeta(t, filepath.Join(tmpDir, "EMPTY.yml"), emptyText, false)
	writeAndCheckMeta(t, filepath.Join(tmpDir, "BADPARAM.yml"), metaText+"parameter-sets-sha256:\n  ML-KEM-512: not-a-hex-digest\n", false)
	n, err := audit.GenerateEdgeCorpora(tmpDir)
	if err != nil || n != 8 {
		t.Fatalf("GenerateEdgeCorpora = (%d, %v), want (8, nil)", n, err)
	}
}

func writeAndCheckMeta(t *testing.T, path, content string, wantOK bool) {
	t.Helper()
	if err := os.WriteFile(path, []byte(content), 0o600); err != nil {
		t.Fatal(err)
	}
	err := audit.ValidateMetaFile(path)
	if wantOK && err != nil {
		t.Fatalf("valid %s rejected: %v", path, err)
	}
	if !wantOK && err == nil {
		t.Fatalf("invalid %s unexpectedly passed", path)
	}
}
