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

func TestRepoPassesAllGates(t *testing.T) {
	t.Parallel()
	ctx := context.Background()
	root := filepath.Join("..", "..", "..")
	pkgs := audit.DefaultRepoPackages()
	objdumpPkgs := slices.Concat(pkgs.CTPkgs, pkgs.ExpObjdumpPkgs)
	fixedWidthPkgs := slices.Concat(pkgs.CTPkgs, pkgs.ExpFixedWidthPkgs)

	assertAuditGates(t, ctx, repoGateCfg{
		root:           root,
		ctPkgs:         pkgs.CTPkgs,
		objdumpPkgs:    objdumpPkgs,
		fixedWidthPkgs: fixedWidthPkgs,
		allPkgs:        pkgs.AllPkgs,
	})
	gates := []struct {
		name string
		run  func() error
	}{
		{"CheckZeroizeObjdump", func() error { return audit.CheckZeroizeObjdump(ctx, root, pkgs.ZeroizePkgs) }},
		{"CheckNoPanic", func() error { return audit.CheckNoPanic(ctx, root, pkgs.AllPkgs) }},
		{"CheckModuleIsolation", func() error { return audit.CheckModuleIsolation(ctx, root) }},
		{"CheckUnsafeAllowlist", func() error { return audit.CheckUnsafeAllowlist(ctx, root) }},
		{"CheckAsmSafety", func() error { return audit.CheckAsmSafety(ctx, root) }},
		{"CheckDocs", func() error { return audit.CheckDocs(ctx, root) }},
		{"CheckCICache", func() error { return audit.CheckCICache(ctx, root) }},
	}
	for _, g := range gates {
		if err := g.run(); err != nil {
			t.Fatalf("%s failed: %v", g.name, err)
		}
	}
}

type repoGateCfg struct {
	root           string
	ctPkgs         []string
	objdumpPkgs    []string
	fixedWidthPkgs []string
	allPkgs        []string
}

func assertAuditGates(t *testing.T, ctx context.Context, cfg repoGateCfg) {
	t.Helper()
	if err := audit.CheckBCE(ctx, cfg.root, cfg.ctPkgs); err != nil {
		t.Fatalf("CheckBCE failed on repo: %v", err)
	}
	if err := audit.CheckObjdump(ctx, cfg.root, cfg.objdumpPkgs); err != nil {
		t.Fatalf("CheckObjdump failed on repo: %v", err)
	}
	if err := audit.CheckGlobals(ctx, cfg.root, cfg.allPkgs); err != nil {
		t.Fatalf("CheckGlobals failed on repo: %v", err)
	}
	if err := audit.CheckFixedWidth(ctx, cfg.root, cfg.fixedWidthPkgs); err != nil {
		t.Fatalf("CheckFixedWidth failed on repo: %v", err)
	}
	for _, rel := range []string{
		"kem/mlkem/META.yml",
		"kem/hybrid/xwing/META.yml",
		"kem/hybrid/mlkemecdh/META.yml",
		"kem/hybrid/openssh/META.yml",
		"kem/sntrup/META.yml",
		"kem/hqc/META.yml",
		"kem/frodo/META.yml",
		"kem/mceliece/META.yml",
		"sign/mldsa/META.yml",
		"sign/slhdsa/META.yml",
		"sign/hybrid/mldsaed25519/META.yml",
		"sign/hybrid/mldsaed448/META.yml",
		"sign/stateful/lms/META.yml",
		"sign/stateful/xmss/META.yml",
		"sign/exp/faest/META.yml",
		"sign/exp/fndsa/META.yml",
		"sign/exp/mayo/META.yml",
		"sign/exp/sdith/META.yml",
		"sign/exp/uov/META.yml",
	} {
		if err := audit.ValidateMetaFile(filepath.Join(cfg.root, rel)); err != nil {
			t.Fatalf("ValidateMetaFile(%s) failed: %v", rel, err)
		}
	}
}

func TestNegativeModuleIsolation(t *testing.T) {
	t.Parallel()
	ctx := context.Background()
	testIsoCoreImportsExp(t, ctx)
	testIsoProdImportsKemtest(t, ctx)
	testIsoToolImportsExp(t, ctx)
	testIsoBaselineSuiteByIDImportsConservative(t, ctx)
	testIsoBaselineTransitiveConservative(t, ctx)
	testIsoXWingImportsMLDSA(t, ctx)
}

func writeToolStubModules(t *testing.T, root string, subs ...string) {
	t.Helper()
	for _, sub := range subs {
		writeIsoFixture(t, root, sub+"/go.mod", "module example.com/"+sub+"\n\ngo 1.26.0\n")
		writeIsoFixture(t, root, sub+"/stub.go", "package stub\n")
	}
}

func assertIsoViolation(t *testing.T, label string, err error, wantPkg string) {
	t.Helper()
	if err == nil || !strings.Contains(err.Error(), "isolation violation:") || !strings.Contains(err.Error(), wantPkg) {
		t.Fatalf("%s err = %v, want isolation violation mentioning %s", label, err, wantPkg)
	}
}

func testIsoCoreImportsExp(t *testing.T, ctx context.Context) {
	t.Helper()
	root := t.TempDir()
	writeIsoFixture(t, root, "go.mod", "module gosuda.org/pqc\n\ngo 1.26.0\n")
	writeIsoFixture(t, root, "pqc.go", "package pqc\n")
	writeIsoFixture(t, root, "bad_test.go", "package pqc_test\nimport _ \"gosuda.org/pqc/sign/exp/fndsa\"\n")
	writeIsoFixture(t, root, "sign/exp/fndsa/fndsa.go", "package fndsa\n")
	assertIsoViolation(t, "core XTestImports sign/exp", audit.CheckModuleIsolation(ctx, root), "gosuda.org/pqc/sign/exp")
}

func testIsoProdImportsKemtest(t *testing.T, ctx context.Context) {
	t.Helper()
	root := t.TempDir()
	writeIsoFixture(t, root, "go.mod", "module gosuda.org/pqc\n\ngo 1.26.0\n")
	writeIsoFixture(t, root, "pqc.go", "package pqc\nimport _ \"gosuda.org/pqc/internal/kemtest\"\n")
	writeIsoFixture(t, root, "internal/kemtest/kemtest.go", "package kemtest\n")
	writeToolStubModules(t, root, "test/diffuzz", "tools/pqcgen", "tools/pqctv", "tools/ctaudit", "tools/go2lean")
	assertIsoViolation(t, "production kemtest import", audit.CheckModuleIsolation(ctx, root), "gosuda.org/pqc/internal/kemtest")
}

func testIsoToolImportsExp(t *testing.T, ctx context.Context) {
	t.Helper()
	root := t.TempDir()
	writeIsoFixture(t, root, "go.mod", "module gosuda.org/pqc\n\ngo 1.26.0\n")
	writeIsoFixture(t, root, "pqc.go", "package pqc\n")
	writeIsoFixture(t, root, "sign/exp/fndsa/fndsa.go", "package fndsa\n")
	writeToolStubModules(t, root, "test/diffuzz", "tools/pqctv", "tools/ctaudit", "tools/go2lean")
	writeIsoFixture(t, root, "tools/pqcgen/go.mod", "module example.com/tools/pqcgen\n\ngo 1.26.0\n\nrequire gosuda.org/pqc v0.0.0\n\nreplace gosuda.org/pqc => ../..\n")
	writeIsoFixture(t, root, "tools/pqcgen/main.go", "package main\nimport _ \"gosuda.org/pqc/sign/exp/fndsa\"\nfunc main() {}\n")
	assertIsoViolation(t, "tools/pqcgen sign/exp import", audit.CheckModuleIsolation(ctx, root), "gosuda.org/pqc/sign/exp")
}

func testIsoBaselineSuiteByIDImportsConservative(t *testing.T, ctx context.Context) {
	t.Helper()
	root := t.TempDir()
	writeIsoFixture(t, root, "go.mod", "module gosuda.org/pqc\n\ngo 1.26.0\n")
	writeIsoFixture(t, root, "pqc.go", "package pqc\ntype SuiteID uint16\n")
	writeIsoFixture(t, root, "kem/hqc/hqc.go", "package hqc\nfunc Name() string { return \"hqc\" }\n")
	writeIsoFixture(t, root, "sealbox/sealbox.go", "package sealbox\nimport (\n\t\"gosuda.org/pqc\"\n\t\"gosuda.org/pqc/kem/hqc\"\n)\nfunc SuiteByID(id pqc.SuiteID) string {\n\tswitch id {\n\tcase 1:\n\t\treturn hqc.Name()\n\tdefault:\n\t\treturn \"\"\n\t}\n}\n")
	writeToolStubModules(t, root, "test/diffuzz", "tools/pqcgen", "tools/pqctv", "tools/ctaudit", "tools/go2lean")
	assertIsoViolation(t, "sealbox SuiteByID conservative import", audit.CheckModuleIsolation(ctx, root), "gosuda.org/pqc/kem/hqc")
}

func testIsoBaselineTransitiveConservative(t *testing.T, ctx context.Context) {
	t.Helper()
	root := t.TempDir()
	writeIsoFixture(t, root, "go.mod", "module gosuda.org/pqc\n\ngo 1.26.0\n")
	writeIsoFixture(t, root, "pqc.go", "package pqc\n")
	writeIsoFixture(t, root, "kem/sntrup/sntrup.go", "package sntrup\nfunc Tag() int { return 1 }\n")
	writeIsoFixture(t, root, "internal/helper/helper.go", "package helper\nimport \"gosuda.org/pqc/kem/sntrup\"\nfunc Tag() int { return sntrup.Tag() }\n")
	writeIsoFixture(t, root, "authbox/authbox.go", "package authbox\nimport \"gosuda.org/pqc/internal/helper\"\nfunc Tag() int { return helper.Tag() }\n")
	writeToolStubModules(t, root, "test/diffuzz", "tools/pqcgen", "tools/pqctv", "tools/ctaudit", "tools/go2lean")
	assertIsoViolation(t, "authbox transitive sntrup import", audit.CheckModuleIsolation(ctx, root), "gosuda.org/pqc/kem/sntrup")
}

func testIsoXWingImportsMLDSA(t *testing.T, ctx context.Context) {
	t.Helper()
	root := t.TempDir()
	writeIsoFixture(t, root, "go.mod", "module gosuda.org/pqc\n\ngo 1.26.0\n")
	writeIsoFixture(t, root, "pqc.go", "package pqc\n")
	writeIsoFixture(t, root, "sign/mldsa/mldsa.go", "package mldsa\n")
	writeIsoFixture(t, root, "kem/hybrid/xwing/xwing.go", "package xwing\nimport _ \"gosuda.org/pqc/sign/mldsa\"\n")
	writeToolStubModules(t, root, "test/diffuzz", "tools/pqcgen", "tools/pqctv", "tools/ctaudit", "tools/go2lean")
	assertIsoViolation(t, "xwing mldsa import", audit.CheckModuleIsolation(ctx, root), "gosuda.org/pqc/sign/mldsa")
}

func writeIsoFixture(t *testing.T, root, rel, content string) {
	t.Helper()
	p := filepath.Join(root, rel)
	if err := os.MkdirAll(filepath.Dir(p), 0o750); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(p, []byte(content), 0o600); err != nil {
		t.Fatal(err)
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

func TestNegativeNoPanic(t *testing.T) {
	t.Parallel()
	ctx := context.Background()
	dirBad := makeTempModule(t, map[string]string{
		"bad.go": "package ctneg\nfunc Boom() { panic(\"nope\") }\n",
	})
	if err := audit.CheckNoPanic(ctx, dirBad, []string{"."}); err == nil {
		t.Fatal("forbidden panic() in public package unexpectedly passed CheckNoPanic")
	}
	dirUnannotatedEncap := makeTempModule(t, map[string]string{
		"bad.go": "package ctneg\ntype PK struct{}\nfunc (p *PK) Encapsulate() ([]byte, []byte) { panic(\"unannotated\") }\n",
	})
	if err := audit.CheckNoPanic(ctx, dirUnannotatedEncap, []string{"."}); err == nil {
		t.Fatal("unannotated Encapsulate panic() unexpectedly passed CheckNoPanic")
	}
	dirGoodEncap := makeTempModule(t, map[string]string{
		"good.go": "package ctneg\ntype PK struct{}\n// nopanic:allow-stdlib-encapsulator\nfunc (p *PK) Encapsulate() ([]byte, []byte) { panic(\"ok\") }\n",
	})
	if err := audit.CheckNoPanic(ctx, dirGoodEncap, []string{"."}); err != nil {
		t.Fatalf("annotated Encapsulate failed CheckNoPanic: %v", err)
	}
	dirGoodAEADSeal := makeTempModule(t, map[string]string{
		"good.go": "package ctneg\ntype A struct{}\n// nopanic:allow-stdlib-aead-seal\nfunc (a *A) Seal(dst, nonce, plaintext, additionalData []byte) []byte { panic(\"ok\") }\n",
	})
	if err := audit.CheckNoPanic(ctx, dirGoodAEADSeal, []string{"."}); err != nil {
		t.Fatalf("annotated cipher.AEAD.Seal failed CheckNoPanic: %v", err)
	}
	dirBadAEADSealArity := makeTempModule(t, map[string]string{
		"bad.go": "package ctneg\ntype A struct{}\n// nopanic:allow-stdlib-aead-seal\nfunc (a *A) Seal(dst, plaintext []byte) []byte { panic(\"bad\") }\n",
	})
	if err := audit.CheckNoPanic(ctx, dirBadAEADSealArity, []string{"."}); err == nil {
		t.Fatal("annotated Seal with wrong arity unexpectedly passed CheckNoPanic")
	}
	dirBadAEADSealRet := makeTempModule(t, map[string]string{
		"bad.go": "package ctneg\ntype A struct{}\n// nopanic:allow-stdlib-aead-seal\nfunc (a *A) Seal(dst, nonce, plaintext, additionalData []byte) ([]byte, error) { panic(\"bad\") }\n",
	})
	if err := audit.CheckNoPanic(ctx, dirBadAEADSealRet, []string{"."}); err == nil {
		t.Fatal("annotated Seal with error return unexpectedly passed CheckNoPanic")
	}
	dirVarInit := makeTempModule(t, map[string]string{
		"bad.go": "package ctneg\nvar _ = func() int { panic(\"boom\") }()\n",
	})
	if err := audit.CheckNoPanic(ctx, dirVarInit, []string{"."}); err == nil {
		t.Fatal("package-level var init panic() unexpectedly passed CheckNoPanic")
	}
	dirWinPanic := makeTempModule(t, map[string]string{
		"ok.go":          "package ctneg\nfunc OK() int { return 1 }\n",
		"bad_windows.go": "//go:build windows\n\npackage ctneg\nfunc WindowsBoom() { panic(\"win-only\") }\n",
	})
	if err := audit.CheckNoPanic(ctx, dirWinPanic, []string{"."}); err == nil {
		t.Fatal("windows-only panic() unexpectedly passed CheckNoPanic")
	}
}

func TestNegativeBCEAndStaleAnnotation(t *testing.T) {
	t.Parallel()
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
	t.Parallel()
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
	t.Parallel()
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
		{name: "bits-div64-callee", src: "package ctneg\nimport \"math/bits\"\n//ct:strict\n//go:noinline\nfunc BadBitsDiv(hi, lo, y uint64) uint64 { q, _ := bits.Div64(hi, lo, y); return q }\n"},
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
	t.Parallel()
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
	t.Parallel()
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
		{"strict-inferred-var", "package ctneg\n//ct:strict\n//go:noinline\nfunc Bad(a uint32) uint32 { var x = 0; return a + uint32(x) }\n"},
		{"paren-zero-mask", "package ctneg\nfunc Mask() int { return ^(0) }\n"},
		{"hex-zero-mask", "package ctneg\nfunc Mask() int { return ^0x00 }\n"},
		{"strict-int-recv", "package ctneg\ntype badInt int\n//ct:strict\n//go:noinline\nfunc (b badInt) Op(x uint32) uint32 { return x + uint32(b) }\n"},
		{"strict-ptr-int-recv", "package ctneg\ntype badInt int\n//ct:strict\n//go:noinline\nfunc (b *badInt) Op(x uint32) uint32 { return x + uint32(*b) }\n"},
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
	metaText := "scheme: ML-KEM-768\ntier: 1\nassurance: FIPS-203\nsizes:\n  pk: 1184\nkat-provenance: official-external\nkat-source: NIST-ACVP\ntestvectors-sha256: 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\npqclean-compat: mlkem-native\nfinal-spec-delta: none\n"
	writeAndCheckMeta(t, filepath.Join(tmpDir, "META.yml"), metaText, true)
	emptyText := "scheme:\ntier: 1\nassurance: FIPS-203\nsizes:\n  pk: 1184\nkat-provenance: official-external\nkat-source: NIST-ACVP\ntestvectors-sha256: 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\npqclean-compat: mlkem-native\nfinal-spec-delta: none\n"
	writeAndCheckMeta(t, filepath.Join(tmpDir, "EMPTY.yml"), emptyText, false)
	badProvText := "scheme: X\ntier: 1\nassurance: X\nsizes:\n  pk: 1\nkat-provenance: official-external\nkat-source: cleanroom-self-generated\ntestvectors-sha256: 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\npqclean-compat: n/a\nfinal-spec-delta: none\n"
	writeAndCheckMeta(t, filepath.Join(tmpDir, "BADPROV.yml"), badProvText, false)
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

func TestNegativeZeroizeObjdump(t *testing.T) {
	t.Parallel()
	ctx := context.Background()
	cases := []struct {
		name string
		src  string
		asm  string
	}{
		{
			name: "raw-clear-in-destroy",
			src:  "package ctneg\ntype K struct { s [32]byte }\n//go:noinline\nfunc (k *K) Destroy() { clear(k.s[:]) }\n",
		},
		{
			name: "unwiped-secret-field",
			src:  "package ctneg\nimport \"runtime\"\n//go:noinline\nfunc ClearBytes(b []byte) { clear(b); runtime.KeepAlive(b) }\ntype K struct { s [32]byte; extra [32]byte }\n//go:noinline\nfunc (k *K) Destroy() { ClearBytes(k.s[:]) }\n",
		},
		{
			name: "empty-destroy",
			src:  "package ctneg\ntype K struct { id uint64 }\n//go:noinline\nfunc (k *K) Destroy() { k.id = 0 }\n",
		},
		{
			name: "readonly-selector-bypass",
			src:  "package ctneg\nimport \"runtime\"\n//go:noinline\nfunc ClearBytes(b []byte) { clear(b); runtime.KeepAlive(b) }\ntype K struct { s [32]byte; extra [32]byte }\n//go:noinline\nfunc (k *K) Destroy() { ClearBytes(k.extra[:]); _ = k.s; if k.s[0] == 0 {} }\n",
		},
		{
			name: "nil-assign-slice-bypass",
			src:  "package ctneg\nimport \"runtime\"\n//go:noinline\nfunc ClearBytes(b []byte) { clear(b); runtime.KeepAlive(b) }\ntype K struct { s []byte; extra [32]byte }\n//go:noinline\nfunc (k *K) Destroy() { ClearBytes(k.extra[:]); k.s = nil }\n",
		},
		{
			name: "embedded-secret-field-unwiped",
			src:  "package ctneg\nimport \"runtime\"\n//go:noinline\nfunc ClearBytes(b []byte) { clear(b); runtime.KeepAlive(b) }\ntype State struct { s [32]byte }\ntype K struct { State; extra [32]byte }\n//go:noinline\nfunc (k *K) Destroy() { ClearBytes(k.extra[:]) }\n",
		},
		{
			name: "cfg-merge-clobbers-zero-reg",
			src:  "package ctneg\nfunc ClearBytes(b []byte)\n",
			asm:  "TEXT ·ClearBytes(SB), 4, $0-24\n\tTESTQ BX, BX\n\tJE target\n\tXORL AX, AX\ntarget:\n\tMOVQ AX, (DI)\n\tRET\n",
		},
		{
			name: "callback-destroy-unwiped-direct-secret",
			src:  "package ctneg\ntype K struct { cb func(any); opaque any; secret [32]byte }\n//go:noinline\nfunc (k *K) Destroy() { if k.cb != nil { k.cb(k.opaque) } // zeroize:callback-destroy\n}\n",
		},
		{
			name: "callback-destroy-dsed-direct-secret",
			src:  "package ctneg\n//go:noinline\nfunc clearNoop(b []byte) { _ = b }\ntype K struct { cb func(any); opaque any; secret [32]byte }\n//go:noinline\nfunc (k *K) Destroy() {\n\tif k.cb != nil {\n\t\tk.cb(k.opaque) // zeroize:callback-destroy\n\t}\n\tclearNoop(k.secret[:])\n}\n",
		},
		{
			name: "generic-reset-rejected",
			src:  "package ctneg\ntype buf struct { n int }\n//go:noinline\nfunc (b *buf) Reset() { b.n = 0 }\ntype K struct { b *buf }\n//go:noinline\nfunc (k *K) Destroy() { if k.b != nil { k.b.Reset() } }\n",
		},
		{
			name: "range-value-copy-array-bypass",
			src:  "package ctneg\nimport \"runtime\"\n//go:noinline\nfunc Clear32(b *[32]byte) { clear(b[:]); runtime.KeepAlive(b) }\ntype K struct { arr [4][32]byte }\n//go:noinline\nfunc (k *K) Destroy() { for _, v := range k.arr { Clear32(&v) } }\n",
		},
		{
			name: "range-value-copy-slice-array-bypass",
			src:  "package ctneg\nimport \"runtime\"\n//go:noinline\nfunc Clear32(b *[32]byte) { clear(b[:]); runtime.KeepAlive(b) }\ntype K struct { arr [][32]byte }\n//go:noinline\nfunc (k *K) Destroy() { for _, v := range k.arr { Clear32(&v) } }\n",
		},
		{
			name: "destructor-multi-clear-no-short-circuit",
			src:  "package ctneg\nimport \"runtime\"\n//go:noinline\nfunc ClearBytes(b []byte) { clear(b); runtime.KeepAlive(b) }\n//go:noinline\nfunc clearNoop(b []byte) { _ = b }\ntype K struct { a [32]byte; b [32]byte }\n//go:noinline\nfunc (k *K) Destroy() { ClearBytes(k.a[:]); clearNoop(k.b[:]) }\n",
		},
		{
			name: "standalone-noinline-wipe-noop-with-valid-destroy",
			src:  "package ctneg\nimport \"runtime\"\n//go:noinline\nfunc ClearBytes(b []byte) { clear(b); runtime.KeepAlive(b) }\n//go:noinline\nfunc wipeExtra(b []byte) { _ = b }\ntype K struct { a [32]byte }\n//go:noinline\nfunc (k *K) Destroy() { ClearBytes(k.a[:]) }\n",
		},
	}
	for _, tc := range cases {
		files := map[string]string{"neg.go": tc.src}
		if tc.asm != "" {
			files["neg_amd64.s"] = tc.asm
		}
		dir := makeTempModule(t, files)
		var err error
		if tc.name == "cfg-merge-clobbers-zero-reg" {
			err = audit.CheckObjdumpArch(ctx, dir, []string{"."}, "amd64")
		} else {
			err = audit.CheckZeroizeObjdumpArch(ctx, dir, []string{"."}, "amd64")
		}
		if err == nil {
			t.Fatalf("zeroize negative fixture %s unexpectedly passed", tc.name)
		}
	}
}

func TestNegativeMorestackAndArm64Zeroize(t *testing.T) {
	t.Parallel()
	ctx := context.Background()

	dirMutex := makeTempModule(t, map[string]string{
		"neg.go": "package ctneg\nimport \"sync\"\ntype K struct { mu sync.Mutex; destroyed bool }\n//go:noinline\nfunc (k *K) Destroy() { k.mu.Lock(); defer k.mu.Unlock(); k.destroyed = true }\n",
	})
	for _, arch := range []string{"amd64", "arm64"} {
		if err := audit.CheckZeroizeObjdumpArch(ctx, dirMutex, []string{"."}, arch); err == nil || !strings.Contains(err.Error(), "no verified clearing leaf or destructor delegation") {
			t.Fatalf("non-NOSPLIT mutex-locking empty Destroy on %s err = %v, want clearing leaf/delegation error", arch, err)
		}
		if err := audit.CheckObjdumpArch(ctx, dirMutex, []string{"."}, arch); err == nil || !strings.Contains(err.Error(), "does not invoke a verified clearing leaf") {
			t.Fatalf("non-NOSPLIT mutex-locking empty Destroy CheckObjdumpArch on %s err = %v, want clearing leaf error", arch, err)
		}
	}

	arm64Cases := []struct {
		name string
		asm  string
	}{
		{
			name: "arm64-cfg-merge-clobber",
			asm:  "TEXT ·ClearBytes(SB), 4, $0-24\n\tCBNZ R1, target\n\tMOVD ZR, R2\ntarget:\n\tMOVD R2, (R0)\n\tRET\n",
		},
		{
			name: "arm64-r29-frame-store-excluded",
			asm:  "TEXT ·ClearBytes(SB), 4, $16-24\n\tMOVD ZR, 0(R29)\n\tRET\n",
		},
		{
			name: "arm64-ldp-multi-clobber",
			asm:  "TEXT ·ClearBytes(SB), 4, $0-24\n\tMOVD ZR, R2\n\tMOVD ZR, R3\n\tLDP (R0), (R2, R3)\n\tMOVD R2, (R1)\n\tMOVD R3, 8(R1)\n\tRET\n",
		},
		{
			name: "arm64-vld1p-multi-clobber",
			asm:  "TEXT ·ClearBytes(SB), 4, $0-24\n\tVEOR V0.B16, V0.B16, V0.B16\n\tVEOR V1.B16, V1.B16, V1.B16\n\tVEOR V2.B16, V2.B16, V2.B16\n\tVLD1.P 48(R0), [V0.B16, V1.B16, V2.B16]\n\tVST1 [V2.B16], (R1)\n\tRET\n",
		},
	}
	for _, tc := range arm64Cases {
		dir := makeTempModule(t, map[string]string{
			"neg.go":      "package ctneg\nfunc ClearBytes(b []byte)\n",
			"neg_arm64.s": tc.asm,
		})
		if err := audit.CheckObjdumpArch(ctx, dir, []string{"."}, "arm64"); err == nil || !strings.Contains(err.Error(), "zeroing stores eliminated by DSE") {
			t.Fatalf("arm64 negative fixture %s err = %v, want DSE error", tc.name, err)
		}
	}
}

func makeFullUnsafeRepoFixture(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	writeIsoFixture(t, root, "go.mod", "module gosuda.org/pqc\n\ngo 1.26.0\n")
	writeIsoFixture(t, root, "internal/kernels/mvp_unsafe_le_gen.go", "package kernels\nimport \"unsafe\"\nvar _ unsafe.Pointer\n")
	writeIsoFixture(t, root, "internal/slicealias/alias.go", "package slicealias\nimport \"unsafe\"\nvar _ unsafe.Pointer\n")
	writeIsoFixture(t, root, "internal/slicealias/prospective.go", "package slicealias\nfunc P() bool { return false }\n")
	return root
}

func TestNegativeUnsafeAllowlist(t *testing.T) {
	t.Parallel()
	ctx := context.Background()

	dirBad := makeTempModule(t, map[string]string{
		"bad.go": "package ctneg\nimport \"unsafe\"\nfunc P(x *int) unsafe.Pointer { return unsafe.Pointer(x) }\n",
	})
	if err := audit.CheckUnsafeAllowlist(ctx, dirBad); err == nil || !strings.Contains(err.Error(), "unapproved production unsafe") {
		t.Fatalf("unapproved unsafe import err = %v, want allowlist failure", err)
	}

	dirRaw := makeTempModule(t, map[string]string{
		"bad_raw.go": "package ctneg\nimport `unsafe`\nfunc P(x *int) unsafe.Pointer { return unsafe.Pointer(x) }\n",
	})
	if err := audit.CheckUnsafeAllowlist(ctx, dirRaw); err == nil || !strings.Contains(err.Error(), "bad_raw.go") {
		t.Fatalf("raw-string unsafe import err = %v, want allowlist failure", err)
	}

	dirWinTag := makeTempModule(t, map[string]string{
		"ok.go":          "package ctneg\nfunc OK() int { return 1 }\n",
		"bad_windows.go": "//go:build windows\n\npackage ctneg\nimport \"unsafe\"\nfunc W(x *int) unsafe.Pointer { return unsafe.Pointer(x) }\n",
	})
	if err := audit.CheckUnsafeAllowlist(ctx, dirWinTag); err == nil || !strings.Contains(err.Error(), "bad_windows.go") {
		t.Fatalf("windows-tagged unsafe import err = %v, want allowlist failure", err)
	}

	checkUnsafeRepoStale(t, ctx)
}

func checkUnsafeRepoStale(t *testing.T, ctx context.Context) {
	t.Helper()
	baseline := makeFullUnsafeRepoFixture(t)
	if err := audit.CheckUnsafeAllowlist(ctx, baseline); err != nil {
		t.Fatalf("valid full unsafe fixture failed: %v", err)
	}

	staleRoot := makeFullUnsafeRepoFixture(t)
	writeIsoFixture(t, staleRoot, "internal/kernels/mvp_unsafe_le_gen.go", "package kernels\nfunc NoUnsafe() {}\n")
	if err := audit.CheckUnsafeAllowlist(ctx, staleRoot); err == nil || !strings.Contains(err.Error(), "stale allowlist entry") {
		t.Fatalf("stale allowlist err = %v, want stale allowlist entry error", err)
	}
}

func TestNegativeAsmSafety(t *testing.T) {
	t.Parallel()
	ctx := context.Background()

	cases := []struct {
		name    string
		file    string
		goStub  string
		asmSrc  string
		wantSub string
	}{
		{
			name:    "oob-buffer-offset",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tMOVQ dst+0(FP), DI\n\tMOVOU 8(DI), X0\n\tPXOR X0, X0\n\tRET\n",
			wantSub: "exceeds dst buffer limit 16",
		},
		{
			name:    "arm64-lr-zero-rsp-write",
			file:    "bad_arm64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[8]uint64)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $32-8\n\tMOVD dst+0(FP), R0\n\tMOVD ZR, 0(RSP)\n\tRET\n",
			wantSub: "0(RSP) is saved LR",
		},
		{
			name:    "amd64-clobber-g-r14",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tMOVQ dst+0(FP), R14\n\tRET\n",
			wantSub: "clobbers reserved amd64 register R14",
		},
		{
			name:    "amd64-missing-vzeroupper",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[32]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tMOVQ dst+0(FP), DI\n\tVMOVDQU (DI), Y0\n\tVPXOR Y0, Y0, Y0\n\tRET\n",
			wantSub: "without VZEROUPPER",
		},
		{
			name:    "amd64-dirty-x15",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tMOVQ dst+0(FP), DI\n\tMOVOU (DI), X15\n\tRET\n",
			wantSub: "Go zero register X15 non-zero",
		},
		{
			name:    "fp-size-mismatch",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-16\n\tMOVQ dst+0(FP), DI\n\tRET\n",
			wantSub: "Go stub requires 8 arg bytes",
		},
		{
			name:    "forbidden-branch",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tJEQ done\n\tRET\n",
			wantSub: "forbidden branch/call",
		},
		{
			name:    "unwiped-secret-gp",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[8]uint64, b int16)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-10\n\tMOVQ dst+0(FP), DI\n\tMOVWLSX b+8(FP), AX\n\tRET\n",
			wantSub: "secret-bearing GP register(s) unwiped",
		},
		{
			name:    "semicolon-chaining",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tMOVQ dst+0(FP), DI; CALL evil(SB)\n\tRET\n",
			wantSub: "forbidden ';'",
		},
		{
			name:    "unmatched-text-header",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·evil(SB), 0, $0\n\tRET\n",
			wantSub: "malformed or disallowed TEXT header",
		},
		{
			name:    "abiinternal-text-smuggling",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm<ABIInternal>(SB), NOSPLIT, $0-8\n\tRET\n",
			wantSub: "malformed or disallowed TEXT header",
		},
		{
			name:    "raw-byte-directive",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tBYTE $0x90\n\tRET\n",
			wantSub: "forbidden raw machine-code directive BYTE",
		},
		{
			name:    "preprocessor-define",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "#define EVIL RET\nTEXT ·kAsm(SB), NOSPLIT, $0-8\n\tRET\n",
			wantSub: "forbidden preprocessor directive",
		},
		{
			name:    "inline-label",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tloop: XORQ AX, AX\n\tRET\n",
			wantSub: "contains branch label",
		},
		{
			name:    "indexed-addressing",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tMOVQ dst+0(FP), DI\n\tMOVOU (DI)(AX*8), X0\n\tPXOR X0, X0\n\tRET\n",
			wantSub: "unsupported parenthesized operand",
		},
		{
			name:    "unparsed-named-stack-ref",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $16-8\n\tMOVQ x+0(SP), AX\n\tXORQ AX, AX\n\tRET\n",
			wantSub: "unsupported parenthesized operand",
		},
		{
			name:    "stale-ptr-add-reg",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tMOVQ dst+0(FP), DI\n\tADDQ AX, DI\n\tMOVOU (DI), X0\n\tPXOR X0, X0\n\tRET\n",
			wantSub: "dereferences untracked pointer register DI",
		},
		{
			name:    "stale-ptr-load-overwrite",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst, src *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-16\n\tMOVQ dst+0(FP), DI\n\tMOVQ src+8(FP), SI\n\tMOVQ (SI), DI\n\tMOVOU (DI), X0\n\tPXOR X0, X0\n\tXORQ DI, DI\n\tRET\n",
			wantSub: "dereferences untracked pointer register DI",
		},
		{
			name:    "post-ret-wipe",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tMOVQ dst+0(FP), DI\n\tMOVOU (DI), X0\n\tRET\n\tPXOR X0, X0\n",
			wantSub: "left dirty vector register(s) at RET",
		},
		{
			name:    "unreachable-inst-after-ret",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tRET\n\tXORQ AX, AX\n",
			wantSub: "unreachable instruction after RET",
		},
		{
			name:    "unallowed-opcode",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tSYSCALL\n\tRET\n",
			wantSub: "unallowed amd64 opcode SYSCALL",
		},
		{
			name:    "fp-write-destination",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tMOVQ AX, dst+0(FP)\n\tRET\n",
			wantSub: "forbidden write to FP operand",
		},
		{
			name:    "c-block-comment-with-data",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "DATA ·c<>+0(SB)/8, $1 /* evil\nGLOBL ·c<>(SB), RODATA, $8\nTEXT ·kAsm(SB), NOSPLIT, $0-8\n\tRET /*/ \n",
			wantSub: "forbidden C block comment delimiter",
		},
		{
			name:    "malformed-data-trailing-token",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "DATA ·c<>+0(SB)/8, $1 JUNK\nGLOBL ·c<>(SB), RODATA, $8\nTEXT ·kAsm(SB), NOSPLIT, $0-8\n\tRET\n",
			wantSub: "malformed or disallowed DATA/GLOBL directive",
		},
		{
			name:    "malformed-globl-trailing-token",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "DATA ·c<>+0(SB)/8, $1\nGLOBL ·c<>(SB), RODATA, $8 JUNK\nTEXT ·kAsm(SB), NOSPLIT, $0-8\n\tRET\n",
			wantSub: "malformed or disallowed DATA/GLOBL directive",
		},
		{
			name:    "fp-ptr-load-via-addq",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(p *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tADDQ p+0(FP), DI\n\tMOVOU (DI), X0\n\tPXOR X0, X0\n\tRET\n",
			wantSub: "pointer FP load +0(FP) requires full-width MOVQ",
		},
		{
			name:    "fp-scalar-overwide-read",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(a int16, b uint64)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-16\n\tMOVQ a+0(FP), AX\n\tXORQ AX, AX\n\tRET\n",
			wantSub: "scalar FP load +0(FP) width 8 exceeds parameter a size 2",
		},
		{
			name:    "sb-rodata-ptr-via-addq",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "DATA ·rodata<>+0(SB)/8, $1\nGLOBL ·rodata<>(SB), RODATA, $8\nTEXT ·kAsm(SB), NOSPLIT, $0-8\n\tADDQ $·rodata<>(SB), AX\n\tRET\n",
			wantSub: "RODATA address load requires LEAQ, got ADDQ",
		},
		{
			name:    "amd64-clobber-sp",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $16-8\n\tADDQ $16, SP\n\tRET\n",
			wantSub: "clobbers reserved amd64 register SP",
		},
		{
			name:    "arm64-clobber-g",
			file:    "bad_arm64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tMOVD ZR, g\n\tRET\n",
			wantSub: "clobbers reserved arm64 register g",
		},
		{
			name:    "arm64-clobber-lr",
			file:    "bad_arm64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tMOVD ZR, LR\n\tRET\n",
			wantSub: "clobbers reserved arm64 register LR",
		},
		{
			name:    "amd64-clobber-r14l-subreg",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tMOVQ dst+0(FP), DI\n\tMOVOU (DI), X0\n\tVMOVD X0, R14L\n\tPXOR X0, X0\n\tRET\n",
			wantSub: "clobbers reserved amd64 register R14L",
		},
		{
			name:    "arm64-postinc-rsp",
			file:    "bad_arm64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $32-8\n\tVLD1.P 16(RSP), [V0.B16]\n\tVEOR V0.B16, V0.B16, V0.B16\n\tRET\n",
			wantSub: "post-increment VLD1.P mutates reserved stack pointer RSP",
		},
		{
			name:    "amd64-vmovq-vec-to-gp-unwiped",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tMOVQ dst+0(FP), DI\n\tMOVOU (DI), X0\n\tVMOVQ X0, AX\n\tPXOR X0, X0\n\tRET\n",
			wantSub: "secret-bearing GP register(s) unwiped at RET: AX",
		},
		{
			name:    "arm64-fmovd-vec-to-gp-unwiped",
			file:    "bad_arm64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tMOVD dst+0(FP), R0\n\tFMOVD 0(R0), F0\n\tFMOVD F0, R5\n\tVEOR V0.B16, V0.B16, V0.B16\n\tRET\n",
			wantSub: "secret-bearing GP register(s) unwiped at RET: R5",
		},
		{
			name:    "arm64-vmov-vec-to-gp-unwiped",
			file:    "bad_arm64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tMOVD dst+0(FP), R0\n\tVLD1 (R0), [V0.D2]\n\tVMOV V0.D[0], R5\n\tVEOR V0.B16, V0.B16, V0.B16\n\tRET\n",
			wantSub: "secret-bearing GP register(s) unwiped at RET: R5",
		},
		{
			name:    "amd64-subreg-clobbers-ptr",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tMOVQ dst+0(FP), R8\n\tMOVOU (R8), X0\n\tVMOVD X0, R8L\n\tMOVOU (R8), X1\n\tPXOR X0, X0\n\tPXOR X1, X1\n\tXORQ R8, R8\n\tRET\n",
			wantSub: "dereferences untracked pointer register R8",
		},
		{
			name:    "amd64-subreg-vmovd-unwiped",
			file:    "bad_amd64.s",
			goStub:  "package ctneg\nfunc kAsm(dst *[16]byte)\n",
			asmSrc:  "TEXT ·kAsm(SB), NOSPLIT, $0-8\n\tMOVQ dst+0(FP), DI\n\tMOVOU (DI), X0\n\tVMOVD X0, R8L\n\tPXOR X0, X0\n\tRET\n",
			wantSub: "secret-bearing GP register(s) unwiped at RET: R8",
		},
	}
	for _, tc := range cases {
		dir := makeTempModule(t, map[string]string{
			"stub.go": tc.goStub,
			tc.file:   tc.asmSrc,
		})
		err := audit.CheckAsmSafety(ctx, dir)
		if err == nil || !strings.Contains(err.Error(), tc.wantSub) {
			t.Fatalf("CheckAsmSafety negative fixture %s err = %v, want substring %q", tc.name, err, tc.wantSub)
		}
	}
}

func TestNegativeZeroizeEmptyPkgFailsClosed(t *testing.T) {
	t.Parallel()
	ctx := context.Background()
	dir := makeTempModule(t, map[string]string{
		"empty.go": "package ctneg\nfunc Add(a, b int) int { return a + b }\n",
	})
	if err := audit.CheckZeroizeObjdumpArch(ctx, dir, []string{"."}, "amd64"); err == nil || !strings.Contains(err.Error(), "matched 0 destructors or clearing leaves") {
		t.Fatalf("empty zeroize pkg err = %v, want fail-closed 0 destructors error", err)
	}
}
