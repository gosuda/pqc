package audit

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const isolationWorkspaceFixture = `go 1.27.0

use (
	.
	./test/diffuzz
	./tools/ctaudit
	./tools/go2lean
	./tools/pqcgen
	./tools/pqctv
)
`

func TestWorkspaceIsolation(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOPROXY", "off")
	for _, tc := range []struct {
		name, work, sum, want string
	}{
		{name: "isolated", work: isolationWorkspaceFixture},
		{name: "unexpected use", work: strings.Replace(isolationWorkspaceFixture, "./test/diffuzz", "./test/wycheproof", 1), want: "unexpected workspace module"},
		{name: "missing use", work: strings.Replace(isolationWorkspaceFixture, "\t./test/diffuzz\n", "", 1), want: "exactly 6 workspace modules"},
		{name: "duplicate use", work: isolationWorkspaceFixture + "use .\n", want: "duplicate go.work use"},
		{name: "normalized duplicate use", work: strings.Replace(isolationWorkspaceFixture, "./test/diffuzz", "./", 1), want: "duplicate go.work use"},
		{name: "replace", work: isolationWorkspaceFixture + "replace example.org/module => ./test/diffuzz\n", want: "replace directives"},
		{name: "godebug", work: isolationWorkspaceFixture + "godebug default=go1.27\n", want: "godebug directives"},
		{name: "godebug block", work: isolationWorkspaceFixture + "godebug (\n\tdefault=go1.27\n\tfips140=on\n)\n", want: "godebug directives"},
		{name: "circl checksum", work: isolationWorkspaceFixture, sum: "github.com/cloudflare/circl v1.0.0 h1:unused\n", want: "go.work.sum contains isolated dependency github.com/cloudflare/circl"},
		{name: "wycheproof checksum", work: isolationWorkspaceFixture, sum: "github.com/c2sp/wycheproof\tv0.0.0/go.mod h1:unused\n", want: "go.work.sum contains isolated dependency github.com/c2sp/wycheproof"},
		{name: "external provider harness", work: isolationWorkspaceFixture, sum: "gosuda.org/pqc/test/interop40 v0.0.0 h1:unused\n", want: "go.work.sum contains isolated dependency gosuda.org/pqc/test/interop40"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root := newIsolationWorkspaceFixture(t)
			writeIsolationFile(t, root, "go.work", tc.work)
			writeIsolationFile(t, root, "go.work.sum", tc.sum)
			wantIsolationError(t, checkWorkspaceIsolation(t.Context(), root), tc.want)
		})
	}

	for _, rel := range []string{"go.work", "go.work.sum", "test/circlinterop", "test/wycheproof", "test/interop40"} {
		t.Run("missing/"+rel, func(t *testing.T) {
			root := newIsolationWorkspaceFixture(t)
			if err := os.RemoveAll(filepath.Join(root, rel)); err != nil {
				t.Fatal(err)
			}
			wantIsolationError(t, checkWorkspaceIsolation(t.Context(), root), rel)
		})
		t.Run("symlink/"+rel, func(t *testing.T) {
			root := newIsolationWorkspaceFixture(t)
			path := filepath.Join(root, rel)
			if err := os.Rename(path, path+".real"); err != nil {
				t.Fatal(err)
			}
			linkIsolationPath(t, path+".real", path)
			want := "not a regular file"
			if strings.HasPrefix(rel, "test/") {
				want = "not a directory"
			}
			wantIsolationError(t, checkWorkspaceIsolation(t.Context(), root), want)
		})
	}

	t.Run("tool dependency absent from workspace checksum", func(t *testing.T) {
		root := newIsolationWorkspaceFixture(t)
		writeIsolationFile(t, root, "tools/pqcgen/go.mod", `module example.org/tools/pqcgen

go 1.27.0
require github.com/c2sp/wycheproof v0.0.0
replace github.com/c2sp/wycheproof => ../../test/wycheproof
`)
		writeIsolationFile(t, root, "test/wycheproof/go.mod", "module github.com/c2sp/wycheproof\n\ngo 1.27.0\n")
		wantIsolationError(t, checkWorkspaceIsolation(t.Context(), root), "workspace depends on isolated module github.com/c2sp/wycheproof")
	})
	t.Run("empty external module", func(t *testing.T) {
		root := newIsolationWorkspaceFixture(t)
		goFile := filepath.Join(root, "test/wycheproof/vectors_test.go")
		if err := os.Remove(goFile); err != nil {
			t.Fatal(err)
		}
		wantIsolationError(t, checkWorkspaceIsolation(t.Context(), root), "contains no Go files")
	})
	t.Run("deep experimental import", func(t *testing.T) {
		root := newIsolationWorkspaceFixture(t)
		writeIsolationFile(t, root, "test/circlinterop/internal/checks/bad_test.go", "package checks\nimport _ `gosuda.org/pqc/sign/exp/fndsa`\n")
		wantIsolationError(t, checkWorkspaceIsolation(t.Context(), root), "imports forbidden gosuda.org/pqc/sign/exp/fndsa")
	})
	t.Run("excluded external directories", func(t *testing.T) {
		root := newIsolationWorkspaceFixture(t)
		for _, rel := range []string{".git", "internal/testdata"} {
			writeIsolationFile(t, root, "test/wycheproof/"+rel+"/ignored.go", "package ignored\nimport _ `gosuda.org/pqc/sign/exp/fndsa`\n")
		}
		wantIsolationError(t, checkWorkspaceIsolation(t.Context(), root), "")
	})
	t.Run("nested external symlink", func(t *testing.T) {
		root := newIsolationWorkspaceFixture(t)
		linkIsolationPath(t, t.TempDir(), filepath.Join(root, "test/wycheproof/internal"))
		wantIsolationError(t, checkWorkspaceIsolation(t.Context(), root), "symbolic link")
	})
}

func TestKATSourceIsolation(t *testing.T) {
	t.Parallel()
	const suffix = "//go:build pqckat\n\n// Package pqc documents the build-specific file.\npackage pqc\n"
	for _, tc := range []struct {
		name, rel, source, want string
	}{
		{name: "KAT Go file", rel: "seed_pqckat.go", source: suffix + "func NewForKAT() {}\n"},
		{name: "build tag before package doc", rel: "interop.go", source: "//go:build go1.27\n\n// Package pqc documents the interop file.\npackage pqc\n"},
		{name: "KAT Go test", rel: "seed_pqckat_test.go", source: suffix + "func init() {}\nvar x int\n"},
		{name: "compound", rel: "seed_pqckat.go", source: "//go:build pqckat && linux\n\npackage pqc\n", want: "must have exactly"},
		{name: "parenthesized", rel: "seed_pqckat.go", source: "//go:build (pqckat)\n\npackage pqc\n", want: "must have exactly"},
		{name: "duplicate", rel: "seed_pqckat.go", source: "//go:build pqckat\n//go:build pqckat\n\npackage pqc\n", want: "must have exactly"},
		{name: "legacy", rel: "seed_pqckat.go", source: "//go:build pqckat\n// +build pqckat\n\npackage pqc\n", want: "must have exactly"},
		{name: "malformed", rel: "seed_pqckat.go", source: "//go:build pqckat ||\n\npackage pqc\n", want: "invalid build directive"},
		{name: "not standalone", rel: "seed_pqckat.go", source: "/* */ //go:build pqckat\n\npackage pqc\n", want: "MatchFile"},
		{name: "attached tag", rel: "seed_pqckat.go", source: "//go:build pqckat\n// Package pqc has no separating blank line.\npackage pqc\n", want: "separated from the package clause"},
		{name: "BOM before inline comment", rel: "seed_pqckat.go", source: "\uFEFF/* */ " + suffix, want: "MatchFile"},
		{name: "ignored filename", rel: "_seed_pqckat.go", source: suffix, want: "MatchFile"},
		{name: "init", rel: "seed_pqckat.go", source: suffix + "func init() {}\n", want: "func init"},
		{name: "blank var", rel: "seed_pqckat.go", source: suffix + "var _ = sideEffect()\nfunc sideEffect() int { return 1 }\n", want: "package-level var"},
		{name: "plain tagged Go", rel: "seed.go", source: "//go:build linux || (amd64 && !pqckat)\n\npackage pqc\n", want: "pqckat build tag"},
		{name: "plain attached legacy tag", rel: "seed.go", source: "// +build pqckat\npackage pqc\n", want: "pqckat build tag"},
		{name: "ForKAT function and nested spec", rel: "internal/spec/seed.go", source: "package spec\nfunc NewForKAT() {}\n", want: "declares NewForKAT"},
		{name: "ForKAT method", rel: "seed.go", source: "package pqc\ntype key struct{}\nfunc (key) NewForKAT() {}\n", want: "declares NewForKAT"},
		{name: "assembly BOM and block comment", rel: "seed.s", source: "\uFEFF/* header\n*/\n//go:build linux || !pqckat\n\nTEXT name(SB),$0\n", want: "pqckat build tag in assembly"},
		{name: "assembly legacy after block comment", rel: "seed.s", source: "/* header */ // +build pqckat\n\nTEXT name(SB),$0\n", want: "pqckat build tag in assembly"},
		{name: "assembly malformed directive", rel: "seed.s", source: "//go:build pqckat &&\n\nTEXT name(SB),$0\n", want: "invalid build directive"},
		{name: "assembly non-header mention", rel: "seed.s", source: "/* //go:build pqckat */\n#include \"textflag.h\"\n//go:build pqckat\n"},
		{name: "top-level spec", rel: "spec/example.go", source: "package spec\nfunc NewForKAT() {}\n"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			root := t.TempDir()
			writeIsolationFile(t, root, tc.rel, tc.source)
			wantIsolationError(t, checkKATIsolation(t.Context(), root), tc.want)
		})
	}
}

func TestKATIsolationRejectsLinks(t *testing.T) {
	t.Parallel()
	for _, rel := range []string{"go.mod", "nested/go.mod", "link.go", "linked-dir"} {
		t.Run(rel, func(t *testing.T) {
			t.Parallel()
			root := t.TempDir()
			target := t.TempDir()
			if rel != "linked-dir" {
				writeIsolationFile(t, target, "file", "module example.org/untrusted\n\ngo 1.27.0\n")
				target = filepath.Join(target, "file")
			}
			path := filepath.Join(root, rel)
			linkIsolationPath(t, target, path)
			if rel == "go.mod" {
				wantIsolationError(t, CheckModuleIsolation(t.Context(), root), "go.mod is not a regular file")
				return
			}
			wantIsolationError(t, checkKATIsolation(t.Context(), root), rel)
		})
	}
	t.Run("regular nested module excluded", func(t *testing.T) {
		t.Parallel()
		root := t.TempDir()
		writeIsolationFile(t, root, "nested/go.mod", "module example.org/nested\n\ngo 1.27.0\n")
		writeIsolationFile(t, root, "nested/payload.go", "package nested\nfunc NewForKAT() {}\n")
		wantIsolationError(t, checkKATIsolation(t.Context(), root), "")
	})
}

func TestTaggedPackageIsolation(t *testing.T) {
	t.Setenv("GOPROXY", "off")
	t.Setenv("GOFLAGS", "-modfile=nonexistent.mod")
	t.Setenv("GOEXPERIMENT", "nonexistent")
	t.Setenv("CGO_ENABLED", "1")
	for _, tc := range []struct {
		name, file, pkg, imp, want string
	}{
		{"experimental imports", "seed_pqckat.go", "pqc", "gosuda.org/pqc/sign/exp/fndsa", "depends on forbidden gosuda.org/pqc/sign/exp/fndsa"},
		{"experimental test imports", "seed_pqckat_test.go", "pqc", "gosuda.org/pqc/sign/exp/fndsa", "depends on forbidden gosuda.org/pqc/sign/exp/fndsa"},
		{"experimental external test imports", "seed_pqckat_test.go", "pqc_test", "gosuda.org/pqc/sign/exp/fndsa", "depends on forbidden gosuda.org/pqc/sign/exp/fndsa"},
		{"KEM fixture imports", "seed_pqckat.go", "pqc", "gosuda.org/pqc/internal/kemtest", "depends on forbidden gosuda.org/pqc/internal/kemtest"},
		{"ACVP fixture imports", "seed_pqckat.go", "pqc", "gosuda.org/pqc/internal/acvptest", "depends on forbidden gosuda.org/pqc/internal/acvptest"},
		{"testing in production deps", "seed_pqckat.go", "pqc", "testing", "depends on forbidden testing"},
		{"stateful helper in production", "seed_pqckat.go", "pqc", "gosuda.org/pqc/sign/stateful/statefultest", "depends on forbidden gosuda.org/pqc/sign/stateful/statefultest"},
		{"testing in test imports", "seed_pqckat_test.go", "pqc", "testing", ""},
		{"testing in external test imports", "seed_pqckat_test.go", "pqc_test", "testing", ""},
		{"baseline dependency", "sealbox/seed_pqckat.go", "sealbox", "gosuda.org/pqc/kem/frodo", "baseline package gosuda.org/pqc/sealbox depends on forbidden gosuda.org/pqc/kem/frodo"},
		{"x/crypto import", "seed_pqckat.go", "pqc", "golang.org/x/crypto/other", "imports disallowed x/crypto package \"golang.org/x/crypto/other\""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root := t.TempDir()
			writeTaggedPackageFixture(t, root, tc.imp)
			if tc.pkg == "sealbox" {
				writeIsolationFile(t, root, "sealbox/sealbox.go", "package sealbox\n")
			}
			writeIsolationFile(t, root, tc.file, "//go:build pqckat\n\npackage "+tc.pkg+"\nimport _ \""+tc.imp+"\"\n")
			wantIsolationError(t, checkListedPackages(t.Context(), root, "", true), "")
			if tc.want != "" {
				// Root violations must be reported even if the tool modules are absent.
				wantIsolationError(t, checkPackageIsolationRules(t.Context(), root), tc.want)
				return
			}
			wantIsolationError(t, checkListedPackages(t.Context(), root, "pqckat", true), "")
		})
	}
}

func writeTaggedPackageFixture(t *testing.T, root, imp string) {
	t.Helper()
	mod := "module gosuda.org/pqc\n\ngo 1.27.0\n"
	if imp == "golang.org/x/crypto/other" {
		mod += "\nrequire golang.org/x/crypto v0.0.0\nreplace golang.org/x/crypto => ./fixtures/crypto\n"
		writeIsolationFile(t, root, "fixtures/crypto/go.mod", "module golang.org/x/crypto\n\ngo 1.27.0\n")
		writeIsolationFile(t, root, "fixtures/crypto/other/other.go", "package other\n")
	}
	writeIsolationFile(t, root, "go.mod", mod)
	writeIsolationFile(t, root, "pqc.go", "package pqc\n")
	writeIsolationFile(t, root, "cgo.go", "package pqc\nimport \"C\"\nimport _ \"testing\"\n")
	writeIsolationFile(t, root, "sign/exp/internal/sigtest/sigtest.go", "package sigtest\nimport _ \"testing\"\n")
	writeIsolationFile(t, root, "sign/stateful/statefultest/conformance.go", "package statefultest\nimport _ \"testing\"\n")
	writeIsolationFile(t, root, "internal/kemtest/kemtest.go", "package kemtest\n")
	writeIsolationFile(t, root, "internal/acvptest/acvptest.go", "package acvptest\n")
	writeIsolationFile(t, root, "kem/frodo/frodo.go", "package frodo\n")
	writeIsolationFile(t, root, "sign/exp/fndsa/fndsa.go", "package fndsa\n")
}

func TestTaggedRuntimeModuleIsolation(t *testing.T) {
	t.Setenv("GOPROXY", "off")
	root := t.TempDir()
	writeIsolationFile(t, root, "go.mod", `module gosuda.org/pqc

go 1.27.0

require (
	golang.org/x/sys v0.0.0
	example.org/thirdparty v0.0.0 // indirect
)
replace golang.org/x/sys => ./fixtures/sys
replace example.org/thirdparty => ./fixtures/thirdparty
`)
	writeIsolationFile(t, root, "pqc.go", "package pqc\n")
	writeIsolationFile(t, root, "seed_pqckat.go", "//go:build pqckat\n\npackage pqc\nimport _ \"golang.org/x/sys\"\n")
	writeIsolationFile(t, root, "fixtures/sys/go.mod", "module golang.org/x/sys\n\ngo 1.27.0\n\nrequire example.org/thirdparty v0.0.0\n")
	writeIsolationFile(t, root, "fixtures/sys/sys.go", "package sys\nimport _ \"example.org/thirdparty\"\n")
	writeIsolationFile(t, root, "fixtures/thirdparty/go.mod", "module example.org/thirdparty\n\ngo 1.27.0\n")
	writeIsolationFile(t, root, "fixtures/thirdparty/thirdparty.go", "package thirdparty\n")
	wantIsolationError(t, checkRootRuntimeDepModules(t.Context(), root, ""), "")
	wantIsolationError(t, checkRootRuntimeModules(t.Context(), root), "unexpected root runtime dep module \"example.org/thirdparty\"")
}

func newIsolationWorkspaceFixture(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	writeIsolationFile(t, root, "go.work", isolationWorkspaceFixture)
	writeIsolationFile(t, root, "go.work.sum", "")
	for _, dir := range workspaceModules {
		name := filepath.ToSlash(filepath.Join("example.org/pqc", dir))
		writeIsolationFile(t, root, filepath.Join(dir, "go.mod"), "module "+name+"\n\ngo 1.27.0\n")
	}
	writeIsolationFile(t, root, "test/circlinterop/circl_test.go", "package circlinterop\n")
	writeIsolationFile(t, root, "test/wycheproof/vectors_test.go", "package wycheproof\n")
	writeIsolationFile(t, root, "test/interop40/main.go", "package main\n")
	return root
}

func writeIsolationFile(t *testing.T, root, rel, content string) {
	t.Helper()
	path := filepath.Join(root, rel)
	if err := os.MkdirAll(filepath.Dir(path), 0o750); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, []byte(content), 0o600); err != nil {
		t.Fatal(err)
	}
}

func linkIsolationPath(t *testing.T, target, path string) {
	t.Helper()
	if err := os.MkdirAll(filepath.Dir(path), 0o750); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(target, path); err != nil {
		t.Fatal(err)
	}
}

func wantIsolationError(t *testing.T, err error, want string) {
	t.Helper()
	if want == "" {
		if err != nil {
			t.Fatalf("isolation failed: %v", err)
		}
	} else if err == nil || !strings.Contains(err.Error(), want) {
		t.Fatalf("isolation error = %v, want %q", err, want)
	}
}
