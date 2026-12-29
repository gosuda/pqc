package audit

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestDITRepoPasses(t *testing.T) {
	t.Parallel()
	ctx := context.Background()
	root := filepath.Join("..", "..", "..")
	if err := CheckDIT(ctx, root); err != nil {
		t.Fatalf("CheckDIT failed on repo: %v", err)
	}
}

func createValidDITFixture(t *testing.T) string {
	t.Helper()
	dir := t.TempDir()
	const mod = "example.com/ditfixture"
	writeDITFixtureFile(t, dir, "go.mod", "module "+mod+"\n\ngo 1.26.0\n")
	writeDITFixtureFile(t, dir, "verify/gobra/manifest.json", `{
  "schema_version": 1,
  "targets": [
    {
      "id": "internal_slicealias",
      "pkg": "`+mod+`/internal/slicealias",
      "shard": "core",
      "module": "`+mod+`",
      "files": ["internal/slicealias/prospective.go"],
      "entrypoints": []
    },
    {
      "id": "stateful_statecore",
      "pkg": "`+mod+`/sign/stateful/internal/statecore",
      "shard": "stateful",
      "module": "`+mod+`",
      "files": ["sign/stateful/internal/statecore/reservation_core.go"],
      "entrypoints": []
    }
  ]
}
`)
	writeDITFixtureFile(t, dir, "internal/secretmem/secret_fallback.go", `//go:build !(goexperiment.runtimesecret && linux && (amd64 || arm64))

package secretmem

import "crypto/subtle"

func Do(fn func()) {
	subtle.WithDataIndependentTiming(fn)
}
`)
	writeDITFixtureFile(t, dir, "internal/secretmem/secret_linux.go", `//go:build goexperiment.runtimesecret && linux && (amd64 || arm64)

package secretmem

import (
	"crypto/subtle"
	"runtime/secret"
)

func Do(fn func()) {
	secret.Do(func() {
		subtle.WithDataIndependentTiming(fn)
	})
}
`)
	for _, relPkg := range ditRequiredPkgs {
		pkgName := filepath.Base(relPkg)
		src := "package " + pkgName + "\n\nimport \"" + mod + "/internal/secretmem\"\n\nfunc Run() { secretmem.Do(func() {}) }\n"
		writeDITFixtureFile(t, dir, relPkg+"/op.go", src)
	}
	return dir
}

func writeDITFixtureFile(t *testing.T, root, rel, content string) {
	t.Helper()
	full := filepath.Join(root, filepath.FromSlash(rel))
	if err := os.MkdirAll(filepath.Dir(full), 0o750); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(full, []byte(content), 0o600); err != nil {
		t.Fatal(err)
	}
}

func TestDITNegativeMissingWithDataIndependentTiming(t *testing.T) {
	t.Parallel()
	ctx := context.Background()

	// Baseline fixture must pass first (non-vacuous).
	base := createValidDITFixture(t)
	if err := CheckDIT(ctx, base); err != nil {
		t.Fatalf("baseline valid DIT fixture failed: %v", err)
	}

	cases := []struct {
		name    string
		rel     string
		content string
		wantSub string
	}{
		{
			name: "missing WithDataIndependentTiming in fallback",
			rel:  "internal/secretmem/secret_fallback.go",
			content: `//go:build !(goexperiment.runtimesecret && linux && (amd64 || arm64))

package secretmem

import "crypto/subtle"

var _ = subtle.ConstantTimeByteEq

func Do(fn func()) {
	fn()
}
`,
			wantSub: "WithDataIndependentTiming",
		},
		{
			name: "conditional WithDataIndependentTiming in fallback",
			rel:  "internal/secretmem/secret_fallback.go",
			content: `//go:build !(goexperiment.runtimesecret && linux && (amd64 || arm64))

package secretmem

import "crypto/subtle"

var enabled bool

func Do(fn func()) {
	if enabled {
		subtle.WithDataIndependentTiming(fn)
	}
}
`,
			wantSub: "unconditionally invoke",
		},
		{
			name: "missing secret.Do wrapper in secret_linux",
			rel:  "internal/secretmem/secret_linux.go",
			content: `//go:build goexperiment.runtimesecret && linux && (amd64 || arm64)

package secretmem

import (
	"crypto/subtle"
	"runtime/secret"
)

var _ = secret.Do

func Do(fn func()) {
	subtle.WithDataIndependentTiming(fn)
}
`,
			wantSub: "secret.Do",
		},
		{
			name: "wrong build constraint in secret_linux",
			rel:  "internal/secretmem/secret_linux.go",
			content: `//go:build linux && amd64

package secretmem

import (
	"crypto/subtle"
	"runtime/secret"
)

func Do(fn func()) {
	secret.Do(func() {
		subtle.WithDataIndependentTiming(fn)
	})
}
`,
			wantSub: "//go:build constraint",
		},
		{
			name: "for loop before WithDataIndependentTiming in fallback",
			rel:  "internal/secretmem/secret_fallback.go",
			content: `//go:build !(goexperiment.runtimesecret && linux && (amd64 || arm64))

package secretmem

import "crypto/subtle"

func Do(fn func()) {
	for i := 0; i < 1; i++ {
		return
	}
	subtle.WithDataIndependentTiming(fn)
}
`,
			wantSub: "unconditionally invoke",
		},
		{
			name: "range loop before WithDataIndependentTiming in fallback",
			rel:  "internal/secretmem/secret_fallback.go",
			content: `//go:build !(goexperiment.runtimesecret && linux && (amd64 || arm64))

package secretmem

import "crypto/subtle"

func Do(fn func()) {
	for range 1 {
		return
	}
	subtle.WithDataIndependentTiming(fn)
}
`,
			wantSub: "unconditionally invoke",
		},
		{
			name: "reassign fn before WithDataIndependentTiming in fallback",
			rel:  "internal/secretmem/secret_fallback.go",
			content: `//go:build !(goexperiment.runtimesecret && linux && (amd64 || arm64))

package secretmem

import "crypto/subtle"

func Do(fn func()) {
	fn = func() {}
	subtle.WithDataIndependentTiming(fn)
}
`,
			wantSub: "unconditionally invoke",
		},
		{
			name: "reassign fn before secret.Do in secret_linux",
			rel:  "internal/secretmem/secret_linux.go",
			content: `//go:build goexperiment.runtimesecret && linux && (amd64 || arm64)

package secretmem

import (
	"crypto/subtle"
	"runtime/secret"
)

func Do(fn func()) {
	fn = func() {}
	secret.Do(func() {
		subtle.WithDataIndependentTiming(fn)
	})
}
`,
			wantSub: "unconditionally wrap",
		},
	}

	for _, tc := range cases {
		dir := createValidDITFixture(t)
		writeDITFixtureFile(t, dir, tc.rel, tc.content)
		if err := CheckDIT(ctx, dir); err == nil || !strings.Contains(err.Error(), tc.wantSub) {
			t.Fatalf("%s: err = %v, want substring %q", tc.name, err, tc.wantSub)
		}
	}
}

func TestDITNegativeMissingRequiredPackageCall(t *testing.T) {
	t.Parallel()
	ctx := context.Background()
	dir := createValidDITFixture(t)
	writeDITFixtureFile(t, dir, "kem/mlkem/op.go", "package mlkem\n\nfunc Run() {}\n")
	err := CheckDIT(ctx, dir)
	if err == nil || !strings.Contains(err.Error(), "kem/mlkem") || !strings.Contains(err.Error(), "0 non-test calls") {
		t.Fatalf("missing secretmem.Do in kem/mlkem err = %v, want kem/mlkem 0 non-test calls error", err)
	}
}

func TestDITNegativeForbiddenInStrictFuncAndGobraFiles(t *testing.T) {
	t.Parallel()
	ctx := context.Background()

	// 1. secretmem.Do inside a //ct:strict function must fail.
	dirStrict := createValidDITFixture(t)
	writeDITFixtureFile(t, dirStrict, "kem/mlkem/strict_bad.go", `package mlkem

import "example.com/ditfixture/internal/secretmem"

//ct:strict
//go:noinline
func BadStrictLeaf() {
	secretmem.Do(func() {})
}
`)
	if err := CheckDIT(ctx, dirStrict); err == nil || !strings.Contains(err.Error(), "//ct:strict") {
		t.Fatalf("secretmem.Do in //ct:strict err = %v, want //ct:strict error", err)
	}

	// 2. secretmem.Do inside *_core_verified.go must fail.
	dirVerified := createValidDITFixture(t)
	writeDITFixtureFile(t, dirVerified, "internal/boxaead/frame_core_verified.go", `package boxaead

import "example.com/ditfixture/internal/secretmem"

func BadCore() {
	secretmem.Do(func() {})
}
`)
	if err := CheckDIT(ctx, dirVerified); err == nil || !strings.Contains(err.Error(), "Gobra core file") {
		t.Fatalf("secretmem.Do in *_core_verified.go err = %v, want Gobra core file error", err)
	}

	// 3. secretmem.Do inside statemachine_core.go must fail.
	dirSM := createValidDITFixture(t)
	writeDITFixtureFile(t, dirSM, "cascade/statemachine_core.go", `package cascade

import "example.com/ditfixture/internal/secretmem"

func BadSM() {
	secretmem.Do(func() {})
}
`)
	if err := CheckDIT(ctx, dirSM); err == nil || !strings.Contains(err.Error(), "Gobra core file") {
		t.Fatalf("secretmem.Do in statemachine_core.go err = %v, want Gobra core file error", err)
	}
}

func TestDITNegativeManifestGobraAndDotImports(t *testing.T) {
	t.Parallel()
	ctx := context.Background()

	// 1. secretmem.Do inside manifest-listed Gobra files without core_verified filename must fail.
	for _, rel := range []string{
		"internal/slicealias/prospective.go",
		"sign/stateful/internal/statecore/reservation_core.go",
	} {
		dirManifest := createValidDITFixture(t)
		pkg := filepath.Base(filepath.Dir(rel))
		writeDITFixtureFile(t, dirManifest, rel, "package "+pkg+"\n\nimport \"example.com/ditfixture/internal/secretmem\"\n\nfunc BadManifestCore() {\n\tsecretmem.Do(func() {})\n}\n")
		if err := CheckDIT(ctx, dirManifest); err == nil || !strings.Contains(err.Error(), "Gobra core file") {
			t.Fatalf("secretmem.Do in manifest Gobra file %s err = %v, want Gobra core file error", rel, err)
		}
	}

	// 2. Dot-import of secretmem in Gobra core file must fail.
	dirDotGobra := createValidDITFixture(t)
	writeDITFixtureFile(t, dirDotGobra, "internal/slicealias/prospective.go", `package slicealias

import . "example.com/ditfixture/internal/secretmem"

func BadDotGobra() {
	Do(func() {})
}
`)
	if err := CheckDIT(ctx, dirDotGobra); err == nil || !strings.Contains(err.Error(), "forbidden dot-import") {
		t.Fatalf("dot-import in Gobra core file err = %v, want forbidden dot-import error", err)
	}

	// 3. Dot-import of secretmem in //ct:strict file must fail.
	dirDotStrict := createValidDITFixture(t)
	writeDITFixtureFile(t, dirDotStrict, "kem/mlkem/strict_dot.go", `package mlkem

import . "example.com/ditfixture/internal/secretmem"

//ct:strict
//go:noinline
func BadDotStrict() {
	Do(func() {})
}
`)
	if err := CheckDIT(ctx, dirDotStrict); err == nil || !strings.Contains(err.Error(), "forbidden dot-import") {
		t.Fatalf("dot-import in //ct:strict file err = %v, want forbidden dot-import error", err)
	}
}
