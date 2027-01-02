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
	writeDITFixtureFile(t, dir, "go.mod", "module "+mod+"\n\ngo 1.27.0\n")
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

func RuntimeSecretActive() bool { return false }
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

func RuntimeSecretActive() bool { return true }
`)
	for _, relPkg := range ditRequiredPkgs {
		writeDITFixtureFile(t, dir, relPkg+"/op.go", ditFixturePkgSource(relPkg))
	}
	return dir
}

func ditFixturePkgSource(relPkg string) string {
	switch relPkg {
	case "secretbox":
		return `package secretbox

import (
	"crypto/sha256"
	"example.com/ditfixture/internal/secretmem"
)

type Key struct{}
type DeterministicKey struct{}

func (k *Key) AppendSeal(key []byte) [32]byte {
	var out [32]byte
	secretmem.Do(func() { out = sha256.Sum256(key) })
	return out
}

func (k *Key) AppendOpen(key []byte) [32]byte {
	var out [32]byte
	secretmem.Do(func() { out = sha256.Sum256(key) })
	return out
}

func (k *DeterministicKey) AppendSeal(key []byte) [32]byte {
	var out [32]byte
	secretmem.Do(func() { out = sha256.Sum256(key) })
	return out
}

func (k *DeterministicKey) AppendOpen(key []byte) [32]byte {
	var out [32]byte
	secretmem.Do(func() { out = sha256.Sum256(key) })
	return out
}
`
	case "sealbox":
		return `package sealbox

import (
	"crypto/sha256"
	"example.com/ditfixture/internal/secretmem"
)

type PrivateKey struct{}

func (sk *PrivateKey) appendOpen(key []byte) [32]byte {
	var out [32]byte
	secretmem.Do(func() { out = sha256.Sum256(key) })
	return out
}

func (sk *PrivateKey) openStreamHeader(key []byte) [32]byte {
	var out [32]byte
	secretmem.Do(func() { out = sha256.Sum256(key) })
	return out
}
`
	case "rng/drbg":
		return `package drbg

import (
	"crypto/sha256"
	"example.com/ditfixture/internal/secretmem"
)

type Generator struct{}

func newGenerator(key []byte) [32]byte {
	var out [32]byte
	secretmem.Do(func() { out = sha256.Sum256(key) })
	return out
}

func (g *Generator) GenerateRandom(key []byte) [32]byte {
	var out [32]byte
	secretmem.Do(func() { out = sha256.Sum256(key) })
	return out
}

func (g *Generator) Reseed(key []byte) [32]byte {
	var out [32]byte
	secretmem.Do(func() { out = sha256.Sum256(key) })
	return out
}
`
	case "x509key":
		return `package x509key

import (
	"crypto/sha256"
	"example.com/ditfixture/internal/secretmem"
)

type Codec[P comparable, S comparable] struct{}

func (c Codec[P, S]) MarshalPKCS8WithOptions(key []byte) [32]byte {
	var out [32]byte
	secretmem.Do(func() { out = sha256.Sum256(key) })
	return out
}

func (c Codec[P, S]) ParsePKCS8(key []byte) [32]byte {
	var out [32]byte
	secretmem.Do(func() { out = sha256.Sum256(key) })
	return out
}
`
	default:
		return ditFixtureCallSource(filepath.Base(relPkg))
	}
}

func ditFixtureCallSource(pkg string) string {
	return `package ` + pkg + `

import (
	"crypto/sha256"
	"example.com/ditfixture/internal/secretmem"
)

func Run(key []byte) [32]byte {
	var out [32]byte
	secretmem.Do(func() { out = sha256.Sum256(key) })
	return out
}
`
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

	for _, tc := range []struct {
		name string
		rel  string
		src  string
		want string
	}{
		{"test call only", "op_test.go", ditFixtureCallSource("authbox"), "linux/amd64"},
		{"wrong platform", "op_linux.go", ditFixtureCallSource("authbox"), "darwin/arm64"},
		{"excluded in purego", "op_no_purego.go", "//go:build !purego\n\n" + ditFixtureCallSource("authbox"), "linux/amd64 (purego)"},
		{"excluded in Windows", "op_portable.go", "//go:build !windows\n\n" + ditFixtureCallSource("authbox"), "windows/amd64"},
		{"excluded on arm64", "op_amd64.go", ditFixtureCallSource("authbox"), "linux/arm64"},
		{"cgo only", "op_cgo.go", strings.Replace(ditFixtureCallSource("authbox"), "import (", "import \"C\"\n\nimport (", 1), "linux/amd64"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			dir := createValidDITFixture(t)
			writeDITFixtureFile(t, dir, "authbox/op.go", "package authbox\n")
			writeDITFixtureFile(t, dir, "authbox/"+tc.rel, tc.src)
			requireDITRejection(t, dir, "authbox", "0 non-test calls", tc.want)
		})
	}
}

func TestDITSecretmemLock(t *testing.T) {
	t.Parallel()

	for _, tc := range []struct {
		name, file, old, replacement, diagnostic string
	}{
		{
			"legacy line alongside constraint", "secret_fallback.go",
			"\n\npackage", "\n// +build !goexperiment.runtimesecret\n\npackage", "//go:build constraint",
		},
		{
			"directive attached to package", "secret_linux.go",
			"\n\npackage", "\npackage", "separated from the package",
		},
		{
			"second statement after fallback call", "secret_fallback.go",
			"WithDataIndependentTiming(fn)", "WithDataIndependentTiming(fn)\n\tfn()", "sole statement",
		},
		{
			"second statement inside runtime closure", "secret_linux.go",
			"WithDataIndependentTiming(fn)", "WithDataIndependentTiming(fn)\n\t\tfn()", "one statement at each level",
		},
		{
			"fallback reports runtime active", "secret_fallback.go",
			"return false", "return true", "single return false",
		},
		{
			"runtime result is not a single literal", "secret_linux.go",
			"return true", "enabled := true; return enabled", "single return true",
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			dir := createValidDITFixture(t)
			rel := "internal/secretmem/" + tc.file
			src, err := os.ReadFile(filepath.Join(dir, filepath.FromSlash(rel)))
			if err != nil {
				t.Fatal(err)
			}
			writeDITFixtureFile(t, dir, rel, strings.Replace(string(src), tc.old, tc.replacement, 1))
			requireDITRejection(t, dir, tc.file, tc.diagnostic)
		})
	}

	t.Run("third implementation selected outside supported architectures", func(t *testing.T) {
		t.Parallel()
		dir := createValidDITFixture(t)
		writeDITFixtureFile(t, dir, "internal/secretmem/alt_linux_386.go", "package secretmem\n")
		requireDITRejection(t, dir, "MatchFile", "alt_linux_386.go", "linux/386", "only secret_fallback.go should match")
	})
}

func TestDITNegativeRuntimeSecretBuildTag(t *testing.T) {
	t.Parallel()

	for _, tc := range []struct{ rel, src string }{
		{"authbox/hidden_plan9.go", "//go:build plan9 && !goexperiment.runtimesecret\n\npackage authbox\n"},
		{"authbox/hidden_test.go", "// +build linux,!goexperiment.runtimesecret\n\npackage authbox\n"},
		{"authbox/secret_linux.go", "//go:build goexperiment.runtimesecret\n\npackage authbox\n"},
		{"tools/fixture/hidden_plan9.s", "\uFEFF/* license */\r\n// +build plan9,!goexperiment.runtimesecret\r\n\r\nTEXT ·foo(SB),$0-0\r\n"},
		{"authbox/hidden_plan9.s", "//go:build plan9 && goexperiment.runtimesecret\n\nTEXT ·foo(SB),$0-0\n"},
	} {
		t.Run(tc.rel, func(t *testing.T) {
			t.Parallel()
			dir := createValidDITFixture(t)
			writeDITFixtureFile(t, dir, tc.rel, tc.src)
			requireDITRejection(t, dir, filepath.Base(tc.rel), "forbidden build tag goexperiment.runtimesecret")
		})
	}
}

func TestDITNegativeStubCallbacks(t *testing.T) {
	t.Parallel()

	for _, tc := range []struct{ name, imports, body string }{
		{"empty", "", "secretmem.Do(func() {})"},
		{"bare return", "", "secretmem.Do(func() { return })"},
		{"builtin-only", "", "secretmem.Do(func() { _ = len(key); clear(key) })"},
		{"conversion-only", "", "secretmem.Do(func() { _ = string(key) })"},
		{"unsafe alias only", `u "unsafe"`, "secretmem.Do(func() { _ = u.Sizeof(key) })"},
		{"unused nested function", `"crypto/sha256"`, "secretmem.Do(func() { _ = func() { _ = sha256.Sum256(key) } })"},
		{"goroutine only", `"crypto/sha256"`, "secretmem.Do(func() { go sha256.Sum256(key) })"},
		{"named empty closure", "", "digest := func() {}; secretmem.Do(digest)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			dir := createValidDITFixture(t)
			src := "package authbox\n\nimport (\n\"example.com/ditfixture/internal/secretmem\"\n" + tc.imports +
				"\n)\n\nfunc Stub(key []byte) { " + tc.body + " }\n"
			writeDITFixtureFile(t, dir, "authbox/stub.go", src)
			requireDITRejection(t, dir, "stub.go", "secretmem.Do has a stub")
		})
	}
}

func TestDITAcceptsLocalCallbackAndTagMentions(t *testing.T) {
	t.Parallel()

	dir := createValidDITFixture(t)
	writeDITFixtureFile(t, dir, "authbox/op.go", strings.Replace(
		ditFixtureCallSource("authbox"),
		"secretmem.Do(func() { out = sha256.Sum256(key) })",
		"digest := func() { out = sha256.Sum256(key) }\n\tsecretmem.Do(digest)",
		1,
	))
	writeDITFixtureFile(t, dir, "authbox/unselected.go", `//go:build goexperiment.runtimesecret_extra

package authbox

const buildTagMention = "//go:build goexperiment.runtimesecret"
`)
	writeDITFixtureFile(t, dir, "authbox/unselected.s", `/*
 //go:build goexperiment.runtimesecret
*/
//go:build plan9

TEXT ·foo(SB),$0-0
`)
	if err := CheckDIT(context.Background(), dir); err != nil {
		t.Fatalf("CheckDIT rejected named callback or non-directive text: %v", err)
	}
}

func requireDITRejection(t *testing.T, dir string, want ...string) {
	t.Helper()
	err := CheckDIT(context.Background(), dir)
	if err == nil {
		t.Fatalf("CheckDIT accepted fixture, want error containing %q", want)
	}
	for _, part := range want {
		if !strings.Contains(err.Error(), part) {
			t.Fatalf("CheckDIT error = %v, want substring %q", err, part)
		}
	}
}

func TestDITNegativeForbiddenInStrictFuncAndGobraFiles(t *testing.T) {
	t.Parallel()
	ctx := context.Background()

	// 1. secretmem.Do inside a //ct:strict function must fail.
	dirStrict := createValidDITFixture(t)
	writeDITFixtureFile(t, dirStrict, "kem/mlkem/strict_bad.go", `package mlkem

import (
	"crypto/sha256"
	"example.com/ditfixture/internal/secretmem"
)

//ct:strict
//go:noinline
func BadStrictLeaf(key []byte) {
	secretmem.Do(func() { _ = sha256.Sum256(key) })
}
`)
	if err := CheckDIT(ctx, dirStrict); err == nil || !strings.Contains(err.Error(), "//ct:strict") {
		t.Fatalf("secretmem.Do in //ct:strict err = %v, want //ct:strict error", err)
	}

	// 2. secretmem.Do inside *_core_verified.go must fail.
	dirVerified := createValidDITFixture(t)
	writeDITFixtureFile(t, dirVerified, "internal/boxaead/frame_core_verified.go", ditFixtureCallSource("boxaead"))
	if err := CheckDIT(ctx, dirVerified); err == nil || !strings.Contains(err.Error(), "Gobra core file") {
		t.Fatalf("secretmem.Do in *_core_verified.go err = %v, want Gobra core file error", err)
	}

	// 3. secretmem.Do inside statemachine_core.go must fail.
	dirSM := createValidDITFixture(t)
	writeDITFixtureFile(t, dirSM, "cascade/statemachine_core.go", ditFixtureCallSource("cascade"))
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
		writeDITFixtureFile(t, dirManifest, rel, ditFixtureCallSource(pkg))
		if err := CheckDIT(ctx, dirManifest); err == nil || !strings.Contains(err.Error(), "Gobra core file") {
			t.Fatalf("secretmem.Do in manifest Gobra file %s err = %v, want Gobra core file error", rel, err)
		}
	}

	// 2. Dot-import of secretmem in Gobra core file must fail.
	dirDotGobra := createValidDITFixture(t)
	writeDITFixtureFile(t, dirDotGobra, "internal/slicealias/prospective.go", `package slicealias

import (
	"crypto/sha256"
	. "example.com/ditfixture/internal/secretmem"
)

func BadDotGobra(key []byte) {
	Do(func() { _ = sha256.Sum256(key) })
}
`)
	if err := CheckDIT(ctx, dirDotGobra); err == nil || !strings.Contains(err.Error(), "forbidden dot-import") {
		t.Fatalf("dot-import in Gobra core file err = %v, want forbidden dot-import error", err)
	}

	// 3. Dot-import of secretmem in //ct:strict file must fail.
	dirDotStrict := createValidDITFixture(t)
	writeDITFixtureFile(t, dirDotStrict, "kem/mlkem/strict_dot.go", `package mlkem

import (
	"crypto/sha256"
	. "example.com/ditfixture/internal/secretmem"
)

//ct:strict
//go:noinline
func BadDotStrict(key []byte) {
	Do(func() { _ = sha256.Sum256(key) })
}
`)
	if err := CheckDIT(ctx, dirDotStrict); err == nil || !strings.Contains(err.Error(), "forbidden dot-import") {
		t.Fatalf("dot-import in //ct:strict file err = %v, want forbidden dot-import error", err)
	}
}

func TestDITNegativeMissingRequiredEntrypoint(t *testing.T) {
	t.Parallel()
	ctx := context.Background()

	for relPkg, eps := range ditRequiredEntrypoints {
		baseSrc := ditFixturePkgSource(relPkg)
		for _, ep := range eps {
			t.Run(relPkg+"_"+ep, func(t *testing.T) {
				t.Parallel()
				dir := createValidDITFixture(t)
				mutated := stripDITFromFixtureMethod(t, baseSrc, ep)
				writeDITFixtureFile(t, dir, relPkg+"/op.go", mutated)
				err := CheckDIT(ctx, dir)
				want := relPkg + "." + ep
				if err == nil || !strings.Contains(err.Error(), want) {
					t.Fatalf("CheckDIT err = %v, want missing entrypoint %q", err, want)
				}
			})
		}
	}
}

func stripDITFromFixtureMethod(t *testing.T, src, ep string) string {
	t.Helper()
	prefix := "func " + ep
	if recv, name, ok := strings.Cut(ep, "."); ok {
		recvType := strings.TrimSuffix(strings.TrimPrefix(recv, "("), ")")
		if recvType == "Codec" {
			recvType = "Codec[P, S]"
		}
		prefix = " " + recvType + ") " + name
	}
	marker := prefix + "(key []byte) [32]byte {\n\tvar out [32]byte\n\tsecretmem.Do(func() { out = sha256.Sum256(key) })\n\treturn out\n}"
	repl := prefix + "(key []byte) [32]byte { return sha256.Sum256(key) }"
	if !strings.Contains(src, marker) {
		t.Fatalf("fixture source for %s missing expected method body %q", ep, prefix)
	}
	return strings.Replace(src, marker, repl, 1)
}
