package audit

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func writeBinsecModule(t *testing.T, files map[string]string) string {
	t.Helper()
	root := t.TempDir()
	writeBinsecSource(t, root, "go.mod", "module gosuda.org/pqc\n\ngo 1.27.0\n")
	for rel, content := range files {
		writeBinsecSource(t, root, rel, content)
	}
	return root
}

func writeBinsecSource(t *testing.T, root, rel, content string) {
	t.Helper()
	file := filepath.Join(root, filepath.FromSlash(rel))
	if err := os.MkdirAll(filepath.Dir(file), 0o750); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(file, []byte(content), 0o600); err != nil {
		t.Fatal(err)
	}
}

func assertBinsecResult(t *testing.T, err error, want string) {
	t.Helper()
	if want == "" {
		if err != nil {
			t.Fatal(err)
		}
	} else if err == nil || !strings.Contains(err.Error(), want) {
		t.Fatalf("want error containing %q, got %v", want, err)
	}
}

const binsecABISource = `package abi

import "unsafe"

type Fixed uint32
type Padded struct{ A byte; B [2]Fixed; C bool }

func Good(x Fixed, b bool) int { return int(x) }
func Asm(p *uint32)
func AssemblyScalar(x uint32)
func Flat(p *Padded) {}
func Full(p *[65536]byte) {}
func TooWide(p *[65537]byte) {}
func Empty(p *struct{}) {}
func Wide(a, b, c, d, e, f, g, h, i, j uint64) {}
func Int(x int) {}
func Uint(x uint) {}
func Addr(x uintptr) {}
func Float(x float64) {}
func Raw(p unsafe.Pointer) {}
func UnsafeField(p *struct{ Arr [2]unsafe.Pointer }) {}
func NestedPtr(p *[1]struct{ Ref *uint32 }) {}
func IntField(p *int) {}
func UintField(p *uint) {}
func AddrField(p *uintptr) {}
func FloatField(p *float32) {}
func ComplexField(p *complex64) {}
func Slice(p *[]byte) {}
func String(p *string) {}
func Interface(p *any) {}
func Map(p *map[byte]byte) {}
func Channel(p *chan byte) {}
func Func(p *func()) {}
func Generic[T ~uint32](x uint32) {}
`

func TestBinsecTypedABIBatch(t *testing.T) {
	t.Parallel()
	root := writeBinsecModule(t, map[string]string{
		"pkg/abi/abi.go":        binsecABISource,
		"pkg/abi/abi_amd64.s":   "TEXT ·Asm(SB), 4, $0-8\n\tRET\nTEXT ·AssemblyScalar(SB), 4, $0-4\n\tRET\n",
		"pkg/abi/mode.go":       "//go:build purego && linux && amd64 && !cgo\n\npackage abi\n\nfunc Pure(x uint32) {}\n",
		"pkg/abi/ext_test.go":   "package abi_test\n\nfunc External(x uint32) {}\n",
		"pkg/abi/local_test.go": "package abi\n\nfunc TestOnly(x uint32) {}\n",
		"pkg/other/other.go":    "package other\n\nfunc Foreign(x uint32) {}\n",
	})
	pkgs, err := loadBinsecTypedPackages(t.Context(), root, "purego", []string{"./pkg/abi", "./pkg/other"})
	if err != nil {
		t.Fatal(err)
	}
	sctx := binsecShardCtx{cleanRoot: root, shard: "core", relPath: "core.txt"}
	for _, tc := range binsecABICases() {
		t.Run(tc.sym+"/"+tc.mode+"/"+tc.args, func(t *testing.T) {
			t.Parallel()
			line := strings.Join([]string{"purego", "./pkg/abi", tc.mode, binsecModulePrefix + "/pkg/" + tc.sym, tc.args}, "|")
			e, err := parseBinsecManifestLine(sctx, 1, line)
			if err == nil {
				err = pkgs.checkEntry(e)
			}
			assertBinsecResult(t, err, tc.want)
		})
	}
}

type binsecABICase struct{ sym, mode, args, want string }

func binsecABICases() []binsecABICase {
	cases := []binsecABICase{
		{"abi.Good", "scalar", "S,P", ""},
		{"abi.Pure", "scalar", "S", ""},
		{"abi.Flat", "ptr", "S:16", ""},
		{"abi.Full", "ptr", "S:65536", ""},
		{"abi.Asm", "abi0_ptr", "S:4", ""},
		{"other.Foreign", "scalar", "S", ""},
		{"other.Missing", "scalar", "S", "symbol gosuda.org/pqc/pkg/other.Missing not found"},
		{"abi.External", "scalar", "S", "not found"},
		{"abi.TestOnly", "scalar", "S", "not found"},
		{"abi.Good", "scalar", "P,P", "at least one secret argument"},
		{"abi.Flat", "ptr", "P:16", "at least one secret argument"},
		{"abi.Asm", "abi0_ptr", "P:4", "at least one secret argument"},
		{"abi.Flat", "ptr", "C:16", "invalid pointer arg_spec token"},
		{"abi.Asm", "abi0_ptr", "C:4", "invalid pointer arg_spec token"},
		{"abi.Flat", "ptr", "S:016", "invalid pointer arg_spec size"},
		{"abi.Flat", "ptr", "S:+16", "invalid pointer arg_spec size"},
		{"abi.Flat", "ptr", "S:1", "does not match gc/amd64 size 16"},
		{"abi.Flat", "ptr", "S:0", "invalid pointer arg_spec size"},
		{"abi.TooWide", "ptr", "S:65537", "invalid pointer arg_spec size"},
		{"abi.Empty", "ptr", "S:1", "does not match gc/amd64 size 0"},
		{"abi.Asm", "ptr", "S:4", "requires a Go body"},
		{"abi.AssemblyScalar", "scalar", "S", "requires a Go body"},
		{"abi.Flat", "abi0_ptr", "S:16", "requires a bodyless assembly declaration"},
		{"abi.Generic", "scalar", "S", "generic targets"},
		{"abi.Wide", "scalar", "S,S,S,S,S,S,S,S,S", "exceeding the 9-argument ABI limit"},
		{"abi.Wide", "scalar", "S,S,S,S,S,S,S,S,S,S", "must have 1..9 entries"},
		{"abi.Raw", "ptr", "S:8", "requires pointer parameters"},
	}
	for _, name := range []string{"Int", "Uint", "Addr", "Float"} {
		cases = append(cases, binsecABICase{"abi." + name, "scalar", "S", "requires non-pointer scalar parameters"})
	}
	for _, name := range []string{"UnsafeField", "NestedPtr", "IntField", "UintField", "AddrField", "FloatField", "ComplexField", "Slice", "String", "Interface", "Map", "Channel", "Func"} {
		cases = append(cases, binsecABICase{"abi." + name, "ptr", "S:8", "not flat fixed-width memory"})
	}
	return cases
}

func TestBinsecManifestSymlinks(t *testing.T) {
	t.Parallel()
	for _, rel := range []string{"verify", "verify/binsec", "verify/binsec/shards", "verify/binsec/shards/core.txt", "pkg", "pkg/leaf", "other", "other/leaf"} {
		t.Run(rel, func(t *testing.T) {
			t.Parallel()
			root := makeBinsecPathFixture(t)
			moveBinsecPathBehindSymlink(t, root, rel)
			assertBinsecResult(t, CheckBinsecHarnesses(t.Context(), root), "unexpected symbolic link")
		})
	}
}

func TestBinsecScanSymlinks(t *testing.T) {
	t.Parallel()
	for _, rel := range []string{"extra", "extra/source.go", "extra/helper_test.go"} {
		t.Run(rel, func(t *testing.T) {
			t.Parallel()
			root := makeBinsecPathFixture(t)
			writeBinsecSource(t, root, "extra/source.go", "package extra\n")
			writeBinsecSource(t, root, "extra/helper_test.go", "package extra\n")
			moveBinsecPathBehindSymlink(t, root, rel)
			assertBinsecResult(t, CheckBinsecHarnesses(t.Context(), root), "unexpected symbolic link")
		})
	}
}

func TestBinsecNonProductionPkgPaths(t *testing.T) {
	t.Parallel()
	root := t.TempDir()
	sctx := binsecShardCtx{cleanRoot: root, shard: "core", relPath: "core.txt"}
	for _, base := range []string{"verify", "tools", "test", "spec", "docs", "scripts", "testdata", "vendor"} {
		t.Run(base, func(t *testing.T) {
			t.Parallel()
			writeBinsecSource(t, root, base+"/p/p.go", "package p\n")
			err := validateBinsecPkgPath(sctx, 1, "./"+base+"/p")
			assertBinsecResult(t, err, "non-production package")
		})
	}
}

func TestBinsecPkgPathIsNotPattern(t *testing.T) {
	t.Parallel()
	root := t.TempDir()
	writeBinsecSource(t, root, "pkg/.../leaf.go", "package leaf\n")
	sctx := binsecShardCtx{cleanRoot: root, shard: "core", relPath: "core.txt"}
	assertBinsecResult(t, validateBinsecPkgPath(sctx, 1, "./pkg/..."), "invalid pkg")
}

func makeBinsecPathFixture(t *testing.T) string {
	t.Helper()
	return writeBinsecModule(t, map[string]string{
		"verify/binsec/shards/core.txt":         "purego|./pkg/leaf|scalar|gosuda.org/pqc/other/leaf.Core|S\n",
		"verify/binsec/shards/conservative.txt": "purego|./pkg/leaf|scalar|gosuda.org/pqc/other/leaf.Cons|S\n",
		"verify/binsec/shards/exp.txt":          "purego|./pkg/leaf|scalar|gosuda.org/pqc/other/leaf.Exp|S\n",
		"pkg/leaf/leaf.go":                      "package leaf\n",
		"other/leaf/leaf.go":                    "package leaf\nfunc Core(uint32) {}\nfunc Cons(uint32) {}\nfunc Exp(uint32) {}\n",
	})
}

func moveBinsecPathBehindSymlink(t *testing.T, root, rel string) {
	t.Helper()
	name := filepath.Join(root, rel)
	target := filepath.Join(t.TempDir(), filepath.Base(rel))
	if err := os.Rename(name, target); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(target, name); err != nil {
		t.Fatal(err)
	}
}
