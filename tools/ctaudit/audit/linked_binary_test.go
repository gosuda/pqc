package audit

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestLinkedBinarySmokeRepo(t *testing.T) {
	t.Parallel()
	ctx := context.Background()
	root := filepath.Join("..", "..", "..")
	if err := CheckLinkedBinarySmoke(ctx, root); err != nil {
		t.Fatalf("CheckLinkedBinarySmoke failed on repo: %v", err)
	}
}

func TestLinkedBinaryNegativeDivAndMissingZeroStore(t *testing.T) {
	t.Parallel()
	ctx := context.Background()

	dir := t.TempDir()
	const mod = "example.com/linkedneg"
	goMod := "module " + mod + "\n\ngo 1.26.0\n"
	mainSrc := `package main

import (
	"fmt"
	"io"
	"os"
)

//go:noinline
func badDiv(a, b int64) int64 {
	return a / b
}

//go:noinline
func badZeroLeaf(p *[32]byte) {
	_ = p
}

type badSecret struct {
	buf [32]byte
}

//go:noinline
func (s *badSecret) Destroy() {
	_ = s
}

func main() {
	a := int64(len(os.Args) + 7)
	b := int64(len(os.Args) + 2)
	var k [32]byte
	k[0] = byte(badDiv(a, b))
	badZeroLeaf(&k)
	s := badSecret{buf: k}
	s.Destroy()
	_, _ = fmt.Fprintln(io.Discard, s.buf[0])
}
`
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(goMod), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(mainSrc), 0o600); err != nil {
		t.Fatal(err)
	}

	for _, tgt := range linkedSmokeTargets {
		binPath, err := buildLinkedBinary(ctx, dir, tgt, false)
		if err != nil {
			t.Fatalf("buildLinkedBinary(%s) failed: %v", tgt.label(), err)
		}
		assertLinkedNegativeCases(t, ctx, binPath, tgt)
	}
}

func assertLinkedNegativeCases(t *testing.T, ctx context.Context, binPath string, tgt auditTarget) {
	t.Helper()
	// 1. Hardware DIV/IDIV/SDIV/UDIV in linked CT symbol must fail.
	errDiv := auditLinkedBinary(ctx, binPath, tgt, linkedBinarySpec{
		ctSymbols: []string{"main.badDiv"},
	})
	if errDiv == nil || !strings.Contains(errDiv.Error(), "forbidden hardware division") {
		t.Fatalf("%s badDiv err = %v, want forbidden hardware division", tgt.label(), errDiv)
	}

	// 2. Missing zero-store in linked zeroize leaf must fail.
	errLeaf := auditLinkedBinary(ctx, binPath, tgt, linkedBinarySpec{
		zeroizeLeafSymbols: []string{"main.badZeroLeaf"},
	})
	if errLeaf == nil || !strings.Contains(errLeaf.Error(), "zero-stores eliminated") {
		t.Fatalf("%s badZeroLeaf err = %v, want zero-stores eliminated", tgt.label(), errLeaf)
	}

	// 3. Missing zeroization in linked destructor must fail.
	errDestroy := auditLinkedBinary(ctx, binPath, tgt, linkedBinarySpec{
		zeroizeDestroySymbols: []string{"main.(*badSecret).Destroy"},
	})
	if errDestroy == nil || !strings.Contains(errDestroy.Error(), "zeroization eliminated") {
		t.Fatalf("%s badSecret.Destroy err = %v, want zeroization eliminated", tgt.label(), errDestroy)
	}

	// 4. Absent symbol must fail closed (non-vacuous).
	errMissing := auditLinkedBinary(ctx, binPath, tgt, linkedBinarySpec{
		ctSymbols: []string{"example.com/linkedneg.NeverLinkedSymbol"},
	})
	if errMissing == nil || !strings.Contains(errMissing.Error(), "missing from linked binary") {
		t.Fatalf("%s missing symbol err = %v, want missing from linked binary", tgt.label(), errMissing)
	}
}

func TestCheckObjdumpMultiTargetLabelsAndWindowsOSFile(t *testing.T) {
	t.Parallel()
	cases := []struct {
		tgt  auditTarget
		want string
	}{
		{auditTarget{goarch: "amd64"}, "linux/amd64"},
		{auditTarget{goarch: "arm64"}, "linux/arm64"},
		{auditTarget{goos: "darwin", goarch: "arm64"}, "darwin/arm64"},
		{auditTarget{goos: "windows", goarch: "amd64"}, "windows/amd64"},
		{auditTarget{goos: "linux", goarch: "amd64", tags: "purego"}, "linux/amd64 (purego)"},
		{auditTarget{goos: "linux", goarch: "amd64", goexp: "simd"}, "linux/amd64 (simd)"},
		{auditTarget{goos: "linux", goarch: "arm64", goexp: "simd"}, "linux/arm64 (simd)"},
	}
	for _, tc := range cases {
		if got := tc.tgt.label(); got != tc.want {
			t.Fatalf("auditTarget(%+v).label() = %q, want %q", tc.tgt, got, tc.want)
		}
	}

	// Verify CheckObjdump catches a hardware DIV that only compiles on windows/amd64.
	dir := t.TempDir()
	files := map[string]string{
		"go.mod": "module example.com/winobjdump\n\ngo 1.26.0\n",
		"common.go": `package winobjdump

//ct:strict
//go:noinline
func SafeAdd(a, b uint32) uint32 {
	return a + b
}
`,
		"bad_windows.go": `//go:build windows

package winobjdump

//go:noinline
func BadWindowsDiv(a, b uint64) uint64 {
	return a / b
}
`,
	}
	for name, content := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(content), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	err := CheckObjdump(context.Background(), dir, []string{"."})
	if err == nil || !strings.Contains(err.Error(), "windows/amd64") || !strings.Contains(err.Error(), "forbidden hardware division") {
		t.Fatalf("CheckObjdump on windows-only DIV err = %v, want windows/amd64 forbidden hardware division", err)
	}
}

func TestZeroizeMultiTargetDarwinOSFile(t *testing.T) {
	t.Parallel()
	// Verify CheckZeroizeObjdump catches a broken destructor that only compiles on darwin/arm64.
	dir := t.TempDir()
	files := map[string]string{
		"go.mod": "module example.com/darwinzero\n\ngo 1.26.0\n",
		"common.go": `package darwinzero

import "runtime"

//go:noinline
func ClearBytes(b []byte) {
	clear(b)
	runtime.KeepAlive(b)
}
`,
		"bad_darwin.go": `//go:build darwin

package darwinzero

type DarwinKey struct {
	raw [32]byte
}

//go:noinline
func (k *DarwinKey) Destroy() {
	_ = k
}
`,
	}
	for name, content := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(content), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	err := CheckZeroizeObjdump(context.Background(), dir, []string{"."})
	if err == nil || !strings.Contains(err.Error(), "darwin/arm64") {
		t.Fatalf("CheckZeroizeObjdump on darwin-only broken Destroy err = %v, want darwin/arm64 failure", err)
	}
}

func TestHasLinkedZeroStoreArm64ST1MustBeProvenZero(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name  string
		lines []string
		want  bool
	}{
		{
			name: "unchecked_st1_non_zero_reg_rejected",
			lines: []string{
				"  foo.go:10\t0x1000\t4c007000\tST1 {V0.B16}, [R0]",
				"  foo.go:11\t0x1004\td65f03c0\tRET",
			},
			want: false,
		},
		{
			name: "proven_zero_veor_then_st1_accepted",
			lines: []string{
				"  foo.go:10\t0x1000\t6e201c00\tVEOR V0.B16, V0.B16, V0.B16",
				"  foo.go:11\t0x1004\t4c007000\tST1 {V0.B16}, [R0]",
				"  foo.go:12\t0x1008\td65f03c0\tRET",
			},
			want: true,
		},
		{
			name: "clobbered_zero_reg_before_st1_rejected",
			lines: []string{
				"  foo.go:10\t0x1000\t6e201c00\tVEOR V0.B16, V0.B16, V0.B16",
				"  foo.go:11\t0x1004\t94000010\tCALL runtime.gcWriteBarrier1(SB)",
				"  foo.go:12\t0x1008\t4c007000\tST1 {V0.B16}, [R0]",
				"  foo.go:13\t0x100c\td65f03c0\tRET",
			},
			want: false,
		},
		{
			name: "partial_zero_multi_reg_st1_rejected",
			lines: []string{
				"  foo.go:10\t0x1000\t6e201c00\tVEOR V0.B16, V0.B16, V0.B16",
				"  foo.go:11\t0x1004\t4c00a000\tST1 {V0.B16, V1.B16}, [R0]",
				"  foo.go:12\t0x1008\td65f03c0\tRET",
			},
			want: false,
		},
		{
			name: "stack_frame_st1_rejected",
			lines: []string{
				"  foo.go:10\t0x1000\t6e201c00\tVEOR V0.B16, V0.B16, V0.B16",
				"  foo.go:11\t0x1004\t4c0073e0\tST1 {V0.B16}, [RSP]",
				"  foo.go:12\t0x1008\td65f03c0\tRET",
			},
			want: false,
		},
	}
	for _, tc := range cases {
		if got := hasLinkedZeroStore(tc.lines, "arm64"); got != tc.want {
			t.Errorf("%s: hasLinkedZeroStore = %v, want %v", tc.name, got, tc.want)
		}
	}
}
