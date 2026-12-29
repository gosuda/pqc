package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"gosuda.org/pqc/tools/go2lean/internal/sanitize"
)

type negCase struct {
	name    string
	src     string
	reqSym  string
	wantSub string
}

func TestSoundnessRejectsForbiddenConstructs(t *testing.T) {
	t.Parallel()
	runNegCases(t, baseForbiddenCases())
}

func TestSoundnessRejectsAliasAndControlFlowRegressions(t *testing.T) {
	t.Parallel()
	runNegCases(t, aliasAndControlFlowCases())
}

func TestSoundnessRejectsLoopAndMiscRegressions(t *testing.T) {
	t.Parallel()
	runNegCases(t, loopAndMiscNegCases())
}

func runNegCases(t *testing.T, cases []negCase) {
	t.Helper()
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			root, cfgPath := writeTempGoModule(t, tc.src, tc.reqSym)
			_, err := VerifySoundness(cfgPath, root)
			if err == nil {
				t.Fatalf("expected soundness failure containing %q, got nil", tc.wantSub)
			}
			if !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("error = %q, want substring %q", err.Error(), tc.wantSub)
			}
		})
	}
}

func baseForbiddenCases() []negCase {
	return []negCase{
		{
			name:    "float64",
			src:     "package sample\nfunc Bad(x float64) float64 { return x + 1.0 }\n",
			reqSym:  "Bad",
			wantSub: "forbidden basic type",
		},
		{
			name:    "unsafe_pointer",
			src:     "package sample\nimport \"unsafe\"\nfunc Bad(x *uint32) unsafe.Pointer { return unsafe.Pointer(x) }\n",
			reqSym:  "Bad",
			wantSub: "forbidden basic type",
		},
		{
			name:    "panic_call",
			src:     "package sample\nfunc Bad(x uint32) uint32 { if x == 0 { panic(\"zero\") }; return x }\n",
			reqSym:  "Bad",
			wantSub: "builtin \"panic\" rejected",
		},
		{
			name:    "go_stmt",
			src:     "package sample\nfunc work() {}\nfunc Bad() { go work() }\n",
			reqSym:  "Bad",
			wantSub: "go statement rejected",
		},
		{
			name:    "defer_stmt",
			src:     "package sample\nfunc work() {}\nfunc Bad() { defer work() }\n",
			reqSym:  "Bad",
			wantSub: "defer statement rejected",
		},
		{
			name:    "unbounded_loop",
			src:     "package sample\nfunc Bad(x uint32) uint32 { for x != 1 { x = x + 3 }; return x }\n",
			reqSym:  "Bad",
			wantSub: "unbounded or non-structural loop rejected",
		},
		{
			name:    "mutable_global_write",
			src:     "package sample\nvar g uint32 = 1\nfunc Bad(x uint32) uint32 { g = x; return g }\n",
			reqSym:  "Bad",
			wantSub: "mutable package global",
		},
		{
			name:    "mutable_global_table_index_write",
			src:     "package sample\nvar tbl = [4]uint32{1, 2, 3, 4}\nfunc Bad(i int) uint32 { tbl[i] = 9; return tbl[i] }\n",
			reqSym:  "Bad",
			wantSub: "mutable package global",
		},
		{
			name:    "missing_required_core_symbol",
			src:     "package sample\nfunc Present(x uint32) uint32 { return x }\n",
			reqSym:  "MissingCoreFunc",
			wantSub: "missing required_core_symbol",
		},
		{
			name: "overlapping_mutating_slice_alias",
			src: `package sample
func mutTwo(a, b []byte) {
	a[0] = 1
	b[0] = 2
}
func Bad(buf []byte) {
	mutTwo(buf[0:4], buf[2:6])
}
`,
			reqSym:  "Bad",
			wantSub: "overlapping mutating alias",
		},
		{
			name: "overlapping_mutating_same_slice",
			src: `package sample
func mutTwo(a, b []byte) {
	a[0] = 1
	b[1] = 2
}
func Bad(buf []byte) {
	mutTwo(buf, buf)
}
`,
			reqSym:  "Bad",
			wantSub: "overlapping mutating alias",
		},
		{
			name: "unsound_mut_vs_read_interleaved_alias",
			src: `package sample
func mutReadBad(dst, src []byte) {
	dst[0] = 7
	dst[1] = src[0]
}
func Bad(buf []byte) {
	mutReadBad(buf, buf)
}
`,
			reqSym:  "Bad",
			wantSub: "unsound mutating-vs-read alias",
		},
	}
}

func aliasAndControlFlowCases() []negCase {
	return []negCase{
		{
			name:    "local_slice_alias_param_mutated",
			src:     "package sample\nfunc Bad(dst []byte) { sub := dst[0:4]; sub[0] = 1 }\n",
			reqSym:  "Bad",
			wantSub: "mutation through local slice alias",
		},
		{
			name:    "local_slice_alias_local_array_still_read",
			src:     "package sample\nfunc Bad() byte { var arr [4]byte; s := arr[:]; s[0] = 9; return arr[0] }\n",
			reqSym:  "Bad",
			wantSub: "mutation through local slice alias",
		},
		{
			name:    "local_slice_alias_invalidated_by_root_write",
			src:     "package sample\nfunc Bad(dst []byte) byte { sub := dst[0:4]; dst[0] = 9; return sub[0] }\n",
			reqSym:  "Bad",
			wantSub: "invalidated by mutation",
		},
		{
			name:    "local_pointer_variable_rejected",
			src:     "package sample\nfunc Bad(dst []byte) { p := &dst[0]; *p = 1 }\n",
			reqSym:  "Bad",
			wantSub: "local pointer variable",
		},
		{
			name:    "global_table_slice_copy_rejected",
			src:     "package sample\nvar tbl = [4]byte{1, 2, 3, 4}\nfunc Bad(src []byte) byte { copy(tbl[:], src); return tbl[0] }\n",
			reqSym:  "Bad",
			wantSub: "mutable package global",
		},
		{
			name:    "global_table_slice_clear_rejected",
			src:     "package sample\nvar tbl = [4]byte{1, 2, 3, 4}\nfunc Bad() byte { clear(tbl[:]); return tbl[0] }\n",
			reqSym:  "Bad",
			wantSub: "mutable package global",
		},
		{
			name:    "global_table_slice_binary_put_rejected",
			src:     "package sample\nimport \"encoding/binary\"\nvar tbl = [4]byte{1, 2, 3, 4}\nfunc Bad(v uint32) byte { binary.LittleEndian.PutUint32(tbl[:], v); return tbl[0] }\n",
			reqSym:  "Bad",
			wantSub: "mutable package global",
		},
		{
			name:    "global_table_local_alias_write_rejected",
			src:     "package sample\nvar tbl = [4]byte{1, 2, 3, 4}\nfunc Bad() byte { s := tbl[:]; s[0] = 9; return tbl[0] }\n",
			reqSym:  "Bad",
			wantSub: "package global",
		},
		{
			name: "rbm_pointwise_loop_write_before_read",
			src: `package sample
func badLoop(dst, src []byte) {
	for i := range dst {
		dst[i] = 0
		dst[i] = src[i] + 1
	}
}
func Bad(buf []byte) { badLoop(buf, buf) }
`,
			reqSym:  "Bad",
			wantSub: "unsound mutating-vs-read alias",
		},
		{
			name: "rbm_incdec_write_before_read",
			src: `package sample
func badInc(dst, src []byte) {
	dst[0]++
	dst[1] = src[0]
}
func Bad(buf []byte) { badInc(buf, buf) }
`,
			reqSym:  "Bad",
			wantSub: "unsound mutating-vs-read alias",
		},
		{
			name: "rbm_delegate_multiple_read_positions",
			src: `package sample
func inner(dst, a, b []byte) {
	dst[0] = b[0]
	dst[1] = a[0]
}
func wrapper(dst, src []byte) {
	inner(dst, src, src)
}
func Bad(buf []byte) { wrapper(buf, buf) }
`,
			reqSym:  "Bad",
			wantSub: "unsound mutating-vs-read alias",
		},
		{
			name: "break_in_switch_inside_for",
			src: `package sample
func Bad(n int) int {
	acc := 0
	for i := 0; i < n; i++ {
		switch i {
		case 1:
			break
		}
		acc += i
	}
	return acc
}
`,
			reqSym:  "Bad",
			wantSub: "break inside switch statement rejected",
		},
		{
			name: "postless_loop_with_continue_rejected",
			src: `package sample
func Bad(n int) int {
	acc := 0
	for i := 0; i < n; {
		if i == 2 {
			continue
		}
		acc += i
		i++
	}
	return acc
}
`,
			reqSym:  "Bad",
			wantSub: "unbounded or non-structural loop rejected",
		},
		{
			name:    "labeled_stmt_rejected",
			src:     "package sample\nfunc Bad(n int) int { L: for i := 0; i < n; i++ { if i == 1 { break L } }; return n }\n",
			reqSym:  "Bad",
			wantSub: "labeled statement rejected",
		},
		{
			name:    "copy_in_expression_context_rejected",
			src:     "package sample\nfunc Bad(dst, src []byte) int { return 1 + copy(dst, src) }\n",
			reqSym:  "Bad",
			wantSub: "copy(...) used in expression context rejected",
		},
		{
			name:    "keyed_slice_literal_rejected",
			src:     "package sample\nfunc Bad() []byte { return []byte{3: 0xAA} }\n",
			reqSym:  "Bad",
			wantSub: "keyed slice literal rejected",
		},
		{
			name:    "nested_subslice_writeback_rejected",
			src:     "package sample\nfunc Bad(buf, src []byte) { copy(buf[0:8][1:4], src) }\n",
			reqSym:  "Bad",
			wantSub: "nested sub-slice writeback rejected",
		},
		{
			name: "compound_cond_mutating_call_rejected",
			src: `package sample
func mut(dst []byte) bool { dst[0] = 1; return true }
func Bad(a bool, dst []byte) bool {
	if a && mut(dst) {
		return true
	}
	return false
}
`,
			reqSym:  "Bad",
			wantSub: "mutating call mut(...) rejected in compound expression or condition",
		},
		{
			name: "compound_rhs_mutating_call_rejected",
			src: `package sample
func mut(dst []byte) uint32 { dst[0] = 1; return 2 }
func Bad(dst []byte) uint32 { return 1 + mut(dst) }
`,
			reqSym:  "Bad",
			wantSub: "mutating call mut(...) rejected in compound expression or condition",
		},
		{
			name:    "string_to_bytes_conversion_rejected",
			src:     "package sample\nfunc Bad(s string) []byte { return []byte(s) }\n",
			reqSym:  "Bad",
			wantSub: "string/slice conversion",
		},
		{
			name:    "nil_pointer_comparison_rejected",
			src:     "package sample\nfunc Bad(p *uint32) uint32 { if p == nil { return 0 }; return *p }\n",
			reqSym:  "Bad",
			wantSub: "nil comparison on pointer/slice rejected",
		},
		{
			name:    "nil_slice_comparison_rejected",
			src:     "package sample\nfunc Bad(s []byte) bool { return s != nil }\n",
			reqSym:  "Bad",
			wantSub: "nil comparison on pointer/slice rejected",
		},
	}
}

func loopAndMiscNegCases() []negCase {
	return []negCase{
		{
			name:    "geometric_doubling_unprovable_positive_param",
			src:     "package sample\nfunc Bad(x, n uint64) uint64 { for x < n { x *= 2 }; return x }\n",
			reqSym:  "Bad",
			wantSub: "unbounded or non-structural loop rejected",
		},
		{
			name:    "geometric_for_body_mutates_loop_var",
			src:     "package sample\nfunc Bad(n int) int { s := 0; for m := 1; m < n; m <<= 1 { m = 1; s++ }; return s }\n",
			reqSym:  "Bad",
			wantSub: "unbounded or non-structural loop rejected",
		},
		{
			name:    "for_reusing_outer_var_rejected",
			src:     "package sample\nfunc Bad(n int) int { i := 0; for i = 0; i < n; i++ { if i == 3 { break } }; return i }\n",
			reqSym:  "Bad",
			wantSub: "unbounded or non-structural loop rejected",
		},
		{
			name:    "mutate_array_while_ranging_by_value",
			src:     "package sample\nfunc Bad(arr [4]byte) byte { var sum byte; for i, v := range arr { arr[i] = 9; sum += v }; return sum }\n",
			reqSym:  "Bad",
			wantSub: "mutating array \"arr\" while ranging over it by value rejected",
		},
		{
			name:    "overlapping_multi_assign_lhs_index",
			src:     "package sample\nfunc Bad(a []byte) byte { i := 0; i, a[i] = 1, 99; return a[0] }\n",
			reqSym:  "Bad",
			wantSub: "overlapping multi-assign LHS index",
		},
		{
			name:    "variable_shadowing_rejected",
			src:     "package sample\nfunc Bad(x uint32) uint32 { if x > 0 { x := uint32(99); _ = x }; return x }\n",
			reqSym:  "Bad",
			wantSub: "shadows enclosing variable",
		},
		{
			name: "decreases_invalid_param_name",
			src: `package sample
//go2lean:decreases nonexistent
func Bad(n uint32) uint32 {
	if n == 0 { return 0 }
	return Bad(n - 1)
}
`,
			reqSym:  "Bad",
			wantSub: "does not match any parameter",
		},
		{
			name: "decreases_non_integer_param",
			src: `package sample
//go2lean:decreases flag
func Bad(flag bool, n uint32) uint32 {
	if n == 0 { return 0 }
	return Bad(flag, n - 1)
}
`,
			reqSym:  "Bad",
			wantSub: "has non-integer type",
		},
	}
}

func TestByValueStructAndArrayNotPromotedToMutOutParam(t *testing.T) {
	t.Parallel()
	src := `package sample

type state struct {
	closed bool
	seq    uint64
}

func Step(st state, ok bool) (state, bool) {
	if !ok {
		st.closed = true
		return st, false
	}
	st.seq++
	return st, true
}

func MutArrCopy(a [4]byte) byte {
	a[0] = 42
	return a[0]
}
`
	text := generateSingleUnitLean(t, src, "Step")
	wantStep := "def Step (st : state) (ok : Bool) : (state) × (Bool) :="
	if !strings.Contains(text, wantStep) {
		t.Fatalf("expected exact 2-tuple signature %q, got:\n%s", wantStep, text)
	}
	wantArr := "def MutArrCopy (a : Array (UInt8)) : UInt8 :="
	if !strings.Contains(text, wantArr) {
		t.Fatalf("expected exact scalar return signature %q, got:\n%s", wantArr, text)
	}
}

func TestStructTypeAliasEmitsNamedAbbrevNotUnit(t *testing.T) {
	t.Parallel()
	src := `package sample

type innerPoint struct {
	x uint64
	y uint64
}

type PublicPoint = innerPoint

func MakePoint(x, y uint64) PublicPoint {
	return PublicPoint{x: x, y: y}
}
`
	text := generateSingleUnitLean(t, src, "MakePoint")
	if strings.Contains(text, ":= Unit") {
		t.Fatalf("struct alias erased to Unit:\n%s", text)
	}
	idxStruct := strings.Index(text, "structure innerPoint where")
	idxAlias := strings.Index(text, "abbrev PublicPoint := innerPoint")
	if idxStruct < 0 || idxAlias < 0 || idxStruct > idxAlias {
		t.Fatalf("expected structure innerPoint before abbrev PublicPoint := innerPoint:\n%s", text)
	}
}

func TestControlFlowContinueInNonTerminalIfAndReturningLoop(t *testing.T) {
	t.Parallel()
	src := `package sample

func SumSkip(n int) int {
	acc := 0
	for i := 0; i < n; i++ {
		if i > 0 {
			if i == 2 {
				continue
			}
			acc += 1
		}
		acc += 10
	}
	return acc
}

func IfReturningLoop(flag bool, n int) int {
	x := 0
	if flag {
		for i := 0; i < n; i++ {
			if i == 3 {
				return 99
			}
			x += i
		}
	}
	return x + 1
}

func FuelContinueRunsPost(n int) int {
	acc := 0
	for m := 1; m < n; m <<= 1 {
		if m == 2 {
			continue
		}
		acc += m
	}
	return acc
}
`
	text := generateSingleUnitLean(t, src, "SumSkip")
	if !strings.Contains(text, "Sum.inl") || !strings.Contains(text, "Sum.inr (LoopCtl.cont") {
		t.Fatalf("expected Sum.inl/Sum.inr LoopCtl.cont separation for non-terminal if continue:\n%s", text)
	}
	if !strings.Contains(text, "forFuelCtl") {
		t.Fatalf("expected forFuelCtl in FuelContinueRunsPost:\n%s", text)
	}
}

func TestBinaryEndianUsesBoundsCheckedSliceHelpersAndDecreasesU32(t *testing.T) {
	t.Parallel()
	src := `package sample

import "encoding/binary"

func RoundTrip(buf []byte, v uint32) uint32 {
	binary.LittleEndian.PutUint32(buf[0:4], v)
	return binary.LittleEndian.Uint32(buf[0:4])
}

//go2lean:decreases n
func CountDown(n uint32) uint32 {
	if n == 0 {
		return 0
	}
	return 1 + CountDown(n-1)
}

func FixedWidthLoops(lo uint32) uint32 {
	var acc uint32
	for i := uint8(1); i < 8; i++ {
		acc += uint32(i)
	}
	for j := uint32(8); j > lo; j-- {
		acc += j
	}
	return acc
}
`
	text := generateSingleUnitLean(t, src, "RoundTrip")
	for _, want := range []string{"sPutLE32", "sGetLE32", "termination_by (UInt32.toNat n)", "(u8 _idx"} {
		if !strings.Contains(text, want) {
			t.Fatalf("expected %q in generated Lean:\n%s", want, text)
		}
	}
}

func TestStaleLeanFilePruningPreservesHandwritten(t *testing.T) {
	t.Parallel()
	src := "package sample\nfunc Good(x uint32) uint32 { return x }\n"
	root, cfgPath := writeTempGoModule(t, src, "Good")
	outDir := filepath.Join(t.TempDir(), "GoModel")
	if err := os.MkdirAll(outDir, 0o750); err != nil {
		t.Fatalf("mkdir outDir: %v", err)
	}
	stalePath := filepath.Join(outDir, "StaleUnit.lean")
	rtPath := filepath.Join(outDir, "Runtime.lean")
	stdPath := filepath.Join(outDir, "StdCrypto.lean")
	for _, p := range []string{stalePath, rtPath, stdPath} {
		if err := os.WriteFile(p, []byte("-- marker\n"), 0o600); err != nil {
			t.Fatalf("write %s: %v", filepath.Base(p), err)
		}
	}
	if _, err := Generate(cfgPath, root, outDir, ""); err != nil {
		t.Fatalf("Generate failed: %v", err)
	}
	if _, err := os.Stat(stalePath); !os.IsNotExist(err) {
		t.Fatalf("expected StaleUnit.lean to be pruned, stat err = %v", err)
	}
	for _, p := range []string{rtPath, stdPath} {
		if _, err := os.Stat(p); err != nil {
			t.Fatalf("expected handwritten file %s preserved: %v", filepath.Base(p), err)
		}
	}
}

func TestCrossFileFuelMapIsolation(t *testing.T) {
	t.Parallel()
	root := t.TempDir()
	writeFileOrFail(t, filepath.Join(root, "go.mod"), "module example.com/testmod\n\ngo 1.26.0\n")
	pkgDir := filepath.Join(root, "sample")
	if err := os.MkdirAll(pkgDir, 0o750); err != nil {
		t.Fatalf("mkdir sample: %v", err)
	}
	fileA := "package sample\n\nfunc Annotated(x uint32) uint32 {\n\t//go2lean:fuel 8\n\tfor x != 0 {\n\t\tx = x - 1\n\t}\n\treturn x\n}\n"
	fileB := "package sample\n\nfunc Unannotated(x uint32) uint32 {\n\t// plain comment on line 4\n\tfor x != 1 {\n\t\tx = x + 3\n\t}\n\treturn x\n}\n"
	writeFileOrFail(t, filepath.Join(pkgDir, "a.go"), fileA)
	writeFileOrFail(t, filepath.Join(pkgDir, "b.go"), fileB)
	cfg := "version: 1\nlean_namespace: Spec.GoModel\nunits:\n" +
		"  - name: Sample\n" +
		"    go_pkg: example.com/testmod/sample\n" +
		"    files: [a.go, b.go]\n" +
		"    required_core_symbols: [Annotated, Unannotated]\n"
	cfgPath := filepath.Join(root, "go2lean.yml")
	writeFileOrFail(t, cfgPath, cfg)

	_, err := VerifySoundness(cfgPath, root)
	if err == nil || !strings.Contains(err.Error(), "unbounded or non-structural loop rejected") {
		t.Fatalf("expected cross-file fuel isolation to reject Unannotated loop, got: %v", err)
	}
}

func TestManifestRejectsInvalidStdCryptoBoolAndExcludedPull(t *testing.T) {
	t.Parallel()
	root := t.TempDir()
	writeFileOrFail(t, filepath.Join(root, "go.mod"), "module example.com/testmod\n\ngo 1.26.0\n")
	pkgDir := filepath.Join(root, "sample")
	if err := os.MkdirAll(pkgDir, 0o750); err != nil {
		t.Fatalf("mkdir sample: %v", err)
	}
	writeFileOrFail(t, filepath.Join(pkgDir, "core.go"), "package sample\nfunc Entry(x uint32) uint32 { return helper(x) }\n")
	writeFileOrFail(t, filepath.Join(pkgDir, "excl.go"), "package sample\nfunc helper(x uint32) uint32 { return x + 1 }\n")

	badBoolCfg := filepath.Join(root, "bad_bool.yml")
	writeFileOrFail(t, badBoolCfg, "version: 1\nlean_namespace: Spec.GoModel\nunits:\n"+
		"  - name: Sample\n    go_pkg: example.com/testmod/sample\n    std_crypto: maybe\n    files: [core.go]\n    required_core_symbols: [Entry]\n")
	if _, err := VerifySoundness(badBoolCfg, root); err == nil || !strings.Contains(err.Error(), "invalid std_crypto boolean") {
		t.Fatalf("expected invalid std_crypto boolean error, got: %v", err)
	}

	exclCfg := filepath.Join(root, "excl.yml")
	writeFileOrFail(t, exclCfg, "version: 1\nlean_namespace: Spec.GoModel\nunits:\n"+
		"  - name: Sample\n    go_pkg: example.com/testmod/sample\n    files: [core.go]\n    required_core_symbols: [Entry]\n"+
		"excluded_files:\n  - path: sample/excl.go\n    reason: intentionally excluded\n")
	if _, err := VerifySoundness(exclCfg, root); err == nil || !strings.Contains(err.Error(), "pulled from excluded file") {
		t.Fatalf("expected excluded file pull rejection, got: %v", err)
	}
}

func TestDisjointSubSlicesAccepted(t *testing.T) {
	t.Parallel()
	src := `package sample

func mutTwo(a, b []byte) {
	a[0] = 1
	b[0] = 2
}

func Good(buf []byte) {
	mutTwo(buf[0:4], buf[4:8])
}
`
	root, cfgPath := writeTempGoModule(t, src, "Good")
	outDir := filepath.Join(t.TempDir(), "GoModel")
	summary, err := Generate(cfgPath, root, outDir, "")
	if err != nil {
		t.Fatalf("disjoint sub-slices should pass: %v", err)
	}
	if summary.Units != 1 || summary.Funcs != 2 {
		t.Fatalf("unexpected summary: %+v", summary)
	}
}

func TestIdentifierSanitizerForbiddenAndKeywords(t *testing.T) {
	t.Parallel()
	src := `package sample

func CheckSanitized(in uint8, match uint8, where uint8, end uint8, externalMu bool, sorryVal uint8, axiomTag uint8, unsafeBits uint8, native_decide_v uint8, implemented_by_v uint8, partialSum uint8) uint8 {
	def := in ^ match ^ where ^ end ^ sorryVal ^ axiomTag ^ unsafeBits ^ native_decide_v ^ implemented_by_v ^ partialSum
	if externalMu {
		return def ^ 1
	}
	return def
}
`
	text := generateSingleUnitLean(t, src, "CheckSanitized")
	if hits := sanitize.ScanForbidden(text); len(hits) > 0 {
		t.Fatalf("forbidden tokens leaked into generated Lean: %v", hits)
	}
	for _, want := range []string{"in_go", "match_go", "where_go", "end_go", "def_go"} {
		if !strings.Contains(text, want) {
			t.Fatalf("expected mangled keyword %q in output:\n%s", want, text)
		}
	}
}

func TestRealRepoVerifyAndDeterministicGenerate(t *testing.T) {
	cfgPath := filepath.Join("..", "..", "verify", "go2lean.yml")
	repoRoot := filepath.Join("..", "..")

	sumVerify, err := VerifySoundness(cfgPath, repoRoot)
	if err != nil {
		t.Fatalf("VerifySoundness on real repo failed: %v", err)
	}
	if sumVerify.Units < 39 {
		t.Fatalf("expected at least 39 units, got %d", sumVerify.Units)
	}

	out1 := filepath.Join(t.TempDir(), "GoModel")
	out2 := filepath.Join(t.TempDir(), "GoModel")
	sum1, err := Generate(cfgPath, repoRoot, out1, "")
	if err != nil {
		t.Fatalf("Generate run 1 failed: %v", err)
	}
	sum2, err := Generate(cfgPath, repoRoot, out2, "")
	if err != nil {
		t.Fatalf("Generate run 2 failed: %v", err)
	}
	if sum1.Units != sum2.Units || sum1.Funcs != sum2.Funcs {
		t.Fatalf("non-deterministic summary: %+v vs %+v", sum1, sum2)
	}
	verifyGeneratedDirCleanAndEqual(t, out1, out2)
	verifyKeyCoreSymbolsPresent(t, out1)
}

func verifyGeneratedDirCleanAndEqual(t *testing.T, out1, out2 string) {
	t.Helper()
	entries, err := os.ReadDir(out1)
	if err != nil {
		t.Fatalf("ReadDir %s: %v", out1, err)
	}
	if len(entries) < 39 {
		t.Fatalf("expected >= 39 generated .lean files, got %d", len(entries))
	}
	for _, ent := range entries {
		compareCleanLeanFile(t, filepath.Join(out1, ent.Name()), filepath.Join(out2, ent.Name()))
	}
	umb1 := filepath.Join(filepath.Dir(out1), "GoModel.lean")
	umb2 := filepath.Join(filepath.Dir(out2), "GoModel.lean")
	compareCleanLeanFile(t, umb1, umb2)
}

func compareCleanLeanFile(t *testing.T, path1, path2 string) {
	t.Helper()
	b1, err := os.ReadFile(path1)
	if err != nil {
		t.Fatalf("read %s: %v", filepath.Base(path1), err)
	}
	b2, err := os.ReadFile(path2)
	if err != nil {
		t.Fatalf("read %s: %v", filepath.Base(path2), err)
	}
	if !bytes.Equal(b1, b2) {
		t.Fatalf("non-deterministic Lean output in %s", filepath.Base(path1))
	}
	if hits := sanitize.ScanForbidden(string(b1)); len(hits) > 0 {
		t.Fatalf("forbidden tokens %v in %s", hits, filepath.Base(path1))
	}
}

func verifyKeyCoreSymbolsPresent(t *testing.T, outDir string) {
	t.Helper()
	checks := map[string][]string{
		"AEGIS256.lean": {
			"-- Source: aead/aegis256/aegis256.go sha256=",
			"def aesRoundBitslice", "def aesSBoxBitsliced", "def aegisUpdateBitslice",
			"def state_init", "def state_keystream", "def state_finalize256",
		},
		"AESGCMSIV.lean": {
			"-- Source: aead/aesgcmsiv/aesgcmsiv.go sha256=",
			"def polyvalMul", "def polyvalMulHalf", "def xorBlock16", "def equal16", "sGetLE64", "sPutLE64",
		},
		"AuthBox.lean": {
			"def stepDataOrFinalFrame (st : authStreamState) (frameType : UInt8) (aeadOK : Bool) (sigOK : Bool) : (authStreamState) × (Bool) × (Bool) × (Bool)",
			"def stepDelegateFrame (st : authStreamState) (aeadOK : Bool) (sigOK : Bool) : (authStreamState) × (Bool) × (Bool)",
			"def stepRekeyFrame (st : authStreamState) (aeadOK : Bool) : (authStreamState) × (Bool)",
		},
		"Kernels.lean":    {"def MLKEMNTT", "def MLDSANTT", "def KeccakF1600Round", "def AEGISXTime"},
		"FNDSAInt.lean":   {"def NTTForward", "def NTTInverse", "def VerifyNormBound"},
		"VoleITH.lean":    {"def Field_Mul", "def GF256Inv"},
		"CascadeV2.lean":  {"def replayWindow_mark", "def replayWindow_check"},
		"XAES256GCM.lean": {"def cmacDeriveK1", "def xaesPrepareKDFBlocks"},
		"SubtleExt.lean":  {"def Copy32", "def EqualBytes", "def SelectMaskU8"},
		"Ed448.lean": {
			"-- Source: internal/ed448/ed448.go sha256=",
			"structure projPoint where", "abbrev ProjPoint := projPoint",
			"def feMul", "def scReduce114", "def ScReduceWide112", "def PointAdd", "def PointDouble",
		},
		"Decaf448.lean": {"def decafCTAbs", "def decafElligatorSelect"},
		"MLKEM.lean":    {"-- Source: kem/mlkem/core_verified.go sha256=", "def compressPolyU10", "def decompressPolyU10"},
		"SNTRUP.lean":   {"-- Source: kem/sntrup/poly.go sha256=", "def fqRecip", "def r3Mul", "def r3DivStepBit"},
		"HQC.lean":      {"-- Source: kem/hqc/code.go sha256=", "def gfInv", "def gfPow", "def rmHadamardTransform"},
		"Frodo.lean":    {"-- Source: kem/frodo/matrix.go sha256=", "def mulSB", "def mulBS", "def encodeMu", "def decodeMu"},
		"McEliece.lean": {"-- Source: kem/mceliece/ops.go sha256=", "def gfMul", "def gfInv", "def hasDuplicatePos"},
	}
	for file, syms := range checks {
		data, err := os.ReadFile(filepath.Join(outDir, file))
		if err != nil {
			t.Fatalf("missing generated file %s: %v", file, err)
		}
		text := string(data)
		for _, sym := range syms {
			if !strings.Contains(text, sym) {
				t.Fatalf("%s missing expected definition %q", file, sym)
			}
		}
		if file == "Ed448.lean" && strings.Contains(text, ":= Unit") {
			t.Fatalf("Ed448.lean contains erased Unit alias")
		}
		if file == "MLKEM.lean" && strings.Contains(text, "clearPoly") {
			t.Fatalf("MLKEM.lean unexpectedly contains clearPoly with nil comparison")
		}
	}
}

func generateSingleUnitLean(t *testing.T, goSrc, reqSym string) string {
	t.Helper()
	root, cfgPath := writeTempGoModule(t, goSrc, reqSym)
	outDir := filepath.Join(t.TempDir(), "GoModel")
	if _, err := Generate(cfgPath, root, outDir, ""); err != nil {
		t.Fatalf("Generate failed: %v", err)
	}
	data, err := os.ReadFile(filepath.Join(outDir, "Sample.lean"))
	if err != nil {
		t.Fatalf("read Sample.lean: %v", err)
	}
	return string(data)
}

func writeTempGoModule(t *testing.T, goSrc, reqSym string) (string, string) {
	t.Helper()
	root := t.TempDir()
	writeFileOrFail(t, filepath.Join(root, "go.mod"), "module example.com/testmod\n\ngo 1.26.0\n")
	pkgDir := filepath.Join(root, "sample")
	if err := os.MkdirAll(pkgDir, 0o750); err != nil {
		t.Fatalf("mkdir sample: %v", err)
	}
	writeFileOrFail(t, filepath.Join(pkgDir, "sample.go"), goSrc)
	cfg := "version: 1\nlean_namespace: Spec.GoModel\nunits:\n" +
		"  - name: Sample\n" +
		"    go_pkg: example.com/testmod/sample\n" +
		"    files: [sample.go]\n" +
		"    required_core_symbols: [" + reqSym + "]\n"
	cfgPath := filepath.Join(root, "go2lean.yml")
	writeFileOrFail(t, cfgPath, cfg)
	return root, cfgPath
}

func writeFileOrFail(t *testing.T, path, content string) {
	t.Helper()
	if err := os.WriteFile(path, []byte(content), 0o600); err != nil {
		t.Fatalf("write %s: %v", filepath.Base(path), err)
	}
}
