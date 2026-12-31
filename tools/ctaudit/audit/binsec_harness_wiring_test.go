package audit

import (
	"fmt"
	"strings"
	"testing"
)

type binsecWiringCase struct{ name, sig, args, body, want string }

const binsecWiringProduction = `package wiring

type Cell struct{ Value uint32 }
type Dispatcher interface{ Mix(uint32) uint32 }
type Embed struct{ Dispatcher }

func (c *Cell) Mix(x uint32) uint32 { return c.Value ^ x }
func (c *Cell) Clear() uint32 { c.Value = 0; return 0 }
func Prod(x uint32) uint32 { return x }
func Pred(b bool) bool { return b }
func Pair(x, y uint32) (uint32, uint32) { return x, y }
func ClearVal(p *uint32) uint32 { *p = 0; return 0 }
func Clear32(p *uint32) { *p = 0 }
func clearWord(p *uint32) { *p = 0 }
func ZeroizeVal(p *uint32) { *p = 0 }
func zeroizeWord(p *uint32) { *p = 0 }
func WipeVal(p *uint32) { *p = 0 }
func wipeWord(p *uint32) { *p = 0 }
func DestroyVal(p *uint32) { *p = 0 }
func destroyWord(p *uint32) { *p = 0 }
func Generic[T ~uint32](x T) T { return x }
func GenericPair[T, U ~uint32](x T, y U) uint32 { return uint32(x) ^ uint32(y) }
`

const binsecWiringPrelude = `package wiring

import (
	"unsafe"
	"gosuda.org/pqc/internal/subtleext"
)
`

const binsecWiringTestHelpers = `package wiring

type double struct{}
func (double) Mix(x uint32) uint32 { return x }
func helper(x uint32) uint32 { return x }
var testValue uint32

type testState struct{ Value uint32 }
`

const binsecFNDPath = "sign/exp/internal/fndsaint"

func TestBinsecValidWiringBatch(t *testing.T) {
	t.Parallel()
	cases := binsecValidWiringCases()
	root := writeBinsecWiringModule(t, cases)
	pkgs := loadBinsecWiringFixture(t, root)
	checkBinsecWiringCases(t, pkgs, cases)
	for _, tc := range []struct{ args, missing string }{
		{"S:4,P:4,S:4", ""},
		{"S:4,S:4,S:4", "secret parameter 2 (prodPtr)"},
	} {
		e := binsecManifestEntry{
			pkg: "./" + binsecFNDPath, buildMode: "purego", targetMode: "ptr",
			symbol: binsecModulePrefix + "/" + binsecFNDPath + ".binsecFNDSAIntVerifyNormStep", argSpec: tc.args,
		}
		assertBinsecResult(t, pkgs.checkEntry(e), tc.missing)
	}
}

func TestBinsecInvalidWiringBatch(t *testing.T) {
	t.Parallel()
	cases := append(binsecHygieneCases(), binsecKillCases()...)
	root := writeBinsecWiringModule(t, cases)
	pkgs := loadBinsecWiringFixture(t, root)
	checkBinsecWiringCases(t, pkgs, cases)
}

func checkBinsecWiringCases(t *testing.T, pkgs binsecPackageSet, cases []binsecWiringCase) {
	t.Helper()
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			mode := "ptr"
			if !strings.Contains(tc.args, ":") {
				mode = "scalar"
			}
			e := binsecManifestEntry{
				pkg: "./pkg/wiring", buildMode: "purego", targetMode: mode,
				symbol: binsecModulePrefix + "/pkg/wiring.binsec" + tc.name, argSpec: tc.args,
			}
			assertBinsecResult(t, pkgs.checkEntry(e), tc.want)
		})
	}
}

func loadBinsecWiringFixture(t *testing.T, root string) binsecPackageSet {
	t.Helper()
	pkgs, err := loadBinsecTypedPackages(t.Context(), root, "purego", []string{"./pkg/wiring", "./" + binsecFNDPath})
	if err != nil {
		t.Fatal(err)
	}
	return pkgs
}

func writeBinsecWiringModule(t *testing.T, cases []binsecWiringCase) string {
	t.Helper()
	var src strings.Builder
	src.WriteString(binsecWiringPrelude)
	// Keep imports needed by only one of the two batches used in both fixtures.
	src.WriteString("\nvar _ = unsafe.Sizeof(uint32(0))\nvar _ = subtleext.SelectMaskU32\n")
	for _, tc := range cases {
		fmt.Fprintf(&src, "\n//go:noinline\nfunc binsec%s%s { %s }\n", tc.name, tc.sig, tc.body)
	}
	return writeBinsecModule(t, map[string]string{
		"pkg/wiring/production.go":     binsecWiringProduction,
		"pkg/wiring/harness_test.go":   src.String(),
		"pkg/wiring/helpers_test.go":   binsecWiringTestHelpers,
		"internal/subtleext/subtle.go": "package subtleext\nfunc SelectMaskU32(x uint32) uint32 { return x }\nfunc Split(x uint32) (uint32, uint32) { return x, x }\n",
		binsecFNDPath + "/prod.go":     "package fndsaint\nfunc Prod(c uint32) uint32 { return c }\n",
		binsecFNDPath + "/fn_test.go": `package fndsaint
func binsecFNDSAIntVerifyNormStep(cPtr, prodPtr, s2Ptr *uint32) uint32 {
	return Prod(*cPtr) ^ *prodPtr ^ *s2Ptr
}
`,
	})
}

func binsecValidWiringCases() []binsecWiringCase {
	return []binsecWiringCase{
		{"Return", "(s *uint32) uint32", "S:4", `return Prod(*s)`, ""},
		{"BlankLHS", "(a, b *uint32)", "S:4,S:4", `_, _ = Pair(*a, *b)`, ""},
		{"ValueSpec", "(a, b *uint32)", "S:4,S:4", `var x, y = Pair(*a, *b); _, _ = x, y`, ""},
		{"Array", "(s *uint32)", "S:4", `var a [2]uint32; a[0] ^= *s; Prod(a[0]); clear(a[:])`, ""},
		{"Nested", "(s *uint32)", "S:4", `Prod(subtleext.SelectMaskU32(*s))`, ""},
		{"CopyThenClear", "(s *uint32)", "S:4", `v := *s; Clear32(s); Prod(v)`, ""},
		{"IfInit", "(s *uint32)", "S:4", `if v := *s; Prod(v) != 0 { return }`, ""},
		{"IfCond", "(s *uint32)", "S:4", `if Prod(*s) != 0 { return }`, ""},
		{"IntReturn", "(s uint16) int", "S", `return int(Prod(uint32(s)))`, ""},
		{"Writeback", "(s, out *uint32)", "S:4,P:4", `next := Prod(*s); *out = next`, ""},
		{"WritePropagates", "(s, out *uint32)", "S:4,P:4", `*out = *s; Prod(*out)`, ""},
		{"Receiver", "(s *Cell)", "S:4", `s.Mix(0)`, ""},
		{"MethodExpr", "(s *Cell)", "S:4", `(*Cell).Mix(s, 0)`, ""},
		{"TestField", "(s *testState)", "S:4", `Prod(s.Value)`, ""},
		{"GenericIndex", "(s *uint32)", "S:4", `(Generic[uint32])(*s)`, ""},
		{"GenericIndexList", "(s *uint32)", "S:4", `GenericPair[uint32,uint32](*s, 0)`, ""},
		{"TuplePropagation", "(s *uint32)", "S:4", `var _, y = subtleext.Split(*s); Prod(y)`, ""},
		{"ParallelSwap", "(a, b *uint32)", "S:4,S:4", `*a, *b = *b, *a; Pair(*a, *b)`, ""},
		{"TestVarShadowed", "(s *uint32)", "S:4", `testValue := *s; Prod(testValue)`, ""},
	}
}

func binsecHygieneCases() []binsecWiringCase {
	const noProd = "zero-duplication violation"
	const dynamic = "dynamic or interface call"
	const missing = "secret parameter 1 (s)"
	cases := []binsecWiringCase{
		{"MethodSpoof", "(s *uint32)", "S:4", `double{}.Mix(*s)`, noProd},
		{"TestHelper", "(s *uint32)", "S:4", `Prod(helper(*s))`, "call to test helper helper"},
		{"TestMethod", "(s *uint32)", "S:4", `Prod(*s); double{}.Mix(0)`, "call to test helper Mix"},
		{"TestVar", "(s *uint32)", "S:4", `Prod(*s); if false { _ = testValue }`, "reference to test variable"},
		{"Closure", "(s *uint32)", "S:4", `Prod(*s); func(){}()`, "function literals"},
		{"Interface", "(s *uint32)", "S:4", `var d Dispatcher = &Cell{}; d.Mix(*s); Prod(*s)`, dynamic},
		{"EmbeddedInterface", "(s *Cell)", "S:4", `e := Embed{Dispatcher: s}; e.Mix(s.Value); Prod(s.Value)`, dynamic},
		{"FunctionLocal", "(s *uint32)", "S:4", `fn := Prod; fn(*s); Prod(*s)`, dynamic},
		{"IndexedCall", "(s *uint32)", "S:4", `fn := [1]func(uint32)uint32{Prod}; fn[0](*s); Prod(*s)`, dynamic},
		{"FunctionShadowsProd", "(s *uint32)", "S:4", `Pair(*s,*s); Prod := helper; Prod(*s)`, dynamic},
		{"Copy", "(s *uint32)", "S:4", `Prod(*s); copy([]uint32{}, []uint32{*s})`, "builtin copy"},
		{"Append", "(s *uint32)", "S:4", `Prod(*s); _ = append([]uint32{}, *s)`, "builtin append"},
		{"Deferred", "(s *uint32)", "S:4", `defer Prod(*s)`, noProd},
		{"Goroutine", "(s *uint32)", "S:4", `go Prod(*s)`, noProd},
		{"Branch", "(s *uint32)", "S:4", `if *s != 0 { Prod(*s) }`, noProd},
		{"Loop", "(s *uint32)", "S:4", `for *s != 0 { Prod(*s) }`, noProd},
		{"ShortCircuit", "(s *uint32)", "S:4", `if *s != 0 || Prod(*s) != 0 { return }`, noProd},
		{"UnsafeUnevaluatedCall", "(s *uint32)", "S:4", `_ = unsafe.Sizeof(Prod(*s))`, noProd},
		{"ForeignOnlySink", "(s *uint32) uint32", "S:4", `_ = subtleext.SelectMaskU32(*s); return Prod(0)`, missing},
		{"WriteOnlySink", "(s, out *uint32)", "S:4,P:4", `*out = *s; Prod(0)`, missing},
		{"ReturnOnlySink", "(s *uint32) uint32", "S:4", `return Prod(0) ^ *s`, missing},
		{"BuiltinClear", "(s *[4]byte)", "S:4", `clear(s[:])`, noProd},
	}
	for _, zero := range []string{"clearWord", "Clear32", "zeroizeWord", "ZeroizeVal", "wipeWord", "WipeVal", "destroyWord", "DestroyVal"} {
		cases = append(cases, binsecWiringCase{"Only" + zero, "(s *uint32)", "S:4", zero + "(s)", noProd})
	}
	return cases
}

func binsecKillCases() []binsecWiringCase {
	const missing = "secret parameter 1 (s)"
	return []binsecWiringCase{
		{"PointerAssign", "(s *uint32)", "S:4", `var z uint32; (s) = &z; Prod(*s)`, missing},
		{"ScalarAssign", "(s uint32)", "S", `s = 0; Prod(s)`, missing},
		{"ShadowedValue", "(s *uint32)", "S:4", `if s := uint32(0); Prod(s) != 0 { return }`, missing},
		{"PartialRedeclare", "(s *uint32)", "S:4", `var z uint32; s, tmp := &z, 0; Prod(*s + uint32(tmp))`, missing},
		{"IfInitKill", "(s *uint32)", "S:4", `var z uint32; if s = &z; Prod(*s) != 0 { return }`, missing},
		{"ParallelKill", "(s *uint32)", "S:4", `*s, _ = 0, *s; Prod(*s)`, missing},
		{"DerefKill", "(s *uint32)", "S:4", `*s = 0; Prod(*s)`, missing},
		{"ParenDerefKill", "(s *uint32)", "S:4", `(*s) = 0; Prod(*s)`, missing},
		{"AddressDerefKill", "(s *uint32)", "S:4", `*&(*s) = 0; Prod(*s)`, missing},
		{"OtherSecretOverwrite", "(s, other *uint32)", "S:4,S:4", `*s = *other; Pair(*s, *other)`, missing},
		{"ZeroExprStmt", "(s *uint32)", "S:4", `Clear32(s); Prod(*s)`, missing},
		{"ZeroAssignment", "(s *uint32)", "S:4", `_ = ClearVal(s); Prod(*s)`, missing},
		{"ZeroValueSpec", "(s *uint32)", "S:4", `var _ = ClearVal(s); Prod(*s)`, missing},
		{"ZeroReturn", "(s *uint32) uint32", "S:4", `return uint32(ClearVal(s)) + Prod(*s)`, missing},
		{"ZeroIfInit", "(s *uint32)", "S:4", `if z := ClearVal(s); Prod(*s) == z { return }`, missing},
		{"ZeroIfCond", "(s *uint32)", "S:4", `if ClearVal(s) == Prod(*s) { return }`, missing},
		{"ZeroNestedArg", "(s *uint32)", "S:4", `Pair(*s, ClearVal(s))`, missing},
		{"ZeroMethodValue", "(s *Cell)", "S:4", `s.Clear(); Prod(s.Value)`, missing},
		{"ZeroMethodExpr", "(s *Cell)", "S:4", `Pair(s.Value, (*Cell).Clear(s))`, missing},
		{"ZeroBuiltinClear", "(s *[4]uint32)", "S:16", `clear(s[:]); Prod(s[0])`, missing},
		{"ShortCircuitArg", "(s *uint32)", "S:4", `Pred(false && *s != 0)`, missing},
		{"ShortCircuitStaged", "(s *uint32)", "S:4", `v := true || *s != 0; Pred(v)`, missing},
		{"BlankDiscard", "(s *uint32)", "S:4", `_ = *s; Prod(0)`, missing},
		{"ConditionalRead", "(s *uint32)", "S:4", `Prod(0); if *s != 0 { Prod(*s) }`, missing},
		{"LenOnly", "(s *[4]byte)", "S:4", `Prod(uint32(len(s[:])))`, missing},
		{"CapOnly", "(s *[4]byte)", "S:4", `Prod(uint32(cap(s[:])))`, missing},
		{"SizeofOnly", "(s *uint32)", "S:4", `Prod(uint32(unsafe.Sizeof(*s)))`, missing},
		{"AlignofOnly", "(s *uint32)", "S:4", `Prod(uint32(unsafe.Alignof(*s)))`, missing},
		{"OffsetofOnly", "(s *Cell)", "S:4", `Prod(uint32(unsafe.Offsetof(s.Value)))`, missing},
	}
}
