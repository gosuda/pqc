package audit

import (
	"context"
	"strings"
	"testing"
)

func TestMemSafeGatePackageIsolation(t *testing.T) {
	t.Setenv("GOOS", "windows")
	t.Setenv("GOARCH", "386")
	t.Setenv("CGO_ENABLED", "1")
	t.Setenv("GOEXPERIMENT", "unknown_experiment")
	t.Setenv("GOFLAGS", "-tags=forbidden")
	root := makeMemSafeRepo(t, "", map[string]string{
		"root.go": "package msneg\n",
		"sub/check_linux_amd64.go": `//go:build !cgo && !forbidden

package sub

func Read(a, b []byte, i int) byte { return a[i] + b[i] }
`,
		"sub/other.go": `//go:build !linux || !amd64 || cgo || forbidden

package sub

func Fail() { panic("wrong build target") }
`,
	})
	for _, tc := range []struct {
		name    string
		caps    map[string]map[string]int
		enforce bool
		want    string
	}{
		{"within cap", map[string]map[string]int{"sub": {"oob-index": 2}}, true, ""},
		{"cannot borrow root cap", map[string]map[string]int{".": {"oob-index": 1}, "sub": {"oob-index": 1}}, true, `package "sub" exceeds oob-index ratchet cap (2 > 1)`},
		{"unlisted package has zero cap", map[string]map[string]int{}, true, `package "sub" exceeds oob-index ratchet cap (1 > 0)`},
		{"stale kind in audited package", map[string]map[string]int{"sub": {"oob-index": 2, "nil-field": 1}}, true, `package "sub" has stale nil-field ratchet cap`},
		{"numerical checks disabled", map[string]map[string]int{"sub": {"oob-index": 1, "nil-field": 1}}, false, ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			err := checkMemSafeGate(context.Background(), root, memSafeGateOpts{
				skipCoverageCheck: true,
				enforceRatchet:    tc.enforce,
				ratchetOverride:   tc.caps,
			})
			assertMemSafeGateError(t, err, tc.want)
		})
	}
}

func TestMemSafeGateBoundMethodAttribution(t *testing.T) {
	t.Parallel()
	root := makeMemSafeRepo(t, "", map[string]string{
		"root.go": `package msneg

type Value interface { Get() byte }
func Bind(v Value) func() func() byte {
	return func() func() byte { return v.Get }
}
`,
		"sub/bind.go": `package sub

import "example.com/msneg"

func Bind(v msneg.Value) func() byte { return v.Get }
`,
	})
	report, err := runMemSafeAudit(context.Background(), root)
	if err != nil {
		t.Fatal(err)
	}
	got := make(map[string]int)
	for _, finding := range report.Findings {
		if finding.kind == "nil-iface-call" && strings.Contains(finding.fnName, "$bound") {
			got[finding.pkg]++
		}
	}
	if got["."] != 1 || got["sub"] != 1 || len(got) != 2 {
		t.Fatalf("bound method findings should belong to both callers, got %v from %v", got, report.Findings)
	}
}

func TestMemSafeGateMalformedCaps(t *testing.T) {
	t.Parallel()
	for _, tc := range []struct {
		name string
		caps map[string]int
		want string
	}{
		{"empty", map[string]int{}, "has no caps"},
		{"fatal even at zero", map[string]int{"nil-deref": 0}, `has forbidden kind "nil-deref"`},
		{"unknown", map[string]int{"future-kind": 1}, `has forbidden kind "future-kind"`},
		{"zero", map[string]int{"oob-index": 0}, "has nonpositive cap 0"},
		{"negative", map[string]int{"oob-index": -1}, "has nonpositive cap -1"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			report := memSafeReport{TargetPkgs: map[string]bool{".": true}}
			opts := memSafeGateOpts{skipCoverageCheck: true, ratchetOverride: map[string]map[string]int{".": tc.caps}}
			assertMemSafeGateError(t, validateMemSafeReport(report, opts), tc.want)
			opts.enforceRatchet = true
			assertMemSafeGateError(t, validateMemSafeReport(report, opts), tc.want)
		})
	}
}

func TestMemSafeGateUnauditedCaps(t *testing.T) {
	t.Parallel()
	root := makeMemSafeRepo(t, "", map[string]string{
		"root.go":                            "package msneg\n",
		"docs/notes.txt":                     "not a Go package",
		"tools/ctaudit/tool.go":              "package tool\n",
		"sign/stateful/statefultest/test.go": "package statefultest\n",
	})
	report, err := runMemSafeAudit(context.Background(), root)
	if err != nil {
		t.Fatal(err)
	}
	for _, pkg := range []string{"docs", "tools/ctaudit", "sign/stateful/statefultest"} {
		t.Run(pkg, func(t *testing.T) {
			t.Parallel()
			opts := memSafeGateOpts{skipCoverageCheck: true, ratchetOverride: map[string]map[string]int{pkg: {"oob-index": 1}}}
			assertMemSafeGateError(t, validateMemSafeReport(report, opts), "")
			opts.enforceRatchet = true
			assertMemSafeGateError(t, validateMemSafeReport(report, opts), "is not audited")
		})
	}
}

func TestMemSafeGateMandatoryChecks(t *testing.T) {
	t.Parallel()
	for _, enforce := range []bool{false, true} {
		opts := memSafeGateOpts{enforceRatchet: enforce, ratchetOverride: map[string]map[string]int{}}
		for _, tc := range []struct {
			stats memSafeStats
			want  string
		}{
			{memSafeStats{}, "expected 1 audited module"},
			{memSafeStats{Modules: 1}, "expected >= 45 audited production packages"},
			{memSafeStats{Modules: 1, Packages: 45}, "expected >= 700 checked Gobra boundary calls"},
		} {
			assertMemSafeGateError(t, validateMemSafeReport(memSafeReport{Stats: tc.stats}, opts), tc.want)
		}
		for _, kind := range []string{"gobra-precond", "unrecorded-gobra-call", "panic", "slice-to-array-ptr", "type-assert", "div-by-zero", "signed-div-overflow", "make-chan", "nil-deref", "nil-store", "nil-map", "future-kind"} {
			report := memSafeReport{
				Stats:    memSafeStats{Modules: 1, Packages: 45, GobraBoundaryCalls: 700},
				Findings: []memSafeFinding{{pkg: ".", kind: kind}},
			}
			assertMemSafeGateError(t, validateMemSafeReport(report, opts), "forbidden "+kind+" finding")
		}
	}
}

func assertMemSafeGateError(t *testing.T, err error, want string) {
	t.Helper()
	if want == "" {
		if err != nil {
			t.Fatalf("unexpected gate error: %v", err)
		}
		return
	}
	if err == nil || !strings.Contains(err.Error(), want) {
		t.Fatalf("gate error %v, want %q", err, want)
	}
}
