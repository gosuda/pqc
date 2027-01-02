package audit

import (
	"context"
	"fmt"
	"maps"
	"slices"
)

// Go 1.27 linux/amd64 caps. The release check also compares exact locations,
// constructors and source hashes against verify/memory-contracts.json.
// Missing package/kind pairs have a cap of zero.
var memSafePackageRatchet = map[string]map[string]int{
	"aead/aegis256":                    {"nil-array-index": 2, "nil-array-slice": 2, "nil-field": 2},
	"aead/aesgcmsiv":                   {"nil-array-slice": 2, "nil-field": 2},
	"aead/xaes256gcm":                  {"nil-iface-call": 3},
	"authbox":                          {"nil-field": 5, "nil-func-call": 10, "oob-slice": 16},
	"cascade":                          {"make-slice": 8, "nil-field": 33, "nil-iface-call": 31, "oob-index": 22, "oob-slice": 69},
	"cascade/cookie":                   {"oob-index": 4},
	"cascade/netconn":                  {"nil-func-call": 1, "oob-slice": 1},
	"curve/decaf448":                   {"oob-slice": 1},
	"hpke":                             {"make-slice": 3, "nil-func-call": 3, "nil-iface-call": 2, "oob-slice": 4},
	"internal/boxaead":                 {"make-slice": 1, "nil-field": 3, "oob-slice": 19},
	"internal/cascade":                 {"make-slice": 5, "nil-field": 1, "nil-iface-call": 16, "oob-index": 17, "oob-slice": 8},
	"internal/ctxaead":                 {"nil-iface-call": 2},
	"internal/ed448":                   {"nil-array-index": 16, "nil-field": 17, "oob-index": 9},
	"internal/keccak":                  {"nil-field": 38, "oob-index": 4, "oob-slice": 3},
	"internal/kemtest":                 {"nil-func-call": 2},
	"internal/kernels":                 {"nil-array-index": 45, "oob-index": 4},
	"internal/wire":                    {"oob-slice": 2},
	"kem/frodo":                        {"nil-field": 18, "oob-index": 13, "oob-slice": 1},
	"kem/hqc":                          {"nil-field": 13, "nil-func-call": 1, "oob-index": 6, "oob-slice": 11},
	"kem/hybrid/mlkemecdh":             {"nil-iface-call": 1},
	"kem/hybrid/openssh":               {"nil-iface-call": 1},
	"kem/hybrid/xwing":                 {"nil-iface-call": 1},
	"kem/mceliece":                     {"make-slice": 1, "nil-array-index": 4, "nil-field": 5, "nil-func-call": 2, "oob-index": 16, "oob-slice": 2},
	"kem/mlkem":                        {"oob-index": 1},
	"kem/sntrup":                       {"nil-field": 14, "oob-index": 6, "oob-slice": 1},
	"pqcfile":                          {"nil-iface-call": 2},
	"sealbox":                          {"nil-field": 2, "oob-slice": 6},
	"secretbox":                        {"oob-slice": 7},
	"sign/exp/faest":                   {"nil-field": 1, "oob-index": 9, "oob-slice": 12},
	"sign/exp/fndsa":                   {"make-slice": 3, "nil-field": 16, "oob-index": 65, "oob-slice": 9},
	"sign/exp/internal/fndsaint":       {"oob-index": 14},
	"sign/exp/internal/voleith":        {"make-slice": 2, "nil-field": 12, "oob-index": 16, "oob-slice": 30},
	"sign/exp/mayo":                    {"make-slice": 6, "oob-index": 67, "oob-slice": 42},
	"sign/exp/sdith":                   {"make-slice": 3, "nil-field": 7, "oob-index": 19, "oob-slice": 9},
	"sign/exp/uov":                     {"make-slice": 3, "oob-index": 35, "oob-slice": 25},
	"sign/mldsa":                       {"oob-index": 3},
	"sign/slhdsa":                      {"oob-index": 1, "oob-slice": 5},
	"sign/stateful":                    {"nil-field": 20},
	"sign/stateful/internal/statecore": {"oob-slice": 3},
	"sign/stateful/lms":                {"nil-field": 1, "nil-func-call": 1},
	"sign/stateful/xmss":               {"nil-func-call": 1, "oob-slice": 1},
	"x509key":                          {"oob-slice": 11},
}

type memSafeGateOpts struct {
	skipCoverageCheck bool
	enforceRatchet    bool
	ratchetOverride   map[string]map[string]int
}

type memSafeFindingKey struct {
	pkg  string
	kind string
}

// CheckMemSafeGate enforces coverage and rejects fatal findings on all supported Go
// versions. Go 1.27 and later also enforce the per-package heuristic ratchet.
func CheckMemSafeGate(ctx context.Context, repoRoot string) error {
	return checkMemSafeGate(ctx, repoRoot, memSafeGateOpts{enforceRatchet: enforceMemSafeRatchet})
}

func checkMemSafeGate(ctx context.Context, repoRoot string, opts memSafeGateOpts) error {
	report, err := runMemSafeAudit(ctx, repoRoot)
	if err != nil {
		return err
	}
	return validateMemSafeReport(report, opts)
}

func validateMemSafeReport(report memSafeReport, opts memSafeGateOpts) error {
	caps := opts.ratchetOverride
	if caps == nil {
		caps = memSafePackageRatchet
	}
	if !opts.skipCoverageCheck {
		if err := checkMemSafeCoverage(report.Stats); err != nil {
			return err
		}
	}
	if err := validateMemSafeCaps(report, caps, opts.enforceRatchet); err != nil {
		return err
	}
	var counts map[memSafeFindingKey]int
	if opts.enforceRatchet {
		counts = make(map[memSafeFindingKey]int)
	}
	for _, finding := range report.Findings {
		if err := checkMemSafeFinding(finding, caps, counts); err != nil {
			return err
		}
	}
	if counts != nil {
		return checkStaleMemSafeCaps(caps, counts)
	}
	return nil
}

func checkMemSafeCoverage(stats memSafeStats) error {
	if stats.Modules != 1 {
		return fmt.Errorf("memsafe-gate: expected 1 audited module (root), got %d", stats.Modules)
	}
	if stats.Packages < 45 {
		return fmt.Errorf("memsafe-gate: expected >= 45 audited production packages, got %d", stats.Packages)
	}
	if stats.GobraBoundaryCalls < 700 {
		return fmt.Errorf("memsafe-gate: expected >= 700 checked Gobra boundary calls, got %d", stats.GobraBoundaryCalls)
	}
	return nil
}

func validateMemSafeCaps(report memSafeReport, caps map[string]map[string]int, enforce bool) error {
	for _, pkg := range slices.Sorted(maps.Keys(caps)) {
		if enforce && !report.TargetPkgs[pkg] {
			return fmt.Errorf("memsafe-gate: ratchet package %q is not audited", pkg)
		}
		if err := validateMemSafePackageCaps(pkg, caps[pkg]); err != nil {
			return err
		}
	}
	return nil
}

func validateMemSafePackageCaps(pkg string, caps map[string]int) error {
	if len(caps) == 0 {
		return fmt.Errorf("memsafe-gate: ratchet package %q has no caps", pkg)
	}
	for _, kind := range slices.Sorted(maps.Keys(caps)) {
		if !isMemSafeHeuristic(kind) {
			return fmt.Errorf("memsafe-gate: ratchet package %q has forbidden kind %q", pkg, kind)
		}
		if caps[kind] <= 0 {
			return fmt.Errorf("memsafe-gate: ratchet package %q kind %q has nonpositive cap %d", pkg, kind, caps[kind])
		}
	}
	return nil
}

func isMemSafeHeuristic(kind string) bool {
	switch kind {
	case "make-slice", "nil-array-index", "nil-array-slice", "nil-field", "nil-func-call", "nil-iface-call", "oob-index", "oob-slice":
		return true
	default:
		return false
	}
}

func checkMemSafeFinding(finding memSafeFinding, caps map[string]map[string]int, counts map[memSafeFindingKey]int) error {
	if !isMemSafeHeuristic(finding.kind) {
		return fmt.Errorf("memsafe-gate: package %q has forbidden %s finding: %s", finding.pkg, finding.kind, finding)
	}
	if counts == nil {
		return nil
	}
	key := memSafeFindingKey{pkg: finding.pkg, kind: finding.kind}
	counts[key]++
	if cap := caps[key.pkg][key.kind]; counts[key] > cap {
		return fmt.Errorf("memsafe-gate: package %q exceeds %s ratchet cap (%d > %d): %s", key.pkg, key.kind, counts[key], cap, finding)
	}
	return nil
}

func checkStaleMemSafeCaps(caps map[string]map[string]int, counts map[memSafeFindingKey]int) error {
	for _, pkg := range slices.Sorted(maps.Keys(caps)) {
		for _, kind := range slices.Sorted(maps.Keys(caps[pkg])) {
			if counts[memSafeFindingKey{pkg: pkg, kind: kind}] == 0 {
				return fmt.Errorf("memsafe-gate: package %q has stale %s ratchet cap (no findings)", pkg, kind)
			}
		}
	}
	return nil
}
