package verify

import (
	"bufio"
	"fmt"
	"os"
	"strings"
)

// KernelSpec is a parsed entry from verify/pqctv.yml.
type KernelSpec struct {
	Name           string
	GoPkg          string
	GoFunc         string
	CSymbol        string
	SMTSpec        string
	ArrayKind      string
	SecretArgs     []string
	PublicArgs     []string
	Preconds       []string
	DisjointPtrs   [][2]string
	TierBUnsafe    bool
	WrapAllowedOps []string
}

// ResolvedArrayKind returns the explicit array_kind if configured, falling back to
// backward-compatible kernel name classification for legacy manifests.
func (ks KernelSpec) ResolvedArrayKind() string {
	if ks.ArrayKind != "" {
		return ks.ArrayKind
	}
	switch ks.Name {
	case "GF2XorBlock8PureGo", "GF2XorBlock8":
		return "gf2_xor8"
	case "KeccakF1600Round":
		return "keccak_round"
	default:
		return ""
	}
}

// Manifest holds the parsed verify/pqctv.yml verification contract.
type Manifest struct {
	Version  int
	SpecSMT  string
	CHarness string
	Kernels  []KernelSpec
}

// ParseManifest parses and validates verify/pqctv.yml, failing closed on unknown keys or incomplete entries.
func ParseManifest(path string) (Manifest, error) {
	f, err := os.Open(path) //nolint:gosec // manifest path provided by caller/CLI
	if err != nil {
		return Manifest{}, fmt.Errorf("pqctv: open manifest: %w", err)
	}
	defer f.Close()

	var m Manifest
	var cur *KernelSpec
	scanner := bufio.NewScanner(f)
	for scanner.Scan() {
		line := strings.TrimSpace(scanner.Text())
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		var parseErr error
		cur, parseErr = parseManifestLine(&m, cur, line)
		if parseErr != nil {
			return Manifest{}, parseErr
		}
	}
	if err := scanner.Err(); err != nil {
		return Manifest{}, fmt.Errorf("pqctv: scan manifest: %w", err)
	}
	if cur != nil {
		m.Kernels = append(m.Kernels, *cur)
	}
	return validateManifest(m)
}

func parseManifestLine(m *Manifest, cur *KernelSpec, line string) (*KernelSpec, error) {
	if nameRaw, ok := strings.CutPrefix(line, "- name:"); ok {
		if cur != nil {
			m.Kernels = append(m.Kernels, *cur)
		}
		return &KernelSpec{Name: trimYAMLVal(nameRaw)}, nil
	}
	if line == "kernels:" {
		return cur, nil
	}
	k, v, ok := strings.Cut(line, ":")
	if !ok {
		return cur, fmt.Errorf("pqctv: malformed manifest line %q", line)
	}
	key, val := strings.TrimSpace(k), trimYAMLVal(v)
	if cur == nil {
		return nil, applyTopLevelField(m, key, val)
	}
	return cur, applyKernelField(cur, key, val)
}

func applyTopLevelField(m *Manifest, key, val string) error {
	switch key {
	case "version":
		if val != "1" {
			return fmt.Errorf("pqctv: unsupported manifest version %q", val)
		}
		m.Version = 1
	case "spec_smt":
		m.SpecSMT = val
	case "c_harness":
		m.CHarness = val
	default:
		return fmt.Errorf("pqctv: unknown manifest key %q", key)
	}
	return nil
}

func applyKernelField(cur *KernelSpec, key, val string) error {
	if applyKernelStringField(cur, key, val) {
		return nil
	}
	return applyKernelListField(cur, key, val)
}

func applyKernelStringField(cur *KernelSpec, key, val string) bool {
	switch key {
	case "go_pkg":
		cur.GoPkg = val
	case "go_func":
		cur.GoFunc = val
	case "c_symbol":
		cur.CSymbol = val
	case "smt_spec":
		cur.SMTSpec = val
	case "array_kind":
		cur.ArrayKind = val
	case "tier_b_unsafe":
		cur.TierBUnsafe = val == "true"
	default:
		return false
	}
	return true
}

func applyKernelListField(cur *KernelSpec, key, val string) error {
	switch key {
	case "secret_args":
		cur.SecretArgs = parseYAMLStringList(val)
	case "public_args":
		cur.PublicArgs = parseYAMLStringList(val)
	case "preconds":
		cur.Preconds = parseYAMLStringList(val)
	case "wrap_allowed_ops":
		cur.WrapAllowedOps = parseYAMLStringList(val)
	case "disjoint_ptrs":
		cur.DisjointPtrs = parseYAMLPairs(val)
	default:
		return fmt.Errorf("pqctv: unknown kernel key %q", key)
	}
	return nil
}

func validateManifest(m Manifest) (Manifest, error) {
	if m.Version != 1 {
		return Manifest{}, fmt.Errorf("pqctv: manifest missing version: 1")
	}
	if len(m.Kernels) == 0 {
		return Manifest{}, fmt.Errorf("pqctv: manifest defines zero kernels")
	}
	if m.CHarness == "" && m.SpecSMT == "" {
		return Manifest{}, fmt.Errorf("pqctv: Go-only manifest (empty c_harness) must specify spec_smt")
	}
	for _, k := range m.Kernels {
		if err := validateKernelSpec(k); err != nil {
			return Manifest{}, err
		}
	}
	return m, nil
}

func validateKernelSpec(k KernelSpec) error {
	if k.Name == "" || k.GoPkg == "" || k.GoFunc == "" {
		return fmt.Errorf("pqctv: incomplete kernel entry %+v", k)
	}
	if k.CSymbol == "" && k.SMTSpec == "" {
		return fmt.Errorf("pqctv: Go-only kernel %s (empty c_symbol) must specify smt_spec", k.Name)
	}
	if k.ArrayKind != "" && k.ArrayKind != "gf2_xor8" && k.ArrayKind != "keccak_round" {
		return fmt.Errorf("pqctv: unsupported array_kind %q for kernel %s", k.ArrayKind, k.Name)
	}
	return nil
}

func trimYAMLVal(s string) string {
	return strings.Trim(strings.TrimSpace(s), `"'`)
}

func parseYAMLStringList(s string) []string {
	s = strings.TrimSpace(strings.TrimSuffix(strings.TrimPrefix(strings.TrimSpace(s), "["), "]"))
	if s == "" {
		return nil
	}
	parts := strings.Split(s, ",")
	out := make([]string, 0, len(parts))
	for _, p := range parts {
		if v := trimYAMLVal(p); v != "" {
			out = append(out, v)
		}
	}
	return out
}

func parseYAMLPairs(s string) [][2]string {
	s = strings.TrimSpace(strings.TrimSuffix(strings.TrimPrefix(strings.TrimSpace(s), "["), "]"))
	var out [][2]string
	for {
		openIdx := strings.IndexByte(s, '[')
		closeIdx := strings.IndexByte(s, ']')
		if openIdx < 0 || closeIdx <= openIdx {
			break
		}
		items := parseYAMLStringList(s[openIdx : closeIdx+1])
		if len(items) == 2 {
			out = append(out, [2]string{items[0], items[1]})
		}
		s = s[closeIdx+1:]
	}
	return out
}
