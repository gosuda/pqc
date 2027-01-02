// Package extract loads production Go protocol packages in a single SSA+VTA pass,
// proves public API reachability, lifts target protocol helpers fail-closed into
// ir.ProgramIR, and cross-checks extracted domains against spec/protocol/*.yml.
package extract

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"
)

// ProtocolYAML holds the parsed fields from one spec/protocol/*.yml file.
type ProtocolYAML struct {
	File         string
	Family       string
	DomainPrefix string
	Domains      map[string]string
	Scenarios    []string
}

// SpecSet aggregates all parsed spec/protocol/*.yml files keyed by family name.
type SpecSet struct {
	ByFamily  map[string]*ProtocolYAML
	Scenarios []string
}

// LoadSpecSet parses all *.yml files under specDir with strict duplicate checks.
func LoadSpecSet(specDir string) (*SpecSet, error) {
	entries, err := os.ReadDir(specDir)
	if err != nil {
		return nil, fmt.Errorf("read spec dir %s: %w", specDir, err)
	}
	names := make([]string, 0, len(entries))
	for _, e := range entries {
		if !e.IsDir() && strings.HasSuffix(e.Name(), ".yml") {
			names = append(names, e.Name())
		}
	}
	slices.Sort(names)
	if len(names) == 0 {
		return nil, fmt.Errorf("spec dir %s contains no .yml files", specDir)
	}
	return parseSpecFiles(specDir, names)
}

func parseSpecFiles(specDir string, names []string) (*SpecSet, error) {
	out := &SpecSet{ByFamily: make(map[string]*ProtocolYAML, len(names))}
	seenScenarios := make(map[string]string)
	for _, name := range names {
		raw, err := os.ReadFile(filepath.Join(specDir, name)) //nolint:gosec // repo spec file
		if err != nil {
			return nil, fmt.Errorf("read %s: %w", name, err)
		}
		spec, err := parseProtocolYAML(name, string(raw))
		if err != nil {
			return nil, err
		}
		if _, dup := out.ByFamily[spec.Family]; dup {
			return nil, fmt.Errorf("duplicate protocol family %q in %s", spec.Family, name)
		}
		out.ByFamily[spec.Family] = spec
		if err := recordScenarios(out, seenScenarios, spec); err != nil {
			return nil, err
		}
	}
	slices.Sort(out.Scenarios)
	return out, nil
}

func recordScenarios(out *SpecSet, seen map[string]string, spec *ProtocolYAML) error {
	for _, sc := range spec.Scenarios {
		if prev, dup := seen[sc]; dup {
			return fmt.Errorf("duplicate security scenario %q in %s and %s", sc, prev, spec.File)
		}
		seen[sc] = spec.File
		out.Scenarios = append(out.Scenarios, sc)
	}
	return nil
}

func parseProtocolYAML(file, content string) (*ProtocolYAML, error) {
	spec := &ProtocolYAML{File: file, Domains: make(map[string]string)}
	section := ""
	lines := strings.Split(strings.ReplaceAll(content, "\r\n", "\n"), "\n")
	for lineNo, line := range lines {
		trimmed := strings.TrimSpace(line)
		if trimmed == "" || strings.HasPrefix(trimmed, "#") {
			continue
		}
		if strings.HasPrefix(line, "\t") {
			return nil, fmt.Errorf("%s:%d: tab indentation is not allowed in YAML", file, lineNo+1)
		}
		var err error
		section, err = applyYAMLLine(spec, section, line, lineNo+1)
		if err != nil {
			return nil, err
		}
	}
	if spec.Family == "" {
		return nil, fmt.Errorf("%s: missing required family field", file)
	}
	return spec, nil
}

func applyYAMLLine(spec *ProtocolYAML, section, line string, lineNo int) (string, error) {
	trimmed := strings.TrimSpace(line)
	indent := len(line) - len(strings.TrimLeft(line, " "))
	if indent == 0 {
		return parseTopLevelYAML(spec, trimmed, lineNo)
	}
	if section == "domains" && indent == 2 {
		return section, parseDomainEntry(spec, trimmed, lineNo)
	}
	if section == "security_scenarios" && strings.HasPrefix(trimmed, "- ") {
		sc, err := unquoteYAMLScalar(strings.TrimSpace(strings.TrimPrefix(trimmed, "- ")))
		if err != nil {
			return section, fmt.Errorf("%s:%d: %w", spec.File, lineNo, err)
		}
		if sc == "" {
			return section, fmt.Errorf("%s:%d: empty security_scenarios item", spec.File, lineNo)
		}
		spec.Scenarios = append(spec.Scenarios, sc)
	}
	return section, nil
}

func parseTopLevelYAML(spec *ProtocolYAML, trimmed string, lineNo int) (string, error) {
	key, rawVal, ok := strings.Cut(trimmed, ":")
	if !ok {
		return "", fmt.Errorf("%s:%d: invalid top-level line %q", spec.File, lineNo, trimmed)
	}
	key = strings.TrimSpace(key)
	val, err := unquoteYAMLScalar(strings.TrimSpace(rawVal))
	if err != nil {
		return "", fmt.Errorf("%s:%d: %w", spec.File, lineNo, err)
	}
	switch key {
	case "family":
		spec.Family = val
	case "domain_prefix":
		spec.DomainPrefix = val
	}
	if val == "" {
		return key, nil
	}
	return "", nil
}

func parseDomainEntry(spec *ProtocolYAML, trimmed string, lineNo int) error {
	key, rawVal, ok := strings.Cut(trimmed, ":")
	if !ok {
		return fmt.Errorf("%s:%d: invalid domain entry %q", spec.File, lineNo, trimmed)
	}
	key = strings.TrimSpace(key)
	val, err := unquoteYAMLScalar(strings.TrimSpace(rawVal))
	if err != nil {
		return fmt.Errorf("%s:%d: %w", spec.File, lineNo, err)
	}
	if key == "" || val == "" {
		return fmt.Errorf("%s:%d: empty domain key or value", spec.File, lineNo)
	}
	if _, dup := spec.Domains[key]; dup {
		return fmt.Errorf("%s:%d: duplicate domain key %q", spec.File, lineNo, key)
	}
	spec.Domains[key] = val
	return nil
}

func stripTrailingYAMLComment(rest string) error {
	trimmed := strings.TrimSpace(rest)
	if trimmed == "" {
		return nil
	}
	if (rest[0] == ' ' || rest[0] == '\t') && trimmed[0] == '#' {
		return nil
	}
	return fmt.Errorf("unexpected trailing characters %q after quoted YAML scalar", trimmed)
}

func unquoteSingleQuotedYAML(v string) (string, error) {
	var b strings.Builder
	for i := 1; i < len(v); i++ {
		if v[i] != '\'' {
			b.WriteByte(v[i])
			continue
		}
		if i+1 < len(v) && v[i+1] == '\'' {
			b.WriteByte('\'')
			i++
			continue
		}
		if err := stripTrailingYAMLComment(v[i+1:]); err != nil {
			return "", err
		}
		return b.String(), nil
	}
	return "", fmt.Errorf("unterminated single-quoted YAML scalar %q", v)
}

func parseHexEscape(v string, start, digits int) (rune, error) {
	if start+digits > len(v) {
		return 0, fmt.Errorf("truncated hex escape in YAML scalar %q", v)
	}
	val, err := strconv.ParseInt(v[start:start+digits], 16, 32)
	if err != nil {
		return 0, fmt.Errorf("invalid hex escape %q in YAML scalar", v[start:start+digits])
	}
	r := rune(val)
	if !utf8.ValidRune(r) {
		return 0, fmt.Errorf("invalid unicode scalar U+%X in YAML scalar", val)
	}
	return r, nil
}

func simpleYAML12Escape(c byte) (byte, bool) {
	table := map[byte]byte{
		'0': 0x00, 'a': '\a', 'b': '\b', 't': '\t', '\t': '\t',
		'n': '\n', 'v': '\v', 'f': '\f', 'r': '\r', 'e': 0x1b,
		' ': ' ', '"': '"', '/': '/', '\\': '\\',
	}
	out, ok := table[c]
	return out, ok
}

func decodeYAML12Escape(v string, idx int, b *strings.Builder) (int, error) {
	if idx >= len(v) {
		return 0, fmt.Errorf("unterminated escape in YAML scalar %q", v)
	}
	if ch, ok := simpleYAML12Escape(v[idx]); ok {
		b.WriteByte(ch)
		return idx + 1, nil
	}
	var digits int
	switch v[idx] {
	case 'x':
		digits = 2
	case 'u':
		digits = 4
	case 'U':
		digits = 8
	default:
		return 0, fmt.Errorf("unsupported YAML 1.2 escape \\%c in %q", v[idx], v)
	}
	r, err := parseHexEscape(v, idx+1, digits)
	if err != nil {
		return 0, err
	}
	b.WriteRune(r)
	return idx + 1 + digits, nil
}

func unquoteDoubleQuotedYAML(v string) (string, error) {
	var b strings.Builder
	for i := 1; i < len(v); {
		switch v[i] {
		case '"':
			if err := stripTrailingYAMLComment(v[i+1:]); err != nil {
				return "", err
			}
			return b.String(), nil
		case '\\':
			next, err := decodeYAML12Escape(v, i+1, &b)
			if err != nil {
				return "", err
			}
			i = next
		default:
			b.WriteByte(v[i])
			i++
		}
	}
	return "", fmt.Errorf("unterminated double-quoted YAML scalar %q", v)
}

func unquoteYAMLScalar(v string) (string, error) {
	v = strings.TrimSpace(v)
	if v == "" || strings.HasPrefix(v, "#") {
		return "", nil
	}
	if v[0] == '"' {
		return unquoteDoubleQuotedYAML(v)
	}
	if v[0] == '\'' {
		return unquoteSingleQuotedYAML(v)
	}
	if idx := strings.Index(v, " #"); idx >= 0 {
		return strings.TrimSpace(v[:idx]), nil
	}
	if idx := strings.Index(v, "\t#"); idx >= 0 {
		return strings.TrimSpace(v[:idx]), nil
	}
	return v, nil
}
