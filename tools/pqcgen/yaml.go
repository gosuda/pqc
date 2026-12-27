package main

import (
	"fmt"
	"strconv"
	"strings"
	"unicode/utf8"
)

// ProtocolStage describes one stage of a declarative serial cascade protocol spec.
type ProtocolStage struct {
	Index    int
	Role     string
	Kind     string
	Optional bool
}

// ProtocolSpec holds a parsed spec/protocol/*.yml document.
type ProtocolSpec struct {
	SchemaVersion     int
	Family            string
	DomainPrefix      string
	KDF               string
	Hash              string
	Domains           map[string]string
	Stages            []ProtocolStage
	Modes             []string
	Patterns          []string
	Transitions       []string
	SecurityScenarios []string
}

type protocolYAMLParser struct {
	spec        ProtocolSpec
	section     string
	curStage    *ProtocolStage
	seenTopKeys map[string]bool
}

// parseProtocolYAML parses the strict YAML subset used by spec/protocol/*.yml
// without adding external module dependencies.
func parseProtocolYAML(raw []byte) (ProtocolSpec, error) {
	p := protocolYAMLParser{
		spec:        ProtocolSpec{Domains: make(map[string]string)},
		seenTopKeys: make(map[string]bool),
	}
	lines := strings.Split(strings.ReplaceAll(string(raw), "\r\n", "\n"), "\n")
	for lineNo, rawLine := range lines {
		if err := p.parseLine(lineNo+1, rawLine); err != nil {
			return p.spec, err
		}
	}
	p.flushStage()
	if err := validateProtocolSpec(p.spec); err != nil {
		return p.spec, err
	}
	return p.spec, nil
}

func (p *protocolYAMLParser) flushStage() {
	if p.curStage != nil {
		p.spec.Stages = append(p.spec.Stages, *p.curStage)
		p.curStage = nil
	}
}

func (p *protocolYAMLParser) parseLine(lineNo int, rawLine string) error {
	trimmed := strings.TrimSpace(rawLine)
	if trimmed == "" || strings.HasPrefix(trimmed, "#") {
		return nil
	}
	if strings.HasPrefix(rawLine, "\t") {
		return fmt.Errorf("line %d: tab indentation is not allowed in YAML", lineNo)
	}
	if !strings.HasPrefix(rawLine, " ") {
		return p.parseTopLevel(lineNo, trimmed)
	}
	return p.parseIndented(lineNo, trimmed)
}

func stripTrailingYAMLComment(rest string) error {
	trimmed := strings.TrimSpace(rest)
	if trimmed == "" {
		return nil
	}
	// YAML 1.2 allows a comment after a closing quote only when preceded by whitespace.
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
		'0':  0x00,
		'a':  '\a',
		'b':  '\b',
		't':  '\t',
		'\t': '\t',
		'n':  '\n',
		'v':  '\v',
		'f':  '\f',
		'r':  '\r',
		'e':  0x1b,
		' ':  ' ',
		'"':  '"',
		'/':  '/',
		'\\': '\\',
	}
	out, ok := table[c]
	return out, ok
}

func hexEscapeDigitCount(c byte) (int, bool) {
	switch c {
	case 'x':
		return 2, true
	case 'u':
		return 4, true
	case 'U':
		return 8, true
	default:
		return 0, false
	}
}

func decodeYAML12Escape(v string, idx int, b *strings.Builder) (int, error) {
	if idx >= len(v) {
		return 0, fmt.Errorf("unterminated escape in YAML scalar %q", v)
	}
	if ch, ok := simpleYAML12Escape(v[idx]); ok {
		b.WriteByte(ch)
		return idx + 1, nil
	}
	digits, ok := hexEscapeDigitCount(v[idx])
	if !ok {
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

func stripPlainInlineComment(v string) string {
	for i := 0; i < len(v); i++ {
		if v[i] == '#' && (i == 0 || v[i-1] == ' ' || v[i-1] == '\t') {
			return strings.TrimSpace(v[:i])
		}
	}
	return v
}

func unquoteYAMLScalar(raw string) (string, error) {
	v := strings.TrimSpace(raw)
	if len(v) == 0 {
		return "", nil
	}
	if v[0] == '"' {
		return unquoteDoubleQuotedYAML(v)
	}
	if v[0] == '\'' {
		return unquoteSingleQuotedYAML(v)
	}
	return stripPlainInlineComment(v), nil
}

func cutYAMLKeyValue(line string) (string, string, bool, error) {
	k, v, ok := strings.Cut(line, ":")
	if !ok {
		return "", "", false, nil
	}
	unquoted, err := unquoteYAMLScalar(v)
	if err != nil {
		return "", "", false, err
	}
	return strings.TrimSpace(k), unquoted, true, nil
}

func isProtocolSection(key string) bool {
	sections := map[string]bool{
		"domains":            true,
		"stages":             true,
		"modes":              true,
		"patterns":           true,
		"transitions":        true,
		"security_scenarios": true,
	}
	return sections[key]
}

func (p *protocolYAMLParser) parseTopLevel(lineNo int, trimmed string) error {
	p.flushStage()
	k, v, ok, err := cutYAMLKeyValue(trimmed)
	if err != nil {
		return fmt.Errorf("line %d: %w", lineNo, err)
	}
	if !ok || k == "" {
		return fmt.Errorf("line %d: expected key: value", lineNo)
	}
	if p.seenTopKeys[k] {
		return fmt.Errorf("line %d: duplicate top-level key %q", lineNo, k)
	}
	p.seenTopKeys[k] = true
	p.section = ""
	if isProtocolSection(k) {
		if v != "" {
			return fmt.Errorf("line %d: section %q must not have inline value %q", lineNo, k, v)
		}
		p.section = k
		return nil
	}
	return p.setTopLevelField(lineNo, k, v)
}

func (p *protocolYAMLParser) setTopLevelField(lineNo int, k, v string) error {
	if k == "schema_version" {
		n, err := strconv.Atoi(v)
		if err != nil {
			return fmt.Errorf("line %d: bad schema_version: %w", lineNo, err)
		}
		p.spec.SchemaVersion = n
		return nil
	}
	fields := map[string]*string{
		"family":        &p.spec.Family,
		"domain_prefix": &p.spec.DomainPrefix,
		"kdf":           &p.spec.KDF,
		"hash":          &p.spec.Hash,
	}
	dst, ok := fields[k]
	if !ok {
		return fmt.Errorf("line %d: unknown top-level key %q", lineNo, k)
	}
	*dst = v
	return nil
}

func (p *protocolYAMLParser) listSectionTarget() *[]string {
	targets := map[string]*[]string{
		"modes":              &p.spec.Modes,
		"patterns":           &p.spec.Patterns,
		"transitions":        &p.spec.Transitions,
		"security_scenarios": &p.spec.SecurityScenarios,
	}
	return targets[p.section]
}

func (p *protocolYAMLParser) parseIndented(lineNo int, trimmed string) error {
	if p.section == "domains" {
		return p.parseDomainLine(lineNo, trimmed)
	}
	if p.section == "stages" {
		return p.parseStageLine(lineNo, trimmed)
	}
	if dst := p.listSectionTarget(); dst != nil {
		return parseListItem(lineNo, p.section, trimmed, dst)
	}
	return fmt.Errorf("line %d: unexpected indented line", lineNo)
}

func (p *protocolYAMLParser) parseDomainLine(lineNo int, trimmed string) error {
	k, v, ok, err := cutYAMLKeyValue(trimmed)
	if err != nil {
		return fmt.Errorf("line %d: %w", lineNo, err)
	}
	if !ok || k == "" {
		return fmt.Errorf("line %d: expected domain key: value", lineNo)
	}
	if _, dup := p.spec.Domains[k]; dup {
		return fmt.Errorf("line %d: duplicate domain key %q", lineNo, k)
	}
	p.spec.Domains[k] = v
	return nil
}

func (p *protocolYAMLParser) parseStageLine(lineNo int, trimmed string) error {
	if rest, ok := strings.CutPrefix(trimmed, "- "); ok {
		p.flushStage()
		p.curStage = &ProtocolStage{}
		trimmed = strings.TrimSpace(rest)
	}
	if p.curStage == nil {
		return fmt.Errorf("line %d: stage property before list item", lineNo)
	}
	k, v, ok, err := cutYAMLKeyValue(trimmed)
	if err != nil {
		return fmt.Errorf("line %d: %w", lineNo, err)
	}
	if !ok || k == "" {
		return fmt.Errorf("line %d: expected stage key: value", lineNo)
	}
	return applyStageField(lineNo, p.curStage, k, v)
}

func applyStageField(lineNo int, st *ProtocolStage, k, v string) error {
	switch k {
	case "index":
		n, err := strconv.Atoi(v)
		if err != nil {
			return fmt.Errorf("line %d: bad stage index: %w", lineNo, err)
		}
		st.Index = n
	case "role":
		st.Role = v
	case "kind":
		st.Kind = v
	case "optional":
		b, err := strconv.ParseBool(v)
		if err != nil {
			return fmt.Errorf("line %d: bad optional bool: %w", lineNo, err)
		}
		st.Optional = b
	default:
		return fmt.Errorf("line %d: unknown stage key %q", lineNo, k)
	}
	return nil
}

func parseListItem(lineNo int, section, trimmed string, dst *[]string) error {
	rest, ok := strings.CutPrefix(trimmed, "- ")
	if !ok {
		return fmt.Errorf("line %d: expected list item in %s", lineNo, section)
	}
	v, err := unquoteYAMLScalar(rest)
	if err != nil {
		return fmt.Errorf("line %d: %w", lineNo, err)
	}
	*dst = append(*dst, v)
	return nil
}

func validateProtocolSpec(spec ProtocolSpec) error {
	if spec.SchemaVersion != 1 {
		return fmt.Errorf("unsupported schema_version %d", spec.SchemaVersion)
	}
	validFamilies := map[string]bool{
		"ies":            true,
		"pqs":            true,
		"hpke":           true,
		"authbox_stream": true,
		"hybrid_kem":     true,
		"hybrid_sign":    true,
		"aead_commit":    true,
	}
	if !validFamilies[spec.Family] {
		return fmt.Errorf("unsupported protocol family %q", spec.Family)
	}
	if len(spec.Stages) < 1 {
		return fmt.Errorf("protocol %s must define at least 1 stage", spec.Family)
	}
	if (spec.Family == "ies" || spec.Family == "pqs") && len(spec.Stages) < 2 {
		return fmt.Errorf("protocol %s must define at least 2 stages", spec.Family)
	}
	if len(spec.SecurityScenarios) == 0 {
		return fmt.Errorf("protocol %s must define at least 1 security scenario", spec.Family)
	}
	return nil
}
