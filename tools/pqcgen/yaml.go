package main

import (
	"fmt"
	"strconv"
	"strings"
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
	spec     ProtocolSpec
	section  string
	curStage *ProtocolStage
}

// parseProtocolYAML parses the strict YAML subset used by spec/protocol/*.yml
// without adding external module dependencies.
func parseProtocolYAML(raw []byte) (ProtocolSpec, error) {
	p := protocolYAMLParser{
		spec: ProtocolSpec{Domains: make(map[string]string)},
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
	if !strings.HasPrefix(rawLine, " ") {
		return p.parseTopLevel(lineNo, trimmed)
	}
	return p.parseIndented(lineNo, trimmed)
}

func cutYAMLKeyValue(line string) (string, string, bool) {
	k, v, ok := strings.Cut(line, ":")
	if !ok {
		return "", "", false
	}
	return strings.TrimSpace(k), strings.Trim(strings.TrimSpace(v), `"'`), true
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
	k, v, ok := cutYAMLKeyValue(trimmed)
	if !ok {
		return fmt.Errorf("line %d: expected key: value", lineNo)
	}
	p.section = ""
	if isProtocolSection(k) {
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
	k, v, ok := cutYAMLKeyValue(trimmed)
	if !ok {
		return fmt.Errorf("line %d: expected domain key: value", lineNo)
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
	k, v, ok := cutYAMLKeyValue(trimmed)
	if !ok {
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
	*dst = append(*dst, strings.Trim(strings.TrimSpace(rest), `"'`))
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
