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

// parseProtocolYAML parses the strict YAML subset used by spec/protocol/*.yml
// without adding external module dependencies.
func parseProtocolYAML(raw []byte) (ProtocolSpec, error) {
	spec := ProtocolSpec{
		Domains: make(map[string]string),
	}
	lines := strings.Split(strings.ReplaceAll(string(raw), "\r\n", "\n"), "\n")
	var section string
	var curStage *ProtocolStage

	flushStage := func() {
		if curStage != nil {
			spec.Stages = append(spec.Stages, *curStage)
			curStage = nil
		}
	}

	for lineNo, rawLine := range lines {
		trimmed := strings.TrimSpace(rawLine)
		if trimmed == "" || strings.HasPrefix(trimmed, "#") {
			continue
		}
		indent := len(rawLine) - len(strings.TrimLeft(rawLine, " "))
		if indent == 0 {
			flushStage()
			k, v, ok := strings.Cut(trimmed, ":")
			if !ok {
				return spec, fmt.Errorf("line %d: expected key: value", lineNo+1)
			}
			k = strings.TrimSpace(k)
			v = strings.Trim(strings.TrimSpace(v), `"'`)
			section = ""
			switch k {
			case "schema_version":
				n, err := strconv.Atoi(v)
				if err != nil {
					return spec, fmt.Errorf("line %d: bad schema_version: %w", lineNo+1, err)
				}
				spec.SchemaVersion = n
			case "family":
				spec.Family = v
			case "domain_prefix":
				spec.DomainPrefix = v
			case "kdf":
				spec.KDF = v
			case "hash":
				spec.Hash = v
			case "domains", "stages", "modes", "patterns", "transitions", "security_scenarios":
				section = k
			default:
				return spec, fmt.Errorf("line %d: unknown top-level key %q", lineNo+1, k)
			}
			continue
		}

		switch section {
		case "domains":
			k, v, ok := strings.Cut(trimmed, ":")
			if !ok {
				return spec, fmt.Errorf("line %d: expected domain key: value", lineNo+1)
			}
			spec.Domains[strings.TrimSpace(k)] = strings.Trim(strings.TrimSpace(v), `"'`)
		case "stages":
			if strings.HasPrefix(trimmed, "- ") {
				flushStage()
				curStage = &ProtocolStage{}
				trimmed = strings.TrimSpace(strings.TrimPrefix(trimmed, "- "))
			}
			if curStage == nil {
				return spec, fmt.Errorf("line %d: stage property before list item", lineNo+1)
			}
			k, v, ok := strings.Cut(trimmed, ":")
			if !ok {
				return spec, fmt.Errorf("line %d: expected stage key: value", lineNo+1)
			}
			k = strings.TrimSpace(k)
			v = strings.Trim(strings.TrimSpace(v), `"'`)
			switch k {
			case "index":
				n, err := strconv.Atoi(v)
				if err != nil {
					return spec, fmt.Errorf("line %d: bad stage index: %w", lineNo+1, err)
				}
				curStage.Index = n
			case "role":
				curStage.Role = v
			case "kind":
				curStage.Kind = v
			case "optional":
				b, err := strconv.ParseBool(v)
				if err != nil {
					return spec, fmt.Errorf("line %d: bad optional bool: %w", lineNo+1, err)
				}
				curStage.Optional = b
			default:
				return spec, fmt.Errorf("line %d: unknown stage key %q", lineNo+1, k)
			}
		case "modes", "patterns", "transitions", "security_scenarios":
			if !strings.HasPrefix(trimmed, "- ") {
				return spec, fmt.Errorf("line %d: expected list item in %s", lineNo+1, section)
			}
			item := strings.Trim(strings.TrimSpace(strings.TrimPrefix(trimmed, "- ")), `"'`)
			switch section {
			case "modes":
				spec.Modes = append(spec.Modes, item)
			case "patterns":
				spec.Patterns = append(spec.Patterns, item)
			case "transitions":
				spec.Transitions = append(spec.Transitions, item)
			case "security_scenarios":
				spec.SecurityScenarios = append(spec.SecurityScenarios, item)
			}
		default:
			return spec, fmt.Errorf("line %d: unexpected indented line", lineNo+1)
		}
	}
	flushStage()

	if spec.SchemaVersion != 1 {
		return spec, fmt.Errorf("unsupported schema_version %d", spec.SchemaVersion)
	}
	if spec.Family != "ies" && spec.Family != "pqs" {
		return spec, fmt.Errorf("unsupported protocol family %q", spec.Family)
	}
	if len(spec.Stages) < 2 {
		return spec, fmt.Errorf("protocol %s must define at least 2 stages", spec.Family)
	}
	if len(spec.SecurityScenarios) == 0 {
		return spec, fmt.Errorf("protocol %s must define at least 1 security scenario", spec.Family)
	}
	return spec, nil
}
