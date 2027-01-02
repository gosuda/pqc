package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"slices"
	"strings"
)

// The manifest is JSON (a YAML subset). Its identity is pinned by the release
// verifier, not by a checksum supplied by the candidate being inspected.
type policy struct {
	Schema     int                       `json:"schema"`
	RouteScope string                    `json:"route_scope"`
	Suites     []suitePolicy             `json:"suites"`
	Families   map[string][]operationDef `json:"families"`
	Components map[string]component      `json:"components"`
	Dispatch   []dispatchRule            `json:"dispatch"`
	Modules    map[string]string         `json:"modules"`
	Packages   packagePolicy             `json:"packages"`
}

type packagePolicy struct {
	Common  []string `json:"common"`
	Cascade []string `json:"cascade"`
}

func (p packagePolicy) allows(path, kind string) bool {
	if path == module {
		return true
	}
	rel, ok := strings.CutPrefix(path, module+"/")
	return ok && (slices.Contains(p.Common, rel) || kind == "cascade" && slices.Contains(p.Cascade, rel))
}

type suitePolicy struct {
	ID       string              `json:"id"`
	Family   string              `json:"family"`
	Routes   map[string][]string `json:"routes"`
	Backends map[string]string   `json:"backends"`
}

type operationDef struct {
	Name        string   `json:"operation"`
	Group       string   `json:"group"`
	Anchors     []string `json:"anchors"`
	Theorems    []string `json:"theorems"`
	Execution   string   `json:"execution"`
	Assumptions []string `json:"assumptions"`
}

type component struct {
	Backend      string   `json:"backend"`
	Anchors      []string `json:"anchors"`
	Functional   []string `json:"functional"`
	Memory       []string `json:"memory"`
	ConstantTime []string `json:"constant_time"`
	Assumptions  []string `json:"assumptions"`
}

var requiredSuites = map[string]string{
	"0x11": "secretbox", "0x12": "secretbox", "0x13": "secretbox",
	"0x21": "cascade", "0x22": "cascade", "0x23": "cascade", "0x24": "cascade", "0x25": "cascade", "0x26": "cascade",
	"0x31": "sealbox", "0x32": "sealbox", "0x41": "authbox", "0x42": "authbox",
}

var requiredGroups = map[string][]string{
	"secretbox": {"key_generate", "key_parse", "key_encode", "seal", "open", "stream_write", "stream_read"},
	"sealbox":   {"key_generate", "key_parse", "key_encode", "seal", "open", "stream_write", "stream_read"},
	"authbox":   {"key_generate", "key_parse", "key_encode", "seal", "open", "stream_write", "stream_read"},
	"cascade":   {"key_generate", "key_parse", "key_encode", "handshake", "confirm_resume", "seal", "open", "ratchet", "stream_write", "stream_read"},
}

func readPolicy(path string) (*policy, error) {
	f, err := openInput(path)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	dec := json.NewDecoder(f)
	dec.DisallowUnknownFields()
	var m policy
	if err := dec.Decode(&m); err != nil {
		return nil, fmt.Errorf("decode production policy: %w", err)
	}
	if err := dec.Decode(new(any)); !errors.Is(err, io.EOF) {
		return nil, errors.New("unexpected data after production policy")
	}
	if err := m.validate(); err != nil {
		return nil, err
	}
	return &m, nil
}

func (m *policy) validate() error {
	if m.RouteScope != "linux-native-default-fips-off" {
		return errors.New("linked route evidence only covers native default builds with FIPS off")
	}
	if m.Schema != schema || len(m.Suites) != len(requiredSuites) || len(m.Families) != len(requiredGroups) || len(m.Dispatch) == 0 {
		return errors.New("incomplete production policy")
	}
	if err := m.validateEvidence(); err != nil {
		return err
	}
	if err := m.validateSuites(); err != nil {
		return err
	}
	return validateGuards(m.Dispatch)
}

func (m *policy) validateEvidence() error {
	for name, c := range m.Components {
		if !slices.Contains([]string{"Local", "Standard", "External"}, c.Backend) ||
			!hasEvidence(c.Anchors, c.Functional, c.Memory, c.ConstantTime, c.Assumptions) {
			return fmt.Errorf("incomplete component policy for %q", name)
		}
	}
	for family, groups := range requiredGroups {
		if err := validateOperations(family, groups, m.Families[family]); err != nil {
			return err
		}
	}
	return nil
}

func hasEvidence(lists ...[]string) bool {
	for _, list := range lists {
		if len(list) == 0 || slices.Contains(list, "") {
			return false
		}
	}
	return true
}

func validateOperations(family string, groups []string, ops []operationDef) error {
	seenNames, seenGroups := make(map[string]bool), make(map[string]bool)
	for _, op := range ops {
		if !validOperation(op, groups, seenNames) {
			return fmt.Errorf("invalid %s operation %q", family, op.Name)
		}
		seenNames[op.Name], seenGroups[op.Group] = true, true
	}
	if len(seenGroups) != len(groups) {
		return fmt.Errorf("missing operations for %s", family)
	}
	return nil
}

func validOperation(op operationDef, groups []string, seenNames map[string]bool) bool {
	if op.Name == "" || seenNames[op.Name] || op.Execution == "" || !slices.Contains(groups, op.Group) {
		return false
	}
	theoremsOK := !slices.Contains(op.Theorems, "") && (len(op.Theorems) > 0 || op.Group == "key_generate")
	return theoremsOK && hasEvidence(op.Anchors, op.Assumptions)
}

func (m *policy) validateSuites() error {
	seen := make(map[string]bool, len(m.Suites))
	for _, s := range m.Suites {
		groups := requiredGroups[s.Family]
		if seen[s.ID] || !s.valid(groups) {
			return fmt.Errorf("invalid suite policy %q", s.ID)
		}
		seen[s.ID] = true
		opsByGroup := make(map[string]operationDef, len(m.Families[s.Family]))
		for _, op := range m.Families[s.Family] {
			opsByGroup[op.Group] = op
		}
		for _, group := range groups {
			routes := s.Routes[group]
			if got := m.classify(routes); got == "" || got != s.Backends[group] {
				return fmt.Errorf("suite %s group %s: backend %q does not match approved component set (%q)", s.ID, group, s.Backends[group], got)
			}
			if !m.hasFunctionalEvidence(opsByGroup[group], routes) {
				return fmt.Errorf("suite %s group %s: missing functional evidence across operation theorems and routed components", s.ID, group)
			}
		}
	}
	return nil
}

func (m *policy) hasFunctionalEvidence(op operationDef, routes []string) bool {
	if len(op.Theorems) > 0 {
		return true
	}
	for _, name := range routes {
		if len(m.Components[name].Functional) > 0 {
			return true
		}
	}
	return false
}

func (s suitePolicy) valid(groups []string) bool {
	return s.Family != "" && s.Family == requiredSuites[s.ID] && len(s.Routes) == len(groups) && len(s.Backends) == len(groups)
}

func validateGuards(rules []dispatchRule) error {
	guards := make(map[string]bool, len(rules))
	for _, rule := range rules {
		if guards[rule.Name] || !validGuard(rule) {
			return fmt.Errorf("incomplete dispatch rule %q", rule.Name)
		}
		guards[rule.Name] = true
	}
	return nil
}

func validGuard(rule dispatchRule) bool {
	fields := []string{rule.Name, rule.Package, rule.File, rule.Function, rule.Predicate}
	return hasEvidence(fields, rule.OnTrue) && (rule.MayReturnEarly || rule.Predicate == "always" || hasEvidence(rule.OnFalse))
}

func (m *policy) classify(routes []string) string {
	var backend string
	for _, name := range routes {
		route, ok := m.Components[name]
		if !ok {
			return ""
		}
		switch {
		case backend == "":
			backend = route.Backend
		case backend != route.Backend:
			backend = "Mixed"
		}
	}
	return backend
}
