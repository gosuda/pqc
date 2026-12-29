// Package manifest parses and validates the verify/go2lean.yml translation contract.
package manifest

import (
	"bufio"
	"fmt"
	"os"
	"strings"
)

// UnitSpec defines a single Go package unit translated to a Lean 4 module.
type UnitSpec struct {
	Name                string
	GoPkg               string
	Files               []string
	Symbols             []string
	ExcludeSymbols      []string
	RequiredCoreSymbols []string
	Deps                []string
	StdCrypto           bool
}

// ExcludedFile records a Go file explicitly excluded from Go2Lean-Pure with rationale.
type ExcludedFile struct {
	Path   string
	Reason string
}

// Manifest holds the parsed verify/go2lean.yml contract.
type Manifest struct {
	Version       int
	LeanNamespace string
	Units         []UnitSpec
	ExcludedFiles []ExcludedFile
}

type parseState struct {
	m         Manifest
	section   string
	curUnit   *UnitSpec
	curExcl   *ExcludedFile
	activeKey string
}

// Parse reads, parses, and validates a go2lean YAML manifest file, failing closed on any
// unknown key, duplicate unit, or missing required_core_symbols.
func Parse(path string) (Manifest, error) {
	f, err := os.Open(path) //nolint:gosec // manifest path provided by caller/CLI
	if err != nil {
		return Manifest{}, fmt.Errorf("go2lean: open manifest: %w", err)
	}
	defer f.Close()

	st := &parseState{m: Manifest{LeanNamespace: "Spec.GoModel"}}
	scanner := bufio.NewScanner(f)
	lineNo := 0
	for scanner.Scan() {
		lineNo++
		raw := stripComment(scanner.Text())
		line := strings.TrimSpace(raw)
		if line == "" {
			continue
		}
		if err := st.parseLine(line, lineNo); err != nil {
			return Manifest{}, err
		}
	}
	if err := scanner.Err(); err != nil {
		return Manifest{}, fmt.Errorf("go2lean: scan manifest: %w", err)
	}
	st.flushCurrent()
	return validate(st.m)
}

func (st *parseState) flushCurrent() {
	if st.curUnit != nil {
		st.m.Units = append(st.m.Units, *st.curUnit)
		st.curUnit = nil
	}
	if st.curExcl != nil {
		st.m.ExcludedFiles = append(st.m.ExcludedFiles, *st.curExcl)
		st.curExcl = nil
	}
	st.activeKey = ""
}

func (st *parseState) parseLine(line string, lineNo int) error {
	if line == "units:" || line == "excluded_files:" {
		st.flushCurrent()
		st.section = strings.TrimSuffix(line, ":")
		return nil
	}
	if strings.HasPrefix(line, "- ") {
		return st.parseListItem(strings.TrimSpace(line[2:]), lineNo)
	}
	k, v, ok := strings.Cut(line, ":")
	if !ok {
		return fmt.Errorf("go2lean: manifest line %d: malformed %q", lineNo, line)
	}
	return st.parseKeyVal(strings.TrimSpace(k), trimYAMLVal(v), lineNo)
}

func (st *parseState) parseListItem(rest string, lineNo int) error {
	if st.section == "units" {
		if nameVal, ok := strings.CutPrefix(rest, "name:"); ok {
			st.flushCurrent()
			st.curUnit = &UnitSpec{Name: trimYAMLVal(nameVal)}
			return nil
		}
		if st.curUnit != nil && st.activeKey != "" {
			return appendUnitListItem(st.curUnit, st.activeKey, trimYAMLVal(rest), lineNo)
		}
	}
	if st.section == "excluded_files" {
		if pathVal, ok := strings.CutPrefix(rest, "path:"); ok {
			st.flushCurrent()
			st.curExcl = &ExcludedFile{Path: trimYAMLVal(pathVal)}
			return nil
		}
	}
	return fmt.Errorf("go2lean: manifest line %d: unexpected list item %q", lineNo, rest)
}

func (st *parseState) parseKeyVal(key, val string, lineNo int) error {
	if st.section == "" {
		return applyTopLevel(&st.m, key, val, lineNo)
	}
	if st.section == "units" && st.curUnit != nil {
		return st.applyUnitField(key, val, lineNo)
	}
	if st.section == "excluded_files" && st.curExcl != nil {
		return applyExcludedField(st.curExcl, key, val, lineNo)
	}
	return fmt.Errorf("go2lean: manifest line %d: unexpected key %q in section %q", lineNo, key, st.section)
}

func applyTopLevel(m *Manifest, key, val string, lineNo int) error {
	switch key {
	case "version":
		if val != "1" {
			return fmt.Errorf("go2lean: manifest line %d: unsupported version %q", lineNo, val)
		}
		m.Version = 1
	case "lean_namespace":
		if val == "" {
			return fmt.Errorf("go2lean: manifest line %d: empty lean_namespace", lineNo)
		}
		m.LeanNamespace = val
	default:
		return fmt.Errorf("go2lean: manifest line %d: unknown top-level key %q", lineNo, key)
	}
	return nil
}

func (st *parseState) applyUnitField(key, val string, lineNo int) error {
	st.activeKey = ""
	handled, err := applyUnitScalar(st.curUnit, key, val, lineNo)
	if err != nil {
		return err
	}
	if handled {
		return nil
	}
	return st.applyUnitList(key, val, lineNo)
}

func applyUnitScalar(u *UnitSpec, key, val string, lineNo int) (bool, error) {
	switch key {
	case "go_pkg":
		u.GoPkg = val
		return true, nil
	case "std_crypto":
		switch val {
		case "", "false":
			u.StdCrypto = false
			return true, nil
		case "true":
			u.StdCrypto = true
			return true, nil
		default:
			return true, fmt.Errorf("go2lean: manifest line %d: invalid std_crypto boolean %q (want true or false)", lineNo, val)
		}
	default:
		return false, nil
	}
}

func (st *parseState) applyUnitList(key, val string, lineNo int) error {
	switch key {
	case "files", "symbols", "exclude_symbols", "required_core_symbols", "deps":
		if val == "" {
			st.activeKey = key
			return nil
		}
		items := parseInlineList(val)
		return setUnitList(st.curUnit, key, items)
	default:
		return fmt.Errorf("go2lean: manifest line %d: unknown unit key %q", lineNo, key)
	}
}

func setUnitList(u *UnitSpec, key string, items []string) error {
	switch key {
	case "files":
		u.Files = items
	case "symbols":
		u.Symbols = items
	case "exclude_symbols":
		u.ExcludeSymbols = items
	case "required_core_symbols":
		u.RequiredCoreSymbols = items
	case "deps":
		u.Deps = items
	default:
		return fmt.Errorf("go2lean: unknown unit list key %q", key)
	}
	return nil
}

func appendUnitListItem(u *UnitSpec, key, item string, lineNo int) error {
	if item == "" {
		return fmt.Errorf("go2lean: manifest line %d: empty item for %q", lineNo, key)
	}
	switch key {
	case "files":
		u.Files = append(u.Files, item)
	case "symbols":
		u.Symbols = append(u.Symbols, item)
	case "exclude_symbols":
		u.ExcludeSymbols = append(u.ExcludeSymbols, item)
	case "required_core_symbols":
		u.RequiredCoreSymbols = append(u.RequiredCoreSymbols, item)
	case "deps":
		u.Deps = append(u.Deps, item)
	default:
		return fmt.Errorf("go2lean: manifest line %d: unknown list key %q", lineNo, key)
	}
	return nil
}

func applyExcludedField(e *ExcludedFile, key, val string, lineNo int) error {
	switch key {
	case "reason":
		e.Reason = val
	default:
		return fmt.Errorf("go2lean: manifest line %d: unknown excluded_files key %q", lineNo, key)
	}
	return nil
}

func validate(m Manifest) (Manifest, error) {
	if m.Version != 1 {
		return Manifest{}, fmt.Errorf("go2lean: manifest missing version: 1")
	}
	if len(m.Units) == 0 {
		return Manifest{}, fmt.Errorf("go2lean: manifest defines zero units")
	}
	if err := validateUnits(m.Units); err != nil {
		return Manifest{}, err
	}
	if err := validateExcluded(m.ExcludedFiles); err != nil {
		return Manifest{}, err
	}
	return m, nil
}

func validateUnits(units []UnitSpec) error {
	seenName := make(map[string]bool, len(units))
	seenPkg := make(map[string]bool, len(units))
	for _, u := range units {
		if err := validateSingleUnit(u, seenName, seenPkg); err != nil {
			return err
		}
	}
	for _, u := range units {
		for _, dep := range u.Deps {
			if !seenName[dep] {
				return fmt.Errorf("go2lean: unit %s references unknown dep %q", u.Name, dep)
			}
		}
	}
	return nil
}

func validateSingleUnit(u UnitSpec, seenName, seenPkg map[string]bool) error {
	if u.Name == "" || u.GoPkg == "" {
		return fmt.Errorf("go2lean: incomplete unit entry (name=%q go_pkg=%q)", u.Name, u.GoPkg)
	}
	if seenName[u.Name] {
		return fmt.Errorf("go2lean: duplicate unit name %q", u.Name)
	}
	if seenPkg[u.GoPkg] {
		return fmt.Errorf("go2lean: duplicate unit go_pkg %q", u.GoPkg)
	}
	if len(u.Files) == 0 {
		return fmt.Errorf("go2lean: unit %s has no files", u.Name)
	}
	if len(u.RequiredCoreSymbols) == 0 {
		return fmt.Errorf("go2lean: unit %s missing required_core_symbols", u.Name)
	}
	seenName[u.Name] = true
	seenPkg[u.GoPkg] = true
	return nil
}

func validateExcluded(excluded []ExcludedFile) error {
	seen := make(map[string]bool, len(excluded))
	for _, e := range excluded {
		if e.Path == "" || e.Reason == "" {
			return fmt.Errorf("go2lean: incomplete excluded_files entry %+v", e)
		}
		if seen[e.Path] {
			return fmt.Errorf("go2lean: duplicate excluded_files path %q", e.Path)
		}
		seen[e.Path] = true
	}
	return nil
}

func stripComment(s string) string {
	inSingle := false
	inDouble := false
	for i := range len(s) {
		c := s[i]
		if c == '\'' && !inDouble {
			inSingle = !inSingle
		} else if c == '"' && !inSingle {
			inDouble = !inDouble
		} else if c == '#' && !inSingle && !inDouble {
			return s[:i]
		}
	}
	return s
}

func trimYAMLVal(s string) string {
	return strings.Trim(strings.TrimSpace(s), `"'`)
}

func parseInlineList(s string) []string {
	s = strings.TrimSpace(s)
	s = strings.TrimPrefix(s, "[")
	s = strings.TrimSuffix(s, "]")
	if strings.TrimSpace(s) == "" {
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
