package main

import (
	"crypto/fips140"
	"crypto/sha256"
	"debug/buildinfo"
	"debug/elf"
	"errors"
	"fmt"
	"io"
	"os"
	"runtime"
	"slices"
	"strings"
)

type nativeReport struct {
	configuration
	Schema   int                       `json:"schema"`
	Go       string                    `json:"go"`
	Binaries map[string]binaryEvidence `json:"binaries"`
	Rows     []suiteRow                `json:"rows"`
}

type binaryEvidence struct {
	SHA256         string            `json:"sha256"`
	Command        string            `json:"command"`
	Modules        map[string]string `json:"modules"`
	LinkedDispatch map[string]string `json:"linked_dispatch"`
}

type suiteRow struct {
	ID         string         `json:"id"`
	Family     string         `json:"family"`
	Operations []operationRow `json:"operations"`
}

type operationRow struct {
	Operation    string            `json:"operation"`
	Backend      string            `json:"backend"`
	Routes       []string          `json:"routes"`
	Symbols      map[string]string `json:"linked_symbols"`
	Functional   []string          `json:"functional"`
	Memory       []string          `json:"memory"`
	ConstantTime []string          `json:"constant_time"`
	Execution    executionRef      `json:"execution"`
	Assumptions  []string          `json:"assumptions"`
}

type executionRef struct {
	Report string `json:"report"`
	Scope  string `json:"scope"`
}

func collectNative(m *policy, box, cascade string) (*nativeReport, error) {
	if fips140.Enabled() {
		return nil, errors.New("native path policy is for FIPS mode off")
	}
	c, err := linkedConfiguration(box)
	if err != nil {
		return nil, err
	}
	return assembleNative(m, c, box, cascade)
}

func linkedConfiguration(path string) (configuration, error) {
	f, err := openInput(path)
	if err != nil {
		return configuration{}, err
	}
	defer f.Close()
	b, err := elf.NewFile(f)
	if err != nil {
		return configuration{}, err
	}
	defer b.Close()
	switch b.Machine {
	case elf.EM_X86_64:
		return config("linux/amd64", ""), nil
	case elf.EM_AARCH64:
		return config("linux/arm64", ""), nil
	default:
		return configuration{}, errors.New("native evidence expects Linux amd64 or arm64 consumers")
	}
}

type nativeInput struct{ kind, path, command string }

func assembleNative(m *policy, c configuration, box, cascade string) (*nativeReport, error) {
	r := &nativeReport{configuration: c, Schema: schema, Go: runtime.Version(), Binaries: make(map[string]binaryEvidence, 2)}
	for _, input := range []nativeInput{
		{"box", box, "boxmatrix"}, {"cascade", cascade, "peermatrix"},
	} {
		info, symbols, err := inspectBinary(input, c, m)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", input.command, err)
		}
		info.LinkedDispatch, err = architectureAnchors(c, symbols)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", input.command, err)
		}
		rows, err := operationRows(m, input.kind, symbols)
		if err != nil {
			return nil, err
		}
		r.Binaries[input.kind] = info
		r.Rows = append(r.Rows, rows...)
	}
	slices.SortFunc(r.Rows, func(a, b suiteRow) int { return strings.Compare(a.ID, b.ID) })
	return r, nil
}

func inspectBinary(input nativeInput, c configuration, m *policy) (binaryEvidence, []string, error) {
	f, err := openInput(input.path)
	if err != nil {
		return binaryEvidence{}, nil, err
	}
	defer f.Close()
	b, err := elf.NewFile(f)
	if err != nil {
		return binaryEvidence{}, nil, err
	}
	defer b.Close()
	if err := checkELF(b, c); err != nil {
		return binaryEvidence{}, nil, err
	}
	info, err := binaryMetadata(f, input.command, c, m.Modules)
	if err != nil {
		return binaryEvidence{}, nil, err
	}
	symbols, err := linkedSymbols(b, input.kind, m.Packages)
	return info, symbols, err
}

func checkELF(b *elf.File, c configuration) error {
	machine := map[string]elf.Machine{"amd64": elf.EM_X86_64, "arm64": elf.EM_AARCH64}[c.GOARCH]
	if b.Class != elf.ELFCLASS64 || b.Data != elf.ELFDATA2LSB || b.Machine != machine {
		return errors.New("wrong native ELF target")
	}
	return nil
}

func binaryMetadata(f *os.File, command string, c configuration, approvedModules map[string]string) (binaryEvidence, error) {
	info, err := buildinfo.Read(f)
	if err != nil {
		return binaryEvidence{}, err
	}
	if info.GoVersion != runtime.Version() || info.Path != module+"/scripts/testdata/"+command || info.Main.Path != module || info.Main.Replace != nil {
		return binaryEvidence{}, fmt.Errorf("wrong Go version or command in build information: %s %s", info.GoVersion, info.Path)
	}
	if err := checkBuildSettings(info, c); err != nil {
		return binaryEvidence{}, err
	}
	modules, err := linkedModules(info, approvedModules)
	if err != nil {
		return binaryEvidence{}, err
	}
	digest := sha256.New()
	if _, err := io.Copy(digest, io.NewSectionReader(f, 0, 1<<63-1)); err != nil {
		return binaryEvidence{}, err
	}
	return binaryEvidence{SHA256: fmt.Sprintf("%x", digest.Sum(nil)), Command: info.Path, Modules: modules}, nil
}

func linkedModules(info *buildinfo.BuildInfo, approvedModules map[string]string) (map[string]string, error) {
	modules := make(map[string]string, len(info.Deps))
	for _, dep := range info.Deps {
		if dep.Replace != nil || approvedModules[dep.Path] != dep.Version || dep.Version == "" {
			return nil, fmt.Errorf("unapproved linked module %s %s", dep.Path, dep.Version)
		}
		modules[dep.Path] = dep.Version
	}
	return modules, nil
}

func checkBuildSettings(info *buildinfo.BuildInfo, c configuration) error {
	settings := make(map[string]string, len(info.Settings))
	for _, s := range info.Settings {
		settings[s.Key] = s.Value
	}
	for k, expected := range map[string]string{
		"GOOS": c.GOOS, "GOARCH": c.GOARCH, "CGO_ENABLED": "0", "-compiler": "gc", "-buildmode": "exe",
	} {
		if settings[k] != expected {
			return fmt.Errorf("expected build setting %s=%q", k, expected)
		}
	}
	if err := checkOptionalBuildSettings(settings, c.GOARCH); err != nil {
		return err
	}
	return nil
}

func checkOptionalBuildSettings(settings map[string]string, arch string) error {
	featureLevel := map[string]string{"amd64": "v1", "arm64": "v8.0"}[arch]
	if settings["GO"+strings.ToUpper(arch)] != featureLevel {
		return errors.New("unapproved architecture feature level")
	}
	for _, key := range []string{"-tags", "-race", "-msan", "-asan", "-overlay", "-gcflags", "-asmflags", "GOEXPERIMENT", "GOFIPS140"} {
		if settings[key] != "" && !(key == "GOFIPS140" && settings[key] == "off") {
			return fmt.Errorf("unapproved build setting %s=%q", key, settings[key])
		}
	}
	for item := range strings.SplitSeq(settings["DefaultGODEBUG"], ",") {
		if strings.HasPrefix(item, "fips140=") && item != "fips140=off" {
			return errors.New("executable defaults to an unapproved FIPS mode")
		}
	}
	return nil
}

func linkedSymbols(b *elf.File, kind string, approved packagePolicy) ([]string, error) {
	table, err := b.Symbols()
	if err != nil {
		return nil, fmt.Errorf("read linked text symbols: %w", err)
	}
	symbols := make([]string, 0, len(table))
	for _, sym := range table {
		if elf.ST_TYPE(sym.Info) != elf.STT_FUNC || sym.Section == elf.SHN_UNDEF {
			continue
		}
		if err := checkSymbol(kind, sym.Name, approved); err != nil {
			return nil, err
		}
		symbols = append(symbols, sym.Name)
	}
	if len(symbols) == 0 {
		return nil, errors.New("missing linked text symbols")
	}
	slices.Sort(symbols)
	return symbols, nil
}

func checkSymbol(kind, sym string, approved packagePolicy) error {
	rel, ok := strings.CutPrefix(sym, module+"/")
	if !ok {
		return nil
	}
	pkg, _, _ := strings.Cut(rel, ".")
	if !approved.allows(module+"/"+pkg, kind) || strings.Contains(sym, "ForKAT") {
		return fmt.Errorf("unapproved linked %s symbol %s", kind, sym)
	}
	return nil
}

func architectureAnchors(c configuration, symbols []string) (map[string]string, error) {
	anchors := []string{
		module + "/aead/aegis256.aesRoundBitslice",
		module + "/aead/aegis256.aegisUpdateArch",
		module + "/aead/aegis256.aegisUpdateAsm",
		module + "/aead/aegis256.aegisUpdateBitslice",
		module + "/internal/kernels.X448FeMul",
	}
	if c.GOARCH == "amd64" || strings.HasPrefix(runtime.Version(), "go1.27.") {
		anchors = append(anchors, module+"/internal/kernels.x448FeMulAsm")
	} else {
		anchors = append(anchors, module+"/internal/kernels.X448FeMulPureGo")
		if findAnchor(symbols, module+"/internal/kernels.x448FeMulAsm") != "" {
			return nil, errors.New("unexpected X448 assembly backend in Go 1.26 arm64")
		}
	}
	matched := make(map[string]string, len(anchors))
	return matched, requireAnchors(matched, symbols, anchors)
}

func operationRows(m *policy, kind string, syms []string) ([]suiteRow, error) {
	var rows []suiteRow
	for _, suite := range m.Suites {
		if (suite.Family == "cascade") != (kind == "cascade") {
			continue
		}
		row := suiteRow{ID: suite.ID, Family: suite.Family}
		for _, op := range m.Families[suite.Family] {
			r, err := linkOperation(m, suite, op, syms)
			if err != nil {
				return nil, fmt.Errorf("%s %s: %w", suite.ID, op.Name, err)
			}
			row.Operations = append(row.Operations, r)
		}
		rows = append(rows, row)
	}
	return rows, nil
}

func linkOperation(m *policy, suite suitePolicy, op operationDef, syms []string) (operationRow, error) {
	routes := suite.Routes[op.Group]
	backend := m.classify(routes)
	if backend == "" || backend != suite.Backends[op.Group] {
		return operationRow{}, errors.New("missing or changed backend policy")
	}
	r := operationRow{
		Operation: op.Name, Backend: backend, Routes: routes, Symbols: make(map[string]string),
		Functional: slices.Clone(op.Theorems), Execution: executionRef{Report: op.Execution, Scope: op.Name},
		Assumptions: append(slices.Clone(op.Assumptions), "ordinary non-FIPS runtime; public built-in suites and the declared probe bindings only", "linked text establishes availability in the whole consumer, not selection by one invocation"),
	}
	if err := requireAnchors(r.Symbols, syms, op.Anchors); err != nil {
		return operationRow{}, err
	}
	for _, name := range routes {
		c := m.Components[name]
		if err := requireAnchors(r.Symbols, syms, c.Anchors); err != nil {
			return operationRow{}, err
		}
		r.Functional = append(r.Functional, c.Functional...)
		r.Memory = append(r.Memory, c.Memory...)
		r.ConstantTime = append(r.ConstantTime, c.ConstantTime...)
		r.Assumptions = append(r.Assumptions, c.Assumptions...)
	}
	for _, claim := range r.Functional {
		if suite.Family != "authbox" && strings.HasPrefix(claim, "Spec.Refinement.StreamHistory.") {
			return operationRow{}, errors.New("signed stream history requires AuthBox")
		}
	}
	return r, nil
}

func requireAnchors(out map[string]string, symbols, anchors []string) error {
	for _, anchor := range anchors {
		sym := findAnchor(symbols, anchor)
		if sym == "" {
			return fmt.Errorf("missing approved linked anchor %s", anchor)
		}
		out[anchor] = sym
	}
	return nil
}

func findAnchor(symbols []string, anchor string) string {
	for _, name := range []string{anchor, anchor + ".abi0"} {
		if _, ok := slices.BinarySearch(symbols, name); ok {
			return name
		}
	}
	return ""
}
