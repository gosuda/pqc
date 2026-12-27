package main

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"gosuda.org/pqc/tools/pqcgen/emit"
)

func loadProtocolSpec(specRoot *os.Root, filename string) (ProtocolSpec, error) {
	raw, err := specRoot.ReadFile(filename)
	if err != nil {
		return ProtocolSpec{}, fmt.Errorf("read %s: %w", filename, err)
	}
	spec, err := parseProtocolYAML(raw)
	if err != nil {
		return ProtocolSpec{}, fmt.Errorf("parse %s: %w", filename, err)
	}
	return spec, nil
}

type loadedProtocolSet struct {
	iesSpec   ProtocolSpec
	pqsSpec   ProtocolSpec
	hasIES    bool
	hasPQS    bool
	scenarios []string
}

func (s *loadedProtocolSet) recordSpec(name string, spec ProtocolSpec, seen map[string]string) error {
	if name == "cascade_ies.yml" {
		s.iesSpec, s.hasIES = spec, true
	} else if name == "cascade_pqs.yml" {
		s.pqsSpec, s.hasPQS = spec, true
	}
	var err error
	s.scenarios, err = appendUniqueScenarios(s.scenarios, seen, name, spec.SecurityScenarios)
	return err
}

func discoverProtocolYAMLFiles(specDir string) ([]string, error) {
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
	sort.Strings(names)
	return names, nil
}

func appendUniqueScenarios(dst []string, seen map[string]string, file string, scenarios []string) ([]string, error) {
	for _, sc := range scenarios {
		if prev, dup := seen[sc]; dup {
			return nil, fmt.Errorf("duplicate proverif scenario %q in %s and %s", sc, prev, file)
		}
		seen[sc] = file
		dst = append(dst, sc)
	}
	return dst, nil
}

func loadAllProtocolSpecs(specDir string) (loadedProtocolSet, error) {
	names, err := discoverProtocolYAMLFiles(specDir)
	if err != nil {
		return loadedProtocolSet{}, err
	}
	specRoot, err := os.OpenRoot(specDir)
	if err != nil {
		return loadedProtocolSet{}, fmt.Errorf("open spec dir %s: %w", specDir, err)
	}
	defer func() {
		_ = specRoot.Close()
	}()

	var out loadedProtocolSet
	seen := make(map[string]string)
	for _, name := range names {
		spec, err := loadProtocolSpec(specRoot, name)
		if err != nil {
			return loadedProtocolSet{}, err
		}
		if err := out.recordSpec(name, spec, seen); err != nil {
			return loadedProtocolSet{}, err
		}
	}
	if !out.hasIES || !out.hasPQS {
		return loadedProtocolSet{}, fmt.Errorf("spec dir %s missing cascade_ies.yml or cascade_pqs.yml", specDir)
	}
	return out, nil
}

func writeProtocolGoFiles(cleanRoot string, iesSpec, pqsSpec ProtocolSpec) error {
	iesGo, err := emit.CascadeIESGo(iesSpec.Domains)
	if err != nil {
		return fmt.Errorf("emit cascade_gen.go: %w", err)
	}
	pqsGo, err := emit.CascadePQSGo(pqsSpec.Domains)
	if err != nil {
		return fmt.Errorf("emit protocol_gen.go: %w", err)
	}
	targets := [2]struct {
		dir  string
		name string
		data []byte
	}{
		{filepath.Join(cleanRoot, "internal", "cascade"), "cascade_gen.go", iesGo},
		{filepath.Join(cleanRoot, "exp", "cascade"), "protocol_gen.go", pqsGo},
	}
	for _, t := range targets {
		if err := os.MkdirAll(t.dir, 0o750); err != nil {
			return fmt.Errorf("mkdir %s: %w", t.dir, err)
		}
		if err := os.WriteFile(filepath.Join(t.dir, t.name), t.data, 0o600); err != nil {
			return fmt.Errorf("write %s: %w", t.name, err)
		}
	}
	return nil
}

func writeProVerifModels(cleanRoot string, scenarios []string) (int, error) {
	pvDir := filepath.Join(cleanRoot, "verify", "proverif", "generated")
	if err := os.MkdirAll(pvDir, 0o750); err != nil { //nolint:gosec // CLI generator target directory
		return 0, fmt.Errorf("mkdir %s: %w", pvDir, err)
	}
	arts, err := emit.ProVerifModels(scenarios)
	if err != nil {
		return 0, fmt.Errorf("emit proverif models: %w", err)
	}
	for _, a := range arts {
		if err := os.WriteFile(filepath.Join(pvDir, a.Filename), a.Content, 0o600); err != nil { //nolint:gosec // CLI generator output
			return 0, fmt.Errorf("write %s: %w", a.Filename, err)
		}
	}
	manifest := emit.ProVerifManifest(arts)
	if err := os.WriteFile(filepath.Join(pvDir, "manifest.txt"), manifest, 0o600); err != nil { //nolint:gosec // CLI generator output
		return 0, fmt.Errorf("write manifest.txt: %w", err)
	}
	return len(arts), nil
}

func generateProtocols(cleanRoot, specDir string) (int, error) {
	loaded, err := loadAllProtocolSpecs(specDir)
	if err != nil {
		return 0, err
	}
	if err := writeProtocolGoFiles(cleanRoot, loaded.iesSpec, loaded.pqsSpec); err != nil {
		return 0, err
	}
	return writeProVerifModels(cleanRoot, loaded.scenarios)
}
