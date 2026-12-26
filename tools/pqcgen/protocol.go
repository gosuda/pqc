package main

import (
	"fmt"
	"os"
	"path/filepath"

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
	specRoot, err := os.OpenRoot(specDir)
	if err != nil {
		return 0, fmt.Errorf("open spec dir %s: %w", specDir, err)
	}
	defer func() {
		_ = specRoot.Close()
	}()

	iesSpec, err := loadProtocolSpec(specRoot, "cascade_ies.yml")
	if err != nil {
		return 0, err
	}
	pqsSpec, err := loadProtocolSpec(specRoot, "cascade_pqs.yml")
	if err != nil {
		return 0, err
	}
	if err := writeProtocolGoFiles(cleanRoot, iesSpec, pqsSpec); err != nil {
		return 0, err
	}
	allScenarios := make([]string, 0, len(iesSpec.SecurityScenarios)+len(pqsSpec.SecurityScenarios))
	allScenarios = append(allScenarios, iesSpec.SecurityScenarios...)
	allScenarios = append(allScenarios, pqsSpec.SecurityScenarios...)
	return writeProVerifModels(cleanRoot, allScenarios)
}
