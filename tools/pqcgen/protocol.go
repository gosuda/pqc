package main

import (
	"fmt"
	"os"
	"path/filepath"

	"gosuda.org/pqc/tools/pqcgen/emit"
)

func generateProtocols(cleanRoot, specDir string) (int, error) {
	iesRaw, err := os.ReadFile(filepath.Join(specDir, "cascade_ies.yml"))
	if err != nil {
		return 0, fmt.Errorf("read cascade_ies.yml: %w", err)
	}
	iesSpec, err := parseProtocolYAML(iesRaw)
	if err != nil {
		return 0, fmt.Errorf("parse cascade_ies.yml: %w", err)
	}
	pqsRaw, err := os.ReadFile(filepath.Join(specDir, "cascade_pqs.yml"))
	if err != nil {
		return 0, fmt.Errorf("read cascade_pqs.yml: %w", err)
	}
	pqsSpec, err := parseProtocolYAML(pqsRaw)
	if err != nil {
		return 0, fmt.Errorf("parse cascade_pqs.yml: %w", err)
	}

	iesGo, err := emit.CascadeIESGo(iesSpec.Domains)
	if err != nil {
		return 0, fmt.Errorf("emit cascade_gen.go: %w", err)
	}
	pqsGo, err := emit.CascadePQSGo(pqsSpec.Domains)
	if err != nil {
		return 0, fmt.Errorf("emit protocol_gen.go: %w", err)
	}

	iesDir := filepath.Join(cleanRoot, "internal", "cascade")
	pqsDir := filepath.Join(cleanRoot, "exp", "cascade")
	pvDir := filepath.Join(cleanRoot, "verify", "proverif", "generated")
	for _, d := range []string{iesDir, pqsDir, pvDir} {
		if err := os.MkdirAll(d, 0o750); err != nil { //nolint:gosec // CLI generator target directory
			return 0, fmt.Errorf("mkdir %s: %w", d, err)
		}
	}
	if err := os.WriteFile(filepath.Join(iesDir, "cascade_gen.go"), iesGo, 0o600); err != nil { //nolint:gosec // CLI generator output
		return 0, fmt.Errorf("write cascade_gen.go: %w", err)
	}
	if err := os.WriteFile(filepath.Join(pqsDir, "protocol_gen.go"), pqsGo, 0o600); err != nil { //nolint:gosec // CLI generator output
		return 0, fmt.Errorf("write protocol_gen.go: %w", err)
	}

	allScenarios := make([]string, 0, len(iesSpec.SecurityScenarios)+len(pqsSpec.SecurityScenarios))
	allScenarios = append(allScenarios, iesSpec.SecurityScenarios...)
	allScenarios = append(allScenarios, pqsSpec.SecurityScenarios...)
	arts, err := emit.ProVerifModels(allScenarios)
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
