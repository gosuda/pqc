package extract_test

import (
	"path/filepath"
	"testing"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/extract"
)

func TestExtractProductionCodebase(t *testing.T) {
	root := filepath.Join("..", "..", "..", "..", "..")
	specDir := filepath.Join(root, "spec", "protocol")
	prog, specs, err := extract.Extract(root, specDir)
	if err != nil {
		t.Fatalf("Extract failed: %v", err)
	}
	if len(prog.Families) != 11 {
		t.Fatalf("expected 11 families, got %d", len(prog.Families))
	}
	if len(specs.ByFamily) != 7 {
		t.Fatalf("expected 7 YAML specs, got %d", len(specs.ByFamily))
	}
	if len(prog.AllGoFiles) < 20 {
		t.Fatalf("expected >= 20 hashed Go files, got %d", len(prog.AllGoFiles))
	}
	for name, fam := range prog.Families {
		t.Logf("family=%s files=%d roles=%d domains=%d primitives=%d",
			name, len(fam.GoFiles), len(fam.Roles), len(fam.Domains), len(fam.Primitives))
	}
}
