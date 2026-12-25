package audit

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
)

// EdgeCorpus holds deterministic boundary test vectors generated for fuzzing and regression replay.
type EdgeCorpus struct {
	Package   string  `json:"package"`
	Predicate string  `json:"predicate"`
	Values    []int64 `json:"values"`
}

// GenerateEdgeCorpora writes deterministic boundary corpora under testdata/edge/<pkg>/<predicate>.json.
func GenerateEdgeCorpora(repoRoot string) (int, error) {
	corpora := []EdgeCorpus{
		{
			Package:   "internal_kernels",
			Predicate: "montgomery_reduce",
			Values:    []int64{-109084672, -109084671, -11082241, -65536, -3329, -1665, -1, 0, 1, 1664, 3328, 3329, 65536, 11082241, 109084671},
		},
		{
			Package:   "internal_kernels",
			Predicate: "barrett_reduce",
			Values:    []int64{-32768, -32767, -3329, -1665, -1664, -1, 0, 1, 1664, 1665, 3328, 3329, 32766, 32767},
		},
		{
			Package:   "internal_kernels",
			Predicate: "compress4",
			Values:    []int64{0, 1, 104, 105, 312, 313, 1664, 1665, 3120, 3121, 3224, 3225, 3327, 3328},
		},
		{
			Package:   "internal_keccak",
			Predicate: "rate_boundaries",
			Values:    []int64{0, 1, 71, 72, 73, 135, 136, 137, 167, 168, 169, 335, 336, 337, 4095, 4096},
		},
		{
			Package:   "internal_aegis256",
			Predicate: "block_boundaries",
			Values:    []int64{0, 1, 14, 15, 16, 17, 31, 32, 33, 47, 48, 64, 65, 255, 256},
		},
	}

	baseDir := filepath.Join(filepath.Clean(repoRoot), "testdata", "edge")
	for _, c := range corpora {
		dir := filepath.Join(baseDir, c.Package)
		if err := os.MkdirAll(dir, 0o750); err != nil {
			return 0, fmt.Errorf("ctaudit edgegen mkdir %s: %w", dir, err)
		}
		raw, err := json.MarshalIndent(c, "", "  ")
		if err != nil {
			return 0, fmt.Errorf("ctaudit edgegen marshal %s: %w", c.Predicate, err)
		}
		raw = append(raw, '\n')
		path := filepath.Join(dir, c.Predicate+".json")
		if err := os.WriteFile(path, raw, 0o600); err != nil {
			return 0, fmt.Errorf("ctaudit edgegen write %s: %w", path, err)
		}
	}
	return len(corpora), nil
}
