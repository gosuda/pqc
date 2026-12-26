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

func edgeCorporaSpecs() []EdgeCorpus {
	return []EdgeCorpus{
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
		{
			Package:   "conservative_sntrup",
			Predicate: "rq_noncanonical_and_zeropivot",
			Values:    []int64{-33554432, -7879, -7177, -4591, -3939, -3588, -2295, -1, 0, 1, 2295, 2296, 3588, 3589, 3939, 3940, 4591, 7177, 7879, 22957296, 33554432},
		},
		{
			Package:   "conservative_hqc",
			Predicate: "fixed_weight_collisions_and_rmrs_radius",
			Values:    []int64{0, 1, 15, 16, 29, 30, 63, 64, 127, 128, 17668, 17669, 35850, 35851, 57636, 57637, 16714729, 16777215},
		},
		{
			Package:   "conservative_x448",
			Predicate: "fe_carry_weak_extremes",
			Values:    []int64{0, 1, 2, 72057594037927935, 72057594037927936, 144115188075855870},
		},
	}
}

// GenerateEdgeCorpora writes deterministic boundary corpora under testdata/edge/<pkg>/<predicate>.json.
func GenerateEdgeCorpora(repoRoot string) (int, error) {
	corpora := edgeCorporaSpecs()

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
