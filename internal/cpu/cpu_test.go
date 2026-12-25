package cpu_test

import (
	"testing"

	"gosuda.org/pqc/internal/cpu"
)

func TestFeatureGettersDeterministic(t *testing.T) {
	getters := []struct {
		name string
		fn   func() bool
	}{
		{"HasAVX2", cpu.HasAVX2},
		{"HasAVX512", cpu.HasAVX512},
		{"HasAESNI", cpu.HasAESNI},
		{"HasARM64SHA3", cpu.HasARM64SHA3},
		{"HasARM64AES", cpu.HasARM64AES},
		{"HasARM64ASIMD", cpu.HasARM64ASIMD},
	}
	for _, g := range getters {
		first := g.fn()
		second := g.fn()
		if first != second {
			t.Fatalf("%s returned inconsistent values", g.name)
		}
	}
}
