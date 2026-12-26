package kernels_test

import (
	"testing"

	"gosuda.org/pqc/internal/kernels"
)

func BenchmarkMLKEMNTT(b *testing.B) {
	var p [256]int16
	for i := range p {
		p[i] = int16(i % 3329)
	}
	b.ResetTimer()
	for b.Loop() {
		q := p
		kernels.MLKEMNTT(&q)
		kernels.MLKEMINTT(&q)
	}
}

func BenchmarkMLDSANTT(b *testing.B) {
	var p [256]int32
	for i := range p {
		p[i] = int32(i)
	}
	b.ResetTimer()
	for b.Loop() {
		q := p
		kernels.MLDSANTT(&q)
		kernels.MLDSAINTT(&q)
	}
}
