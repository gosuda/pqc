package keccak_test

import (
	"testing"

	"gosuda.org/pqc/internal/keccak"
)

func BenchmarkPermute24x4(b *testing.B) {
	var s0, s1, s2, s3 [25]uint64
	s0[0], s1[0], s2[0], s3[0] = 1, 2, 3, 4
	b.ResetTimer()
	for b.Loop() {
		keccak.Permute24x4(&s0, &s1, &s2, &s3)
	}
}
