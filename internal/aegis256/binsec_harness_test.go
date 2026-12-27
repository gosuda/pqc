package aegis256

import (
	"testing"

	"gosuda.org/pqc/internal/subtleext"
)

//go:noinline
func binsecAegisUpdate(s *state, m *[16]byte) {
	s.update(*m)
}

//go:noinline
func binsecAegisTagVerify(a, b *[TagSize256]byte) uint8 {
	return subtleext.Equal32(a, b)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var s state
	var m [16]byte
	var a, b [TagSize256]byte
	binsecAegisUpdate(&s, &m)
	_ = binsecAegisTagVerify(&a, &b)
}
