package aegis256

import "testing"

//go:noinline
func binsecAegisUpdate(s *state, m *[16]byte) {
	s.update(*m)
}

//go:noinline
func binsecAegisTagVerify(a, b *[TagSize256]byte) uint8 {
	return aegisEqualTag256(a, b)
}

//go:noinline
func binsecAegisAESRoundBitslice(out, st, rk *[16]byte) {
	*out = aesRoundBitslice(*st, *rk)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var s state
	var m, out, st, rk [16]byte
	var a, b [TagSize256]byte
	binsecAegisUpdate(&s, &m)
	if eq := binsecAegisTagVerify(&a, &b); eq != 1 {
		t.Fatalf("binsecAegisTagVerify(equal) = %d, want 1", eq)
	}
	b[TagSize256-1] = 1
	if eq := binsecAegisTagVerify(&a, &b); eq != 0 {
		t.Fatalf("binsecAegisTagVerify(diff) = %d, want 0", eq)
	}
	binsecAegisAESRoundBitslice(&out, &st, &rk)
}
