//go:build (!amd64 && !arm64) || purego

package aegis256

//ct:strict
//go:noinline
func aesRoundArch(st, rk [16]byte) [16]byte {
	return aesRoundBitslice(st, rk)
}

//ct:strict
//go:noinline
func aegisUpdateArch(s *state, m [16]byte) {
	aegisUpdateBitslice(s, m)
}
