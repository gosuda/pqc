//go:build arm64 && !purego

package aegis256

import "gosuda.org/pqc/internal/cpu"

//ct:strict
//go:noescape
func aesRoundAsm(out, st, rk *[16]byte)

//ct:strict
//go:noescape
func aegisUpdateAsm(s *[6][16]byte, m *[16]byte)

//ct:strict
//go:noinline
func aesRoundArch(st, rk [16]byte) [16]byte {
	if cpu.HasARM64AES() { // ct:public-branch(cpu-dispatch)
		var out [16]byte
		aesRoundAsm(&out, &st, &rk)
		return out
	}
	return aesRoundBitslice(st, rk)
}

//ct:strict
//go:noinline
func aegisUpdateArch(s *state, m [16]byte) {
	if cpu.HasARM64AES() { // ct:public-branch(cpu-dispatch)
		aegisUpdateAsm((*[6][16]byte)(s), &m)
		return
	}
	aegisUpdateBitslice(s, m)
}
