package hqc

import (
	"bytes"
	"testing"
)

func flipRSSymbol(cw *[maxVecWords]uint64, symIdx, wordsPerSym int) {
	base := symIdx * wordsPerSym
	for w := range wordsPerSym {
		cw[base+w] ^= ^uint64(0)
	}
}

func checkRMRSErrorRadiusForParam(t *testing.T, p Parameters) {
	t.Helper()
	var msg [maxK]byte
	for i := range p.k {
		msg[i] = byte((i*37 + 11) & 0xFF)
	}
	var cw [maxVecWords]uint64
	rmrsEncode(p, &cw, msg[:p.k])

	corrupted := cw
	wordsPerSym := 2 * p.rmMult
	for sym := range p.delta {
		flipRSSymbol(&corrupted, p.n1-1-sym, wordsPerSym)
	}
	var out [maxK]byte
	rmrsDecode(p, out[:p.k], &corrupted)
	if !bytes.Equal(out[:p.k], msg[:p.k]) {
		t.Fatalf("%s: failed to recover exact t=%d symbol errors", p.name, p.delta)
	}

	flipRSSymbol(&corrupted, p.n1-1-p.delta, wordsPerSym)
	rmrsDecode(p, out[:p.k], &corrupted)
	if bytes.Equal(out[:p.k], msg[:p.k]) {
		t.Fatalf("%s: unexpectedly decoded beyond radius t+1=%d", p.name, p.delta+1)
	}
}

func TestRMRSErrorRadiusEdges(t *testing.T) {
	for _, p := range []Parameters{HQC128Draft2025(), HQC192Draft2025(), HQC256Draft2025()} {
		checkRMRSErrorRadiusForParam(t, p)
	}
}
