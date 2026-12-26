package mlkem

import "testing"

// Binsec/Rel ABIInternal verification targets compiled directly into the standard
// `go test -c` test binary so Layer 3 analyzes real production Go ABIInternal code.

//go:noinline
func binsecEncodeMsg(dst *[32]byte, p *poly) {
	encodeMsg(dst, p)
}

// binsecDecapsSec512 groups secret ML-KEM-512 decapsulation inputs (dkPKE || z = 800B)
// separately from symbolic public inputs (tHat || H(ek) || ct = 1568B) and the concrete
// 32B public matrix seed rho, so Binsec/Rel taints all 800B of dkPKE || z as secret and
// keeps ct symbolic (propagating full secret taint through innerProdINTT, FO re-encryption,
// ctDiffBytes, and Copy32) while concrete rho terminates public sampleNTT deterministically.
type binsecDecapsSec512 struct {
	dkPKE [768]byte
	z     [32]byte
}

type binsecDecapsPub512 struct {
	tHat [768]byte
	h    [32]byte
	ct   [768]byte
}

//go:noinline
func binsecDecaps512(ssOut *[SharedKeySize]byte, sec *binsecDecapsSec512, pub *binsecDecapsPub512, rho *[32]byte) {
	var dk [1632]byte
	copy(dk[0:768], sec.dkPKE[:])
	copy(dk[768:1536], pub.tHat[:])
	copy(dk[1536:1568], rho[:])
	copy(dk[1568:1600], pub.h[:])
	copy(dk[1600:1632], sec.z[:])
	decapsInternal(paramTable[param512], dk[:], pub.ct[:], ssOut)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var dst [32]byte
	var p poly
	binsecEncodeMsg(&dst, &p)

	var ss [SharedKeySize]byte
	var sec binsecDecapsSec512
	var pub binsecDecapsPub512
	var rho [32]byte
	binsecDecaps512(&ss, &sec, &pub, &rho)
	if len(ss) != SharedKeySize {
		t.Fatal("unreachable")
	}
}
