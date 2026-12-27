package x448

import "testing"

type binsecLadderState struct {
	x1   fieldElem
	x2   fieldElem
	z2   fieldElem
	x3   fieldElem
	z3   fieldElem
	swap uint8
}

//go:noinline
func binsecX448CSwap(swapPtr *uint8, a, b *fieldElem) {
	feCSwap(*swapPtr&1, a, b)
}

//go:noinline
func binsecX448LadderStep(st *binsecLadderState) {
	swap := st.swap & 1
	feCSwap(swap, &st.x2, &st.x3)
	feCSwap(swap, &st.z2, &st.z3)

	var a, aa, b, bb, e, c, d, da, cb, sum, diff, a24e, t fieldElem
	feAdd(&a, &st.x2, &st.z2)
	feSqr(&aa, &a)
	feSub(&b, &st.x2, &st.z2)
	feSqr(&bb, &b)
	feSub(&e, &aa, &bb)
	feAdd(&c, &st.x3, &st.z3)
	feSub(&d, &st.x3, &st.z3)
	feMul(&da, &d, &a)
	feMul(&cb, &c, &b)
	feAdd(&sum, &da, &cb)
	feSqr(&st.x3, &sum)
	feSub(&diff, &da, &cb)
	feSqr(&diff, &diff)
	feMul(&st.z3, &st.x1, &diff)
	feMul(&st.x2, &aa, &bb)
	feMulA24(&a24e, &e)
	feAdd(&t, &aa, &a24e)
	feMul(&st.z2, &e, &t)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var swap uint8
	var a, b fieldElem
	var st binsecLadderState
	binsecX448CSwap(&swap, &a, &b)
	binsecX448LadderStep(&st)
}
