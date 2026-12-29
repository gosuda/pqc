package xmss

import "testing"

//go:noinline
func binsecXMSSBaseW16(lengths *[xmssOTSLen]uint8, msg *[xmssN]byte) {
	baseW16(msg, lengths)
}

//go:noinline
func binsecXMSSADRSBytes(dst *[xmssN]byte, a *adrs, treePtr *uint64, otsPtr *uint32) {
	a.setLayer(0)
	a.setTree(*treePtr)
	a.setType(adrsTypeOTS)
	a.setOTS(*otsPtr)
	a.bytes(dst)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var lengths [xmssOTSLen]uint8
	var msg [xmssN]byte
	msg[0] = 0xA5
	binsecXMSSBaseW16(&lengths, &msg)
	if lengths[0] != 0x0A || lengths[1] != 0x05 {
		t.Fatalf("binsecXMSSBaseW16 unexpected digits: %d, %d", lengths[0], lengths[1])
	}
	var dst [xmssN]byte
	var a adrs
	tree := uint64(0x0102030405060708)
	ots := uint32(0x11223344)
	binsecXMSSADRSBytes(&dst, &a, &tree, &ots)
	if dst[4] != 0x01 || dst[16] != 0x11 {
		t.Fatalf("binsecXMSSADRSBytes unexpected output: %x", dst)
	}
}
