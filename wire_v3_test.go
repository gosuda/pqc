package pqc_test

import (
	"slices"
	"testing"

	"gosuda.org/pqc"
)

// Each bit represents an allowed low nibble of the first byte. Keep the wire
// contract independent of SuiteSpec, including assignments reused from v2.
func headerMasks(id byte) (modes, kinds uint16) {
	switch id {
	case 0x11, 0x12, 0x13:
		return 0x03, 0x02
	case 0x1A:
		return 0x01, 0x02
	case 0x21, 0x22, 0x23, 0x24, 0x25, 0x26:
		return 0x03, 0x300
	case 0x31, 0x32, 0x33, 0x34, 0x35:
		return 0x0F, 0x0C
	case 0x41, 0x42, 0x43, 0x44, 0x45, 0x46:
		return 0x07, 0xF0
	default:
		return 0, 0
	}
}

func TestWireV3HeaderSpace(t *testing.T) {
	for id := range 256 {
		modes, kinds := headerMasks(byte(id))
		for prefix := range 256 {
			b := []byte{byte(prefix), byte(id)}
			var selected uint16
			if prefix>>4 == 3 {
				selected = 1 << (prefix & 15)
			}
			if _, err := pqc.InspectPacket(b); (err == nil) != (selected&modes != 0) {
				t.Fatalf("packet header %x: %v", b, err)
			}
			if _, err := pqc.InspectKey(b); (err == nil) != (selected&kinds != 0) {
				t.Fatalf("key header %x: %v", b, err)
			}
		}
	}
}

func TestV3TransportCommitment(t *testing.T) {
	for _, s := range pqc.AllSuiteSpecs() {
		if s.Family != pqc.FamilyCascade {
			if !s.Security.Has(pqc.AttrCMT4) {
				t.Fatalf("box %x lacks commitment", s.ID)
			}
			continue
		}
		aes := slices.Contains([]pqc.SuiteID{0x22, 0x24, 0x26}, s.ID)
		if !s.Security.Has(pqc.AttrSessionCommit) || s.Security.Has(pqc.AttrCMT4) == aes {
			t.Fatalf("Cascade %x: wrong commitment scope", s.ID)
		}
		if (s.AEAD == pqc.AEADAES256GCM) != aes || (s.TagSize == 16) != aes {
			t.Fatalf("Cascade %x: wrong transport cipher or tag", s.ID)
		}
	}
}
