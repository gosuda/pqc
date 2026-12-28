package decaf448_test

import (
	"encoding/hex"
	"testing"

	"gosuda.org/pqc/curve/decaf448"
)

func seedDecafPointCorpus(f *testing.F) {
	f.Helper()
	genBytes, err := hex.DecodeString(
		"66666666666666666666666666666666666666666666666666666666" +
			"33333333333333333333333333333333333333333333333333333333")
	if err != nil {
		f.Fatalf("hex decode generator: %v", err)
	}
	allFF := make([]byte, decaf448.ElementSize)
	for i := range allFF {
		allFF[i] = 0xFF
	}
	f.Add(genBytes)
	f.Add(make([]byte, decaf448.ElementSize))
	f.Add(allFF)
	f.Add([]byte{})
	f.Add([]byte{0x01, 0x02, 0x03})
}

func FuzzNewBasePoint(f *testing.F) {
	seedDecafPointCorpus(f)
	f.Fuzz(func(t *testing.T, data []byte) {
		pt, err := decaf448.NewBasePoint(data)
		if err != nil {
			return
		}
		got := pt.Bytes()
		if len(data) != decaf448.ElementSize {
			t.Fatalf("accepted non-56-byte input of len %d", len(data))
		}
		var zero [decaf448.ElementSize]byte
		if got == zero {
			t.Fatal("accepted identity encoding")
		}
		for i := range decaf448.ElementSize {
			if got[i] != data[i] {
				t.Fatalf("canonical roundtrip mismatch at byte %d", i)
			}
		}
	})
}

func FuzzNewDynamicPoint(f *testing.F) {
	seedDecafPointCorpus(f)
	f.Fuzz(func(t *testing.T, data []byte) {
		pt, err := decaf448.NewDynamicPoint(data)
		if err != nil {
			return
		}
		got := pt.Bytes()
		if len(data) != decaf448.ElementSize {
			t.Fatalf("accepted non-56-byte input of len %d", len(data))
		}
		var zero [decaf448.ElementSize]byte
		if got == zero {
			t.Fatal("accepted identity encoding")
		}
		for i := range decaf448.ElementSize {
			if got[i] != data[i] {
				t.Fatalf("canonical roundtrip mismatch at byte %d", i)
			}
		}
	})
}
