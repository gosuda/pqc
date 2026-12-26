package pqc_test

import (
	"testing"

	"gosuda.org/pqc"
)

func TestClearBytes(t *testing.T) {
	pqc.ClearBytes(nil)
	pqc.ClearBytes([]byte{})

	buf := []byte{1, 2, 3, 4, 5, 6, 7, 8, 9, 10}
	pqc.ClearBytes(buf)
	for i, b := range buf {
		if b != 0 {
			t.Fatalf("buf[%d] = %d, want 0", i, b)
		}
	}
}
