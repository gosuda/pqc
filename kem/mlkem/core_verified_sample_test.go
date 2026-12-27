package mlkem

import "testing"

func refCBD(buf []byte, eta int) poly {
	var out poly
	for i := range 256 {
		var a, b int16
		for j := range eta {
			bitPos := 2*i*eta + j
			a += int16((buf[bitPos/8] >> uint(bitPos%8)) & 1)
			bitPosB := 2*i*eta + eta + j
			b += int16((buf[bitPosB/8] >> uint(bitPosB%8)) & 1)
		}
		out[i] = a - b
	}
	return out
}

func assertPolyBounds(t *testing.T, label string, p *poly, bounds [2]int16) {
	t.Helper()
	for n, c := range p {
		if c < bounds[0] || c > bounds[1] {
			t.Fatalf("%s coeff[%d] = %d out of [%d, %d]", label, n, c, bounds[0], bounds[1])
		}
	}
}

func checkCBDPattern(t *testing.T, pat byte) {
	t.Helper()
	var buf2 [128]byte
	var buf3 [192]byte
	for i := range buf2 {
		buf2[i] = pat ^ byte(i*37+11)
	}
	for i := range buf3 {
		buf3[i] = pat ^ byte(i*53+7)
	}
	got2 := sampleCBD2(buf2[:])
	if got2 != refCBD(buf2[:], 2) {
		t.Fatalf("sampleCBD2 mismatch for pattern 0x%02x", pat)
	}
	assertPolyBounds(t, "sampleCBD2", &got2, [2]int16{-2, 2})

	got3 := sampleCBD3(buf3[:])
	if got3 != refCBD(buf3[:], 3) {
		t.Fatalf("sampleCBD3 mismatch for pattern 0x%02x", pat)
	}
	assertPolyBounds(t, "sampleCBD3", &got3, [2]int16{-3, 3})
}

func TestSampleCBDBoundsAndOracleParity(t *testing.T) {
	for _, pat := range []byte{0x00, 0xFF, 0x55, 0xAA, 0x33, 0xCC, 0x0F, 0xF0} {
		checkCBDPattern(t, pat)
	}
}

func TestSampleNTT4xParityAndBounds(t *testing.T) {
	var rho [32]byte
	for i := range rho {
		rho[i] = byte(i*13 + 5)
	}
	cols := [4]uint8{0, 1, 2, 3}
	rows := [4]uint8{3, 2, 1, 0}
	var batch [4]poly
	sampleNTT4x(&rho, cols, rows, &batch)
	for lane := range 4 {
		single := sampleNTT(&rho, cols[lane], rows[lane])
		if batch[lane] != single {
			t.Fatalf("sampleNTT4x lane %d mismatch with sampleNTT", lane)
		}
		assertPolyBounds(t, "sampleNTT", &single, [2]int16{0, 3328})
	}
	var sigma [32]byte
	sigma[0] = 0x42
	for _, eta := range []int{2, 3} {
		p := prfCBD(&sigma, 7, eta)
		assertPolyBounds(t, "prfCBD", &p, [2]int16{int16(-eta), int16(eta)})
	}
}
