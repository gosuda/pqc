package keccak

import (
	"bytes"
	"crypto/sha3"
	"encoding/hex"
	"testing"
)

func mustDecodeHex(t *testing.T, s string) []byte {
	t.Helper()
	b, err := hex.DecodeString(s)
	if err != nil {
		t.Fatalf("invalid hex %q: %v", s, err)
	}
	return b
}

func TestNISTAndRFC9861Vectors(t *testing.T) {
	// FIPS 202 SHA3-256("")
	got256 := SumSHA3256(nil)
	want256 := mustDecodeHex(t, "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a")
	if !bytes.Equal(got256[:], want256) {
		t.Fatalf("SHA3-256(\"\") = %x, want %x", got256, want256)
	}

	// FIPS 202 SHA3-512("")
	got512 := SumSHA3512(nil)
	want512 := mustDecodeHex(t, "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a615b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26")
	if !bytes.Equal(got512[:], want512) {
		t.Fatalf("SHA3-512(\"\") = %x, want %x", got512, want512)
	}

	// RFC 9861 TurboSHAKE128 & TurboSHAKE256 test vectors
	tsCases := []struct {
		name    string
		is256   bool
		msgHex  string
		ds      uint8
		wantHex string
	}{
		{"TS128-empty-1F", false, "", 0x1F, "1e415f1c5983aff2169217277d17bb538cd945a397ddec541f1ce41af2c1b74c"},
		{"TS128-FF-06", false, "ff", 0x06, "8ec9c66465ed0d4a6c35d13506718d687a25cb05c74cca1e42501abd83874a67"},
		{"TS128-FFFFFF-07", false, "ffffff", 0x07, "b658576001cad9b1e5f399a9f77723bba05458042d68206f7252682dba3663ed"},
		{"TS256-empty-1F", true, "", 0x1F, "367a329dafea871c7802ec67f905ae13c57695dc2c6663c61035f59a18f8e7db"},
	}
	for _, tc := range tsCases {
		var got [32]byte
		msg := mustDecodeHex(t, tc.msgHex)
		if tc.is256 {
			SumTurboSHAKE256(got[:], msg, tc.ds)
		} else {
			SumTurboSHAKE128(got[:], msg, tc.ds)
		}
		want := mustDecodeHex(t, tc.wantHex)
		if !bytes.Equal(got[:], want) {
			t.Fatalf("%s: got %x, want %x", tc.name, got, want)
		}
	}
}

func TestTurboSHAKEInvalidDomainSepPanics(t *testing.T) {
	assertPanics := func(name string, fn func()) {
		t.Helper()
		defer func() {
			if recover() == nil {
				t.Fatalf("%s: expected panic, got none", name)
			}
		}()
		fn()
	}
	assertPanics("TS128-0x80", func() { _ = NewTurboSHAKE128(0x80) })
	assertPanics("TS256-0xFF", func() { _ = NewTurboSHAKE256(0xFF) })
	assertPanics("zero-sponge", func() { var s Sponge; s.Write([]byte{1}) })
	assertPanics("write-after-read", func() {
		s := NewSHAKE128()
		var out [8]byte
		s.Read(out[:])
		s.Write([]byte{1})
	})
}

func TestStdlibSHA3Parity(t *testing.T) {
	lengths := []int{0, 1, 7, 71, 72, 73, 135, 136, 137, 167, 168, 169, 336, 1000, 4096}
	for _, n := range lengths {
		verifyStdlibSHA3ForLen(t, n)
	}
}

func verifyStdlibSHA3ForLen(t *testing.T, n int) {
	t.Helper()
	msg := make([]byte, n)
	for i := range msg {
		msg[i] = byte((i*37 + 13) & 0xFF)
	}
	if SumSHA3256(msg) != sha3.Sum256(msg) {
		t.Fatalf("SHA3-256 mismatch at len=%d", n)
	}
	if SumSHA3512(msg) != sha3.Sum512(msg) {
		t.Fatalf("SHA3-512 mismatch at len=%d", n)
	}
	gotS128 := make([]byte, 512)
	s128 := NewSHAKE128()
	s128.Write(msg[:n/2])
	s128.Write(msg[n/2:])
	s128.Read(gotS128[:17])
	s128.Read(gotS128[17:])
	std128 := sha3.NewSHAKE128()
	_, _ = std128.Write(msg)
	wantS128 := make([]byte, 512)
	_, _ = std128.Read(wantS128)
	if !bytes.Equal(gotS128, wantS128) {
		t.Fatalf("SHAKE128 mismatch at len=%d", n)
	}

	gotS256 := make([]byte, 512)
	SumSHAKE256(gotS256, msg)
	std256 := sha3.NewSHAKE256()
	_, _ = std256.Write(msg)
	wantS256 := make([]byte, 512)
	_, _ = std256.Read(wantS256)
	if !bytes.Equal(gotS256, wantS256) {
		t.Fatalf("SHAKE256 mismatch at len=%d", n)
	}
}

func TestKeccak4xMatches1xAcrossLengths(t *testing.T) {
	testLengths := make([]int, 0, 200)
	for i := range 181 {
		testLengths = append(testLengths, i)
	}
	testLengths = append(testLengths, 255, 256, 271, 272, 273, 335, 336, 337, 512, 1024, 2048, 4095, 4096)

	for _, n := range testLengths {
		verifyKeccak4xForLen(t, n)
	}
}

func verifyKeccak4xForLen(t *testing.T, n int) {
	t.Helper()
	var ins, out4 [4][]byte
	for k := range 4 {
		ins[k] = make([]byte, n)
		for i := range ins[k] {
			ins[k][i] = byte((i*17 + k*53 + n) & 0xFF)
		}
		out4[k] = make([]byte, 400)
	}
	out1 := make([]byte, 400)

	st128 := NewSHAKE128x4()
	st128.AbsorbOnce(ins)
	// Incremental non-rate-aligned squeezes must match 1x SHAKE128 identically.
	st128.SqueezeBytes([4][]byte{out4[0][:31], out4[1][:31], out4[2][:31], out4[3][:31]})
	st128.SqueezeBytes([4][]byte{out4[0][31:], out4[1][31:], out4[2][31:], out4[3][31:]})
	st128.Zeroize()
	for k := range 4 {
		s := NewSHAKE128()
		s.Write(ins[k])
		s.Read(out1)
		if !bytes.Equal(out4[k], out1) {
			t.Fatalf("SHAKE128x4 lane %d mismatch at len=%d", k, n)
		}
	}

	st256 := NewSHAKE256x4()
	st256.AbsorbOnce(ins)
	st256.SqueezeBytes(out4)
	st256.Zeroize()
	for k := range 4 {
		SumSHAKE256(out1, ins[k])
		if !bytes.Equal(out4[k], out1) {
			t.Fatalf("SHAKE256x4 lane %d mismatch at len=%d", k, n)
		}
	}
}

func TestState4xSqueezeBlocksAndGuards(t *testing.T) {
	ins := [4][]byte{[]byte("a0"), []byte("b1"), []byte("c2"), []byte("d3")}
	var blkOut [4][2 * RateSHAKE128]byte
	outs := [4][]byte{blkOut[0][:], blkOut[1][:], blkOut[2][:], blkOut[3][:]}

	st := NewSHAKE128x4()
	st.AbsorbOnce(ins)
	st.SqueezeBlocks(outs, 2)
	for k := range 4 {
		var want [2 * RateSHAKE128]byte
		s := NewSHAKE128()
		s.Write(ins[k])
		s.Read(want[:])
		if blkOut[k] != want {
			t.Fatalf("SqueezeBlocks lane %d mismatch", k)
		}
	}

	assertPanics := func(name string, fn func()) {
		t.Helper()
		defer func() {
			if recover() == nil {
				t.Fatalf("%s: expected panic", name)
			}
		}()
		fn()
	}
	assertPanics("double-absorb", func() { st.AbsorbOnce(ins) })
	assertPanics("squeeze-before-absorb", func() { x := NewSHAKE128x4(); x.SqueezeBlocks(outs, 1) })
	assertPanics("negative-blocks", func() { x := NewSHAKE128x4(); x.AbsorbOnce(ins); x.SqueezeBlocks(outs, -1) })
	assertPanics("unequal-inputs", func() { x := NewSHAKE128x4(); x.AbsorbOnce([4][]byte{{1}, {1, 2}, {1}, {1}}) })
	assertPanics("sponge4x-long-in-128", func() {
		var s Sponge4x
		var big [RateSHAKE128]byte
		s.InitSHAKE128x4(big[:], big[:1], big[:1], big[:1])
	})
	assertPanics("sponge4x-long-in-256", func() {
		var s Sponge4x
		var big [RateSHAKE256]byte
		s.InitSHAKE256x4(big[:1], big[:], big[:1], big[:1])
	})
	assertPanics("sponge4x-short-squeeze", func() {
		var s Sponge4x
		s.InitSHAKE128x4([]byte{1}, []byte{2}, []byte{3}, []byte{4})
		var b [RateSHAKE128]byte
		s.SqueezeBlocks(b[:], b[:], b[:], b[:RateSHAKE128-1])
	})
	assertPanics("sponge4x-unequal-read", func() {
		var s Sponge4x
		s.InitSHAKE256x4([]byte{1}, []byte{2}, []byte{3}, []byte{4})
		var a [32]byte
		s.ReadExact(a[:16], a[:32], a[:16], a[:16])
	})
}

func TestZeroAllocHotPaths(t *testing.T) {
	var in [64]byte
	var out [64]byte
	var b0, b1, b2, b3 [RateSHAKE128]byte
	if allocs := testing.AllocsPerRun(100, func() {
		_ = SumSHA3256(in[:])
	}); allocs != 0 {
		t.Fatalf("SumSHA3256 allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(100, func() {
		SumSHAKE256(out[:], in[:])
	}); allocs != 0 {
		t.Fatalf("SumSHAKE256 allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(100, func() {
		st := NewSHAKE128x4()
		st.AbsorbOnce([4][]byte{in[:], in[:], in[:], in[:]})
		st.SqueezeBlocks([4][]byte{b0[:], b1[:], b2[:], b3[:]}, 1)
		st.Zeroize()
	}); allocs != 0 {
		t.Fatalf("State4x allocs = %v, want 0", allocs)
	}
}
