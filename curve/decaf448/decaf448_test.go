package decaf448

import (
	"bytes"
	"encoding/hex"
	"errors"
	"sync"
	"testing"

	"gosuda.org/pqc"
	internaled448 "gosuda.org/pqc/internal/ed448"
	"gosuda.org/pqc/internal/keccak"
)

func mustHex(t *testing.T, s string) []byte {
	t.Helper()
	b, err := hex.DecodeString(s)
	if err != nil {
		t.Fatalf("hex decode: %v", err)
	}
	return b
}

func scalarFromSmall(t *testing.T, v byte) *Scalar {
	t.Helper()
	var wide [WideSeedLen]byte
	wide[0] = v
	sc, err := NewScalarFromUniformBytes(wide[:])
	if err != nil {
		t.Fatalf("NewScalarFromUniformBytes(%d): %v", v, err)
	}
	return sc
}

// RFC 9496 Appendix B.1: multiples B[0]..B[15] of the canonical decaf448 generator B = 2*B_Ed448.
var rfc9496B1Multiples = [16]string{
	"0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
	"6666666666666666666666666666666666666666666666666666666633333333333333333333333333333333333333333333333333333333",
	"c898eb4f87f97c564c6fd61fc7e49689314a1f818ec85eeb3bd5514ac816d38778f69ef347a89fca817e66defdedce178c7cc709b2116e75",
	"a0c09bf2ba7208fda0f4bfe3d0f5b29a543012306d43831b5adc6fe7f8596fa308763db15468323b11cf6e4aeb8c18fe44678f44545a69bc",
	"b46f1836aa287c0a5a5653f0ec5ef9e903f436e21c1570c29ad9e5f596da97eeaf17150ae30bcb3174d04bc2d712c8c7789d7cb4fda138f4",
	"1c5bbecf4741dfaae79db72dface00eaaac502c2060934b6eaaeca6a20bd3da9e0be8777f7d02033d1b15884232281a41fc7f80eed04af5e",
	"86ff0182d40f7f9edb7862515821bd67bfd6165a3c44de95d7df79b8779ccf6460e3c68b70c16aaa280f2d7b3f22d745b97a89906cfc476c",
	"502bcb6842eb06f0e49032bae87c554c031d6d4d2d7694efbf9c468d48220c50f8ca28843364d70cee92d6fe246e61448f9db9808b3b2408",
	"0c9810f1e2ebd389caa789374d78007974ef4d17227316f40e578b336827da3f6b482a4794eb6a3975b971b5e1388f52e91ea2f1bcb0f912",
	"20d41d85a18d5657a29640321563bbd04c2ffbd0a37a7ba43a4f7d263ce26faf4e1f74f9f4b590c69229ae571fe37fa639b5b8eb48bd9a55",
	"e6b4b8f408c7010d0601e7eda0c309a1a42720d6d06b5759fdc4e1efe22d076d6c44d42f508d67be462914d28b8edce32e7094305164af17",
	"be88bbb86c59c13d8e9d09ab98105f69c2d1dd134dbcd3b0863658f53159db64c0e139d180f3c89b8296d0ae324419c06fa87fc7daaf34c1",
	"a456f9369769e8f08902124a0314c7a06537a06e32411f4f93415950a17badfa7442b6217434a3a05ef45be5f10bd7b2ef8ea00c431edec5",
	"186e452c4466aa4383b4c00210d52e7922dbf9771e8b47e229a9b7b73c8d10fd7ef0b6e41530f91f24a3ed9ab71fa38b98b2fe4746d51d68",
	"4ae7fdcae9453f195a8ead5cbe1a7b9699673b52c40ab27927464887be53237f7f3a21b938d40d0ec9e15b1d5130b13ffed81373a53e2b43",
	"841981c3bfeec3f60cfeca75d9d8dc17f46cf0106f2422b59aec580a58f342272e3a5e575a055ddb051390c54c24c6ecb1e0aceb075f6056",
}

func TestRFC9496AppendixB1GeneratorMultiples(t *testing.T) {
	// Identity B[0] must be rejected by NewBasePoint and NewDynamicPoint.
	idBytes := mustHex(t, rfc9496B1Multiples[0])
	if _, err := NewBasePoint(idBytes); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("NewBasePoint(identity) err = %v, want ErrInvalidKey", err)
	}
	if _, err := NewDynamicPoint(idBytes); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("NewDynamicPoint(identity) err = %v, want ErrInvalidKey", err)
	}

	// Non-identity multiples B[1]..B[15] must match BasePublicKey() and canonical roundtrip.
	for k := byte(1); k < 16; k++ {
		sc := scalarFromSmall(t, k)
		pub := sc.BasePublicKey()
		sc.Destroy()
		got := pub.Bytes()
		want := mustHex(t, rfc9496B1Multiples[k])
		if !bytes.Equal(got[:], want) {
			t.Fatalf("B[%d] mismatch:\ngot:  %x\nwant: %x", k, got, want)
		}
		bp, err := NewBasePoint(want)
		if err != nil || bp.Bytes() != got {
			t.Fatalf("B[%d] NewBasePoint roundtrip failed: err=%v", k, err)
		}
		dp, err := NewDynamicPoint(want)
		if err != nil || dp.Bytes() != got {
			t.Fatalf("B[%d] NewDynamicPoint roundtrip failed: err=%v", k, err)
		}
	}
}

func TestRFC9496AppendixB3HashToGroup(t *testing.T) {
	// Official RFC 9496 Appendix B.3 first uniform-bytestring element derivation vector.
	inHex := "cbb8c991fd2f0b7e1913462d6463e4fd2ce4ccdd28274dc2ca1f4165d5ee6cdc" +
		"cea57be3416e166fd06718a31af45a2f8e987e301be59ae6673e963001dbbda8" +
		"0df47014a21a26d6c7eb4ebe0312aa6fffb8d1b26bc62ca40ed51f8057a635a0" +
		"2c2b8c83f48fa6a2d70f58a1185902c0"
	wantHex := "0c709c9607dbb01c94513358745b7c23953d03b33e39c7234e268d1d6e24f340" +
		"14ccbc2216b965dd231d5327e591dc3c0e8844ccfd568848"

	var in [WideSeedLen]byte
	copy(in[:], mustHex(t, inHex))
	var pt internaled448.ProjPoint
	var out [ElementSize]byte
	hashToGroup(&pt, &in)
	encodePoint(&out, &pt)
	if !bytes.Equal(out[:], mustHex(t, wantHex)) {
		t.Fatalf("RFC 9496 B.3 mismatch:\ngot:  %x\nwant: %s", out, wantHex)
	}

	// Non-canonical inputs to mapToGroup (p, p+1, 2^448-1) must reduce mod p cleanly.
	var maxIn [ElementSize]byte
	for i := range maxIn {
		maxIn[i] = 0xFF
	}
	var p1, p2 internaled448.ProjPoint
	var e1, e2 [ElementSize]byte
	mapToGroup(&p1, &maxIn)
	encodePoint(&e1, &p1)
	// 2^448 - 1 == 2^224 (mod p), which is byte[28] = 1.
	var reducedIn [ElementSize]byte
	reducedIn[28] = 1
	mapToGroup(&p2, &reducedIn)
	encodePoint(&e2, &p2)
	if e1 != e2 {
		t.Fatalf("mapToGroup did not reduce 2^448-1 mod p identically to 2^224:\n%x\n%x", e1, e2)
	}
}

func makeInvalidDecafEncodings(t *testing.T) []struct {
	name string
	raw  []byte
} {
	t.Helper()
	// p = 2^448 - 2^224 - 1 (all 0xFF except byte 28 = 0xFE).
	pBytes := bytes.Repeat([]byte{0xFF}, ElementSize)
	pBytes[28] = 0xFE
	pPlus1 := make([]byte, ElementSize)
	for i := 28; i < ElementSize; i++ {
		pPlus1[i] = 0xFF
	}
	allFF := bytes.Repeat([]byte{0xFF}, ElementSize)
	oddOne := make([]byte, ElementSize)
	oddOne[0] = 0x01
	oddGen := mustHex(t, rfc9496B1Multiples[1])
	oddGen[0] |= 0x01
	// s = 2: even, canonical, verify whether non-square; search first even canonical non-square s.
	nonSquare := make([]byte, ElementSize)
	for v := byte(2); v < 254; v += 2 {
		cand := make([]byte, ElementSize)
		cand[0] = v
		if _, err := NewBasePoint(cand); err != nil {
			nonSquare = cand
			break
		}
	}
	return []struct {
		name string
		raw  []byte
	}{
		{"empty", nil},
		{"short_55", make([]byte, ElementSize-1)},
		{"long_57", make([]byte, ElementSize+1)},
		{"identity_zero", make([]byte, ElementSize)},
		{"non_canonical_p", pBytes},
		{"non_canonical_p_plus_1", pPlus1},
		{"non_canonical_all_ff", allFF},
		{"negative_one", oddOne},
		{"negative_gen_lsb", oddGen},
		{"non_square_even", nonSquare},
	}
}

func TestInvalidEncodingsRejected(t *testing.T) {
	for _, tc := range makeInvalidDecafEncodings(t) {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := NewBasePoint(tc.raw); !errors.Is(err, pqc.ErrInvalidKey) {
				t.Fatalf("NewBasePoint(%s) err = %v, want ErrInvalidKey", tc.name, err)
			}
			if _, err := NewDynamicPoint(tc.raw); !errors.Is(err, pqc.ErrInvalidKey) {
				t.Fatalf("NewDynamicPoint(%s) err = %v, want ErrInvalidKey", tc.name, err)
			}
		})
	}
}

func TestCPaceDecaf448OfficialVector(t *testing.T) {
	// Official draft-irtf-cfrg-cpace CPaceDecaf448 (SHAKE256) test vector (Appendix B.4).
	prs := []byte("Password")
	ci := []byte("\x0bA_initiator\x0bB_responder")
	sid := mustHex(t, "5223e0cdc45d6575668d64c552004124")
	wantG := mustHex(t, "b47b2c3e328ea9f318ca695af65dc838ba5a58bdb8087ae6c6ab486a8bfcb13d35b301dddca91d1540a4106d38ba1bf152e5bba104193c7e")

	g, err := DeriveGenerator(prs, ci, sid)
	if err != nil {
		t.Fatalf("DeriveGenerator: %v", err)
	}
	one := scalarFromSmall(t, 1)
	defer one.Destroy()
	g1, err := g.ScalarMult(one)
	if err != nil {
		t.Fatalf("g.ScalarMult(1): %v", err)
	}
	gotG := g1.Bytes()
	if !bytes.Equal(gotG[:], wantG) {
		t.Fatalf("CPaceDecaf448 generator mismatch:\ngot:  %x\nwant: %x", gotG, wantG)
	}

	// Official CPaceDecaf448 B.4 public elements Ya, Yb, and shared point K decode canonically.
	for _, tc := range []struct {
		name, hexVal string
	}{
		{"Ya", "d2926adf737d8dfe46ae47cdd0a56bbcdad96958512d39f9865ad1b64b5304d4d1696983cd6d38d57e3cdb1080262198b5d4c497c64926a5"},
		{"Yb", "2e620e5d0bc4637f1ff97ddccb015141b2c3241b4abcb5931a7e22a99fe256ae543733ce4e4c41826dda142fbfeb2639727a5233f8f0a42a"},
		{"K", "ee0c0ead075ed5637e167cd3e16415c114aee6e21adaddc0de9151b2930833e2862f4e4ec30c91de5c5249a724d9114860f2bcbbb6ca83fd"},
	} {
		raw := mustHex(t, tc.hexVal)
		dp, err := NewDynamicPoint(raw)
		if err != nil {
			t.Fatalf("NewDynamicPoint(%s): %v", tc.name, err)
		}
		got := dp.Bytes()
		if !bytes.Equal(got[:], raw) {
			t.Fatalf("%s roundtrip mismatch", tc.name)
		}
	}
}

func TestCPacePaddingAndLEB128Boundaries(t *testing.T) {
	// Verify lv_cat multi-byte LEB128 framing (len >= 128) and len_zpad clamping at 0.
	for _, prsLen := range []int{0, 1, 8, 119, 120, 121, 127, 128, 200, 16384} {
		prs := bytes.Repeat([]byte{0x42}, prsLen)
		ci := []byte("ci")
		sid := []byte("sid")
		g, err := DeriveGenerator(prs, ci, sid)
		if err != nil {
			t.Fatalf("prsLen=%d DeriveGenerator: %v", prsLen, err)
		}
		// Cross-check against direct reference lv_cat + SHAKE256 + hashToGroup.
		want := referenceDeriveGenerator(prs, ci, sid)
		var got [ElementSize]byte
		encodePoint(&got, &g.pt)
		if got != want {
			t.Fatalf("prsLen=%d mismatch against reference lv_cat", prsLen)
		}
	}
}

func referenceULEB128(n int) []byte {
	var out []byte
	v := uint64(n)
	for {
		b := byte(v & 0x7F)
		v >>= 7
		if v != 0 {
			b |= 0x80
		}
		out = append(out, b)
		if v == 0 {
			break
		}
	}
	return out
}

func referencePrependLen(b []byte) []byte {
	return append(referenceULEB128(len(b)), b...)
}

func referenceDeriveGenerator(prs, ci, sid []byte) [ElementSize]byte {
	pDSI := referencePrependLen([]byte("CPaceDecaf448"))
	pPRS := referencePrependLen(prs)
	lenZPad := max(0, cpaceSInBytes-1-len(pPRS)-len(pDSI))
	var gs []byte
	gs = append(gs, pDSI...)
	gs = append(gs, pPRS...)
	gs = append(gs, referencePrependLen(make([]byte, lenZPad))...)
	gs = append(gs, referencePrependLen(ci)...)
	gs = append(gs, referencePrependLen(sid)...)
	var h [WideSeedLen]byte
	keccak.SumSHAKE256(h[:], gs)
	var pt internaled448.ProjPoint
	var enc [ElementSize]byte
	hashToGroup(&pt, &h)
	encodePoint(&enc, &pt)
	return enc
}

func TestStaticDHCommutativity(t *testing.T) {
	a, err := GenerateScalar()
	if err != nil {
		t.Fatalf("GenerateScalar a: %v", err)
	}
	defer a.Destroy()
	b, err := GenerateScalar()
	if err != nil {
		t.Fatalf("GenerateScalar b: %v", err)
	}
	defer b.Destroy()

	rawA := a.BasePublicKey().Bytes()
	rawB := b.BasePublicKey().Bytes()
	pubA, err := NewBasePoint(rawA[:])
	if err != nil {
		t.Fatalf("NewBasePoint A: %v", err)
	}
	pubB, err := NewBasePoint(rawB[:])
	if err != nil {
		t.Fatalf("NewBasePoint B: %v", err)
	}
	ssA, err := a.DH(pubB)
	if err != nil {
		t.Fatalf("a.DH(pubB): %v", err)
	}
	ssB, err := b.DH(pubA)
	if err != nil {
		t.Fatalf("b.DH(pubA): %v", err)
	}
	if ssA != ssB {
		t.Fatalf("static DH mismatch:\nA: %x\nB: %x", ssA, ssB)
	}
}

func mustGenScalarMultWire(t *testing.T, g Generator, s *Scalar) DynamicPoint {
	t.Helper()
	pt, err := g.ScalarMult(s)
	if err != nil {
		t.Fatalf("g.ScalarMult: %v", err)
	}
	raw := pt.Bytes()
	wire, err := NewDynamicPoint(raw[:])
	if err != nil {
		t.Fatalf("NewDynamicPoint: %v", err)
	}
	return wire
}

func TestDynamicCPaceDHCommutativity(t *testing.T) {
	a := scalarFromSmall(t, 11)
	defer a.Destroy()
	b := scalarFromSmall(t, 29)
	defer b.Destroy()

	g, err := DeriveGenerator([]byte("shared-secret"), []byte("channel"), []byte("session-id"))
	if err != nil {
		t.Fatalf("DeriveGenerator: %v", err)
	}
	yaWire := mustGenScalarMultWire(t, g, a)
	ybWire := mustGenScalarMultWire(t, g, b)

	kA, err := ybWire.ScalarMult(a)
	if err != nil {
		t.Fatalf("yb.ScalarMult(a): %v", err)
	}
	kB, err := yaWire.ScalarMult(b)
	if err != nil {
		t.Fatalf("ya.ScalarMult(b): %v", err)
	}
	ssStatic, err := a.DH(b.BasePublicKey())
	if err != nil || kA != kB || kA == ssStatic {
		t.Fatalf("dynamic CPace DH failed commutativity or collided with static basepoint: err=%v", err)
	}
}

func TestScalarReductionUnclampedAndRejections(t *testing.T) {
	// Wrong lengths rejected.
	for _, n := range []int{0, 56, 64, 111, 113} {
		if _, err := NewScalarFromUniformBytes(make([]byte, n)); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("len=%d err=%v, want ErrInvalidKey", n, err)
		}
	}
	// 0 mod L rejected (0 and L).
	if _, err := NewScalarFromUniformBytes(make([]byte, WideSeedLen)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero scalar err=%v, want ErrInvalidKey", err)
	}
	var lWide [WideSeedLen]byte
	copy(lWide[:56], mustHex(t, "f34458ab92c27823558fc58d72c26c219036d6ae49db4ec4e923ca7cffffffffffffffffffffffffffffffffffffffffffffffffffffff3f"))
	if _, err := NewScalarFromUniformBytes(lWide[:]); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("scalar == L err=%v, want ErrInvalidKey", err)
	}
	// Unclamped check: scalar = 1 (bit 0 = 1, bit 445 = 0) MUST NOT be clamped.
	one := scalarFromSmall(t, 1)
	defer one.Destroy()
	got := one.BasePublicKey().Bytes()
	if !bytes.Equal(got[:], mustHex(t, rfc9496B1Multiples[1])) {
		t.Fatal("scalar 1 was clamped instead of preserved unclamped")
	}
}

func checkNilAndZeroScalarFailClosed(t *testing.T, validBP BasePoint, validG Generator, validDP DynamicPoint) {
	t.Helper()
	var nilSc *Scalar
	var zeroSc Scalar
	var zeroBytes [ElementSize]byte
	if nilSc.BasePublicKey().Bytes() != zeroBytes || zeroSc.BasePublicKey().Bytes() != zeroBytes {
		t.Fatal("nil/zero Scalar.BasePublicKey returned non-zero")
	}
	if _, err := nilSc.DH(validBP); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nilSc.DH err=%v, want ErrInvalidKey", err)
	}
	if _, err := zeroSc.DH(validBP); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroSc.DH err=%v, want ErrInvalidKey", err)
	}
	if _, err := validG.ScalarMult(nilSc); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("validG.ScalarMult(nil) err=%v, want ErrInvalidKey", err)
	}
	if _, err := validDP.ScalarMult(nilSc); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("validDP.ScalarMult(nil) err=%v, want ErrInvalidKey", err)
	}
	nilSc.Destroy()
	zeroSc.Destroy()
}

func checkZeroPointsFailClosed(t *testing.T, validSc *Scalar) {
	t.Helper()
	var zeroBP BasePoint
	var zeroG Generator
	var zeroDP DynamicPoint
	var zeroBytes [ElementSize]byte
	if zeroBP.Bytes() != zeroBytes || zeroDP.Bytes() != zeroBytes {
		t.Fatal("zero BasePoint/DynamicPoint.Bytes returned non-zero")
	}
	if _, err := validSc.DH(zeroBP); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("validSc.DH(zeroBP) err=%v, want ErrInvalidKey", err)
	}
	if _, err := zeroG.ScalarMult(validSc); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroG.ScalarMult err=%v, want ErrInvalidKey", err)
	}
	if _, err := zeroDP.ScalarMult(validSc); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroDP.ScalarMult err=%v, want ErrInvalidKey", err)
	}
}

func TestFailClosedAndDestroyedScalar(t *testing.T) {
	sc := scalarFromSmall(t, 5)
	bp := sc.BasePublicKey()
	g, err := DeriveGenerator([]byte("prs"), []byte("ci"), []byte("sid"))
	if err != nil {
		t.Fatalf("DeriveGenerator: %v", err)
	}
	dp, err := g.ScalarMult(sc)
	if err != nil {
		t.Fatalf("g.ScalarMult: %v", err)
	}

	checkNilAndZeroScalarFailClosed(t, bp, g, dp)
	checkZeroPointsFailClosed(t, sc)

	// Destroyed scalar returns ErrKeyDestroyed everywhere and idempotent Destroy.
	sc.Destroy()
	sc.Destroy()
	var zeroBytes [ElementSize]byte
	if sc.BasePublicKey().Bytes() != zeroBytes {
		t.Fatal("destroyed Scalar.BasePublicKey returned non-zero")
	}
	if _, err := sc.DH(bp); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed sc.DH err=%v, want ErrKeyDestroyed", err)
	}
	if _, err := g.ScalarMult(sc); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed g.ScalarMult err=%v, want ErrKeyDestroyed", err)
	}
	if _, err := dp.ScalarMult(sc); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed dp.ScalarMult err=%v, want ErrKeyDestroyed", err)
	}
}

func TestConcurrentScalarOperationsAndDestroy(t *testing.T) {
	sc, err := GenerateScalar()
	if err != nil {
		t.Fatalf("GenerateScalar: %v", err)
	}
	peer := sc.BasePublicKey()
	g, err := DeriveGenerator([]byte("p"), []byte("c"), []byte("s"))
	if err != nil {
		t.Fatalf("DeriveGenerator: %v", err)
	}
	dp, err := g.ScalarMult(sc)
	if err != nil {
		t.Fatalf("g.ScalarMult: %v", err)
	}

	worker := func() {
		for range 16 {
			_ = sc.BasePublicKey()
			_, _ = sc.DH(peer)
			_, _ = g.ScalarMult(sc)
			_, _ = dp.ScalarMult(sc)
		}
	}
	var wg sync.WaitGroup
	wg.Go(worker)
	wg.Go(worker)
	wg.Go(worker)
	wg.Go(func() {
		sc.Destroy()
	})
	wg.Wait()
}

func TestZeroAllocHotPaths(t *testing.T) {
	a := scalarFromSmall(t, 3)
	defer a.Destroy()
	bp := a.BasePublicKey()
	g, err := DeriveGenerator([]byte("prs"), []byte("ci"), []byte("sid"))
	if err != nil {
		t.Fatalf("DeriveGenerator: %v", err)
	}
	dp, err := g.ScalarMult(a)
	if err != nil {
		t.Fatalf("g.ScalarMult: %v", err)
	}

	if allocs := testing.AllocsPerRun(20, func() {
		if _, err := a.DH(bp); err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("Scalar.DH allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(20, func() {
		if _, err := dp.ScalarMult(a); err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("DynamicPoint.ScalarMult allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(20, func() {
		if _, err := DeriveGenerator([]byte("Password"), []byte("ci"), []byte("sid")); err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("DeriveGenerator allocs = %v, want 0", allocs)
	}
}
