package sdith

import "testing"

func TestSDitHBarrettRecipTableAllValid(t *testing.T) {
	if sdithValidBarrettRecip(0, sdithBarrettRecip24[0]) {
		t.Fatal("sdithValidBarrettRecip(0, ...) = true, want false")
	}
	if sdithValidBarrettRecip(sdithMaxBlockLen+1, 1) {
		t.Fatal("sdithValidBarrettRecip(241, 1) = true, want false")
	}
	for m := uint16(1); m <= sdithMaxBlockLen; m++ {
		recip := sdithBarrettRecip24[m]
		if !sdithValidBarrettRecip(m, recip) {
			t.Fatalf("sdithValidBarrettRecip(%d, %d) = false, want true", m, recip)
		}
		if recip > 0 && sdithValidBarrettRecip(m, recip-1) {
			t.Fatalf("sdithValidBarrettRecip(%d, %d) = true for under-estimated recip", m, recip-1)
		}
		if sdithValidBarrettRecip(m, recip+1) {
			t.Fatalf("sdithValidBarrettRecip(%d, %d) = true for over-estimated recip", m, recip+1)
		}
	}
}

func TestSDitHBarrettModU16Exhaustive(t *testing.T) {
	for m := uint16(1); m <= sdithMaxBlockLen; m++ {
		if !sdithValidBarrettRecip(m, sdithBarrettRecip24[m]) {
			t.Fatalf("sdithValidBarrettRecip(%d, %d) = false", m, sdithBarrettRecip24[m])
		}
		for x := range 65536 {
			got := barrettModU16(uint16(x), m)
			want := x % int(m)
			if got != want {
				t.Fatalf("barrettModU16(%d, %d) = %d, want %d", x, m, got, want)
			}
		}
	}
}

func TestSDitHCTSwapPerm(t *testing.T) {
	const bLen = 115
	perm := make([]byte, bLen)
	if !sdithInitPermIdentity(perm, bLen) {
		t.Fatal("sdithInitPermIdentity failed")
	}
	ctSwapPerm(perm, 0, 0)
	if perm[0] != 0 {
		t.Fatalf("self-swap corrupted perm[0]=%d", perm[0])
	}
	ctSwapPerm(perm, 0, bLen-1)
	if perm[0] != bLen-1 || perm[bLen-1] != 0 {
		t.Fatalf("endpoint swap got (%d, %d)", perm[0], perm[bLen-1])
	}
	ctSwapPerm(perm, 17, 93)
	if perm[17] != 93 || perm[93] != 17 {
		t.Fatalf("mid swap got (%d, %d)", perm[17], perm[93])
	}
}

func TestSDitHCTScatterByte(t *testing.T) {
	const bLen = 115
	dst := make([]byte, bLen)
	want := make([]byte, bLen)
	ctScatterByte(dst, 0, 0xA5)
	ctScatterByte(dst, bLen-1, 0x5A)
	ctScatterByte(dst, 42, 0x7E)
	want[0], want[bLen-1], want[42] = 0xA5, 0x5A, 0x7E
	for i := range bLen {
		if dst[i] != want[i] {
			t.Fatalf("dst[%d]=%x want %x", i, dst[i], want[i])
		}
	}
}

func TestSDitHCoreVerifiedLayout(t *testing.T) {
	for _, p := range []Parameters{SDitHL1GF256(), SDitHL3GF256(), SDitHL5GF256()} {
		spec, ok := sdithParamSpecForID(p.id)
		if !ok {
			t.Fatalf("sdithParamSpecForID(%d) failed", p.id)
		}
		lay, ok := sdithComputeLayout(spec)
		if !ok || int(lay.sigSize) != p.voleCfg().ProofSize() {
			t.Fatalf("%s layout failed: ok=%v sigSize=%d", p, ok, lay.sigSize)
		}
		if !sdithValidateKeySigLens(spec, p.PublicKeySize(), p.PrivateKeySize(), p.SignatureSize()) {
			t.Fatalf("%s key/sig len validation failed", p)
		}
		cov, ok := sdithVerifyBlockCoverage(spec)
		if !ok || cov != p.n {
			t.Fatalf("%s coverage=%d ok=%v want %d", p, cov, ok, p.n)
		}
	}
}

func TestSDitHCoreVerifiedRejectsInvalid(t *testing.T) {
	if _, ok := sdithParamSpecForID(0); ok {
		t.Fatal("id=0 should fail")
	}
	if _, ok := sdithParamSpecForID(4); ok {
		t.Fatal("id=4 should fail")
	}
	if _, ok := sdithEvalPoint(240, 240); ok {
		t.Fatal("pos == blockLen should fail")
	}
	if sdithInitPermIdentity(make([]byte, 5), 6) {
		t.Fatal("mismatched perm len should fail")
	}
}
