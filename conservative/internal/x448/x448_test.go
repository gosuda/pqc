package x448

import (
	"bytes"
	"encoding/hex"
	"testing"

	"gosuda.org/pqc/conservative/internal/subtleext"
)

func mustHex56(t *testing.T, s string) [Size]byte {
	t.Helper()
	b, err := hex.DecodeString(s)
	if err != nil || len(b) != Size {
		t.Fatalf("bad 56-byte hex: err=%v len=%d", err, len(b))
	}
	var out [Size]byte
	copy(out[:], b)
	return out
}

func TestRFC7748Section52And62Vectors(t *testing.T) {
	checkRFC7748Section52(t)
	checkRFC7748Section62AndIterated(t)
}

func checkRFC7748Section52(t *testing.T) {
	t.Helper()
	sk1 := mustHex56(t, "3d262fddf9ec8e88495266fea19a34d28882acef045104d0d1aae121700a779c984c24f8cdd78fbff44943eba368f54b29259a4f1c600ad3")
	u1 := mustHex56(t, "06fce640fa3487bfda5f6cf2d5263f8aad88334cbd07437f020f08f9814dc031ddbdc38c19c6da2583fa5429db94ada18aa7a7fb4ef8a086")
	want1 := mustHex56(t, "ce3e4ff95a60dc6697da1db1d85e6afbdf79b50a2412d7546d5f239fe14fbaadeb445fc66a01b0779d98223961111e21766282f73dd96b6f")
	var got1 [Size]byte
	ScalarMult(&got1, &sk1, &u1)
	if got1 != want1 {
		t.Fatalf("RFC 7748 vector 1 mismatch:\ngot:  %x\nwant: %x", got1, want1)
	}

	sk2 := mustHex56(t, "203d494428b8399352665ddca42f9de8fef600908e0d461cb021f8c538345dd77c3e4806e25f46d3315c44e0a5b4371282dd2c8d5be3095f")
	u2 := mustHex56(t, "0fbcc2f993cd56d3305b0b7d9e55d4c1a8fb5dbb52f8e9a1e9b6201b165d015894e56c4d3570bee52fe205e28a78b91cdfbde71ce8d157db")
	want2 := mustHex56(t, "884a02576239ff7a2f2f63b2db6a9ff37047ac13568e1e30fe63c4a7ad1b3ee3a5700df34321d62077e63633c575c1c954514e99da7c179d")
	var got2 [Size]byte
	ScalarMult(&got2, &sk2, &u2)
	if got2 != want2 {
		t.Fatalf("RFC 7748 vector 2 mismatch:\ngot:  %x\nwant: %x", got2, want2)
	}
}

func checkRFC7748Section62AndIterated(t *testing.T) {
	t.Helper()
	aliceSK := mustHex56(t, "9a8f4925d1519f5775cf46b04b5800d4ee9ee8bae8bc5565d498c28dd9c9baf574a9419744897391006382a6f127ab1d9ac2d8c0a598726b")
	alicePKWant := mustHex56(t, "9b08f7cc31b7e3e67d22d5aea121074a273bd2b83de09c63faa73d2c22c5d9bbc836647241d953d40c5b12da88120d53177f80e532c41fa0")
	bobSK := mustHex56(t, "1c306a7ac2a0e2e0990b294470cba339e6453772b075811d8fad0d1d6927c120bb5ee8972b0d3e21374c9c921b09d1b0366f10b65173992d")
	bobPKWant := mustHex56(t, "3eb7a829b0cd20f5bcfc0b599b6feccf6da4627107bdb0d4f345b43027d8b972fc3e34fb4232a13ca706dcb57aec3dae07bdc1c67bf33609")
	ssWant := mustHex56(t, "07fff4181ac6cc95ec1c16a94a0f74d12da232ce40a77552281d282bb60c0b56fd2464c335543936521c24403085d59a449a5037514a879d")

	var alicePK, bobPK, ssA, ssB [Size]byte
	ScalarBaseMult(&alicePK, &aliceSK)
	ScalarBaseMult(&bobPK, &bobSK)
	if alicePK != alicePKWant || bobPK != bobPKWant {
		t.Fatalf("RFC 7748 Section 6.2 PK mismatch")
	}
	ScalarMult(&ssA, &aliceSK, &bobPK)
	ScalarMult(&ssB, &bobSK, &alicePK)
	if ssA != ssWant || ssB != ssWant {
		t.Fatalf("RFC 7748 Section 6.2 DH mismatch:\nssA:  %x\nssB:  %x\nwant: %x", ssA, ssB, ssWant)
	}

	k := basePoint
	u := basePoint
	var next [Size]byte
	ScalarMult(&next, &k, &u)
	wantIter1 := mustHex56(t, "3f482c8a9f19b01e6c46ee9711d9dc14fd4bf67af30765c2ae2b846a4d23a8cd0db897086239492caf350b51f833868b9bc2b3bca9cf4113")
	if next != wantIter1 {
		t.Fatalf("RFC 7748 iter 1 mismatch:\ngot:  %x\nwant: %x", next, wantIter1)
	}
	u = k
	k = next
	for range 999 {
		ScalarMult(&next, &k, &u)
		u = k
		k = next
	}
	wantIter1000 := mustHex56(t, "aa3b4749d55b9daf1e5b00288826c467274ce3ebbdd5c17b975e09d4af6c67cf10d087202db88286e2b79fceea3ec353ef54faa26e219f38")
	if k != wantIter1000 {
		t.Fatalf("RFC 7748 iter 1000 mismatch:\ngot:  %x\nwant: %x", k, wantIter1000)
	}
}

func TestOpenSSLX448CrossCheck(t *testing.T) {
	privA := mustHex56(t, "3cb81762ceccfa1152de4e4a1eeadf1e4d4a9b7bc292f7a628138c329035ae29c3bf40fb48f6f11facbf5cc65282b8c5b71ab6ea0713dac6")
	pubAWant := mustHex56(t, "a8e1c5ebd7277f0cd7eff154192040e869baf1c8acb6550cd15c6c85ef0dec6aa47147946d43e71d5d1ea2d9b861d7d87241be7731e1bbc4")
	privB := mustHex56(t, "d4d03bca0f22381277aa26a4bff125ff9c104a37185a0f019ea21c48f94a92fc7385127081f7a0cb803898a4e7294630d18caadba9e0ebe8")
	pubBWant := mustHex56(t, "098caa2881ba7f32332fe758343b9cab36dce77d1b5de43a58682ff240d464b3d275cfc218ed908c4ba89f5153349590ba864afed8aa0609")
	ssWant := mustHex56(t, "c314a7d4a0e4f30ce06272b2e64dc9c71783bddc06dbf3f190f0e53cac78ac0c1f25cba28b223f4bce9eaa4904aad83ad3948b0c75cb48b2")

	var pubA, pubB, ss [Size]byte
	ScalarBaseMult(&pubA, &privA)
	ScalarBaseMult(&pubB, &privB)
	if pubA != pubAWant || pubB != pubBWant {
		t.Fatalf("OpenSSL X448 pubkey mismatch:\npubA=%x\npubB=%x", pubA, pubB)
	}
	ScalarMult(&ss, &privA, &pubB)
	if ss != ssWant {
		t.Fatalf("OpenSSL X448 shared secret mismatch:\ngot:  %x\nwant: %x", ss, ssWant)
	}
}

func TestLowOrderAndImplicitReject(t *testing.T) {
	// Wycheproof / RFC 7748 low-order X448 points: 0, 1, p-1, p, p+1.
	lowOrder := [][Size]byte{
		{},
		{1},
		// p - 1 = 0xfe, 0xff*27, 0xfe, 0xff*27
		mustHex56(t, "fefffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff"),
		// p
		mustHex56(t, "fffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff"),
		// p + 1
		mustHex56(t, "00000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff"),
	}
	var sk [Size]byte
	sk[0] = 0x42
	sk[55] = 0x99
	var z [32]byte
	z[0] = 0xAA

	for idx, pt := range lowOrder {
		var raw [Size]byte
		ScalarMult(&raw, &sk, &pt)
		if subtleext.IsZero56(&raw) != 1 {
			t.Fatalf("low-order point %d produced non-zero shared secret %x", idx, raw)
		}
		var out [Size]byte
		ScalarMultImplicitReject(&out, &sk, &pt, RejectContext{Label: "test-label", Z: &z})
		if subtleext.IsZero56(&out) == 1 {
			t.Fatalf("low-order point %d implicit reject returned all zeros", idx)
		}
		// Distinct z must yield distinct rejection secret.
		z2 := z
		z2[0] ^= 1
		var out2 [Size]byte
		ScalarMultImplicitReject(&out2, &sk, &pt, RejectContext{Label: "test-label", Z: &z2})
		if bytes.Equal(out[:], out2[:]) {
			t.Fatalf("low-order point %d implicit reject ignored z", idx)
		}
	}

	// Normal point must match ScalarMult exactly and NOT depend on z.
	var normalPK, rawNormal, imp1, imp2 [Size]byte
	var otherSK [Size]byte
	otherSK[1] = 0x77
	ScalarBaseMult(&normalPK, &otherSK)
	ScalarMult(&rawNormal, &sk, &normalPK)
	ScalarMultImplicitReject(&imp1, &sk, &normalPK, RejectContext{Label: "test-label", Z: &z})
	z2 := z
	z2[0] ^= 1
	ScalarMultImplicitReject(&imp2, &sk, &normalPK, RejectContext{Label: "test-label", Z: &z2})
	if imp1 != rawNormal || imp2 != rawNormal {
		t.Fatal("implicit reject altered normal X448 shared secret")
	}

	// 0 allocs/op check.
	allocs := testing.AllocsPerRun(20, func() {
		ScalarMultImplicitReject(&imp1, &sk, &normalPK, RejectContext{Label: "test-label", Z: &z})
	})
	if allocs != 0 {
		t.Fatalf("expected 0 allocs/op in ScalarMultImplicitReject, got %v", allocs)
	}
}
