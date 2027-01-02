package circlinterop_test

import (
	"bytes"
	"crypto/sha3"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"testing"

	circlx448 "github.com/cloudflare/circl/dh/x448"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/x448"
)

func mustX448Raw(t *testing.T, pk *x448.PublicKey) []byte {
	t.Helper()
	raw, err := pk.ExportRaw()
	mustOK(t, err, "X448 ExportRaw")
	return raw
}

func deterministicBytes(label string, index uint64, size int) []byte {
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(label))
	var idx [8]byte
	binary.BigEndian.PutUint64(idx[:], index)
	_, _ = xof.Write(idx[:])
	out := make([]byte, size)
	_, _ = xof.Read(out)
	return out
}

func mustOK(t *testing.T, err error, msg string) {
	t.Helper()
	if err != nil {
		t.Fatalf("%s: %v", msg, err)
	}
}

func mustHex56(t *testing.T, s string) []byte {
	t.Helper()
	b, err := hex.DecodeString(s)
	if err != nil || len(b) != x448.PublicKeySize {
		t.Fatalf("invalid 56-byte hex: err=%v len=%d", err, len(b))
	}
	return b
}

func assertX448KeyGenParity(t *testing.T, label string, seed []byte) {
	t.Helper()
	sk, err := x448.ImportSeed(seed)
	mustOK(t, err, label+" pqc ImportSeed")
	defer sk.Destroy()

	var cPriv, cPub circlx448.Key
	copy(cPriv[:], seed)
	circlx448.KeyGen(&cPub, &cPriv)

	if !bytes.Equal(mustX448Raw(t, sk.PublicKey()), cPub[:]) {
		t.Fatalf("%s: public key mismatch\npqc:   %x\ncircl: %x", label, mustX448Raw(t, sk.PublicKey()), cPub[:])
	}
}

func TestX448KeyGenParity(t *testing.T) {
	t.Parallel()

	for i := range uint64(64) {
		seed := deterministicBytes("x448-keygen", i, x448.SeedSize)
		assertX448KeyGenParity(t, "seed", seed)
	}

	edgeSeeds := [][]byte{
		bytes.Repeat([]byte{0x00}, x448.SeedSize),
		bytes.Repeat([]byte{0xFF}, x448.SeedSize),
		bytes.Repeat([]byte{0x55}, x448.SeedSize),
		bytes.Repeat([]byte{0xAA}, x448.SeedSize),
	}
	for _, seed := range edgeSeeds {
		assertX448KeyGenParity(t, "edge", seed)
	}
}

func verifyX448Vector(t *testing.T, scalarHex, pointHex, wantHex string) {
	t.Helper()
	scalar := mustHex56(t, scalarHex)
	point := mustHex56(t, pointHex)
	want := mustHex56(t, wantHex)

	sk, err := x448.ImportSeed(scalar)
	mustOK(t, err, "pqc ImportSeed")
	defer sk.Destroy()

	pk, err := x448.ImportPublicKey(point)
	mustOK(t, err, "pqc ImportPublicKey")

	gotPQC, err := sk.ECDH(pk)
	mustOK(t, err, "pqc ECDH")

	var cPriv, cPub, cShared circlx448.Key
	copy(cPriv[:], scalar)
	copy(cPub[:], point)
	if !circlx448.Shared(&cShared, &cPriv, &cPub) {
		t.Fatal("circl Shared returned false")
	}

	if !bytes.Equal(gotPQC, want) || !bytes.Equal(cShared[:], want) {
		t.Fatalf("RFC 7748 vector mismatch\npqc:   %x\ncircl: %x\nwant:  %x", gotPQC, cShared[:], want)
	}
}

func TestX448RFC7748VectorsParity(t *testing.T) {
	t.Parallel()

	verifyX448Vector(
		t,
		"3d262fddf9ec8e88495266fea19a34d28882acef045104d0d1aae121700a779c984c24f8cdd78fbff44943eba368f54b29259a4f1c600ad3",
		"06fce640fa3487bfda5f6cf2d5263f8aad88334cbd07437f020f08f9814dc031ddbdc38c19c6da2583fa5429db94ada18aa7a7fb4ef8a086",
		"ce3e4ff95a60dc6697da1db1d85e6afbdf79b50a2412d7546d5f239fe14fbaadeb445fc66a01b0779d98223961111e21766282f73dd96b6f",
	)
	verifyX448Vector(
		t,
		"203d494428b8399352665ddca42f9de8fef600908e0d461cb021f8c538345dd77c3e4806e25f46d3315c44e0a5b4371282dd2c8d5be3095f",
		"0fbcc2f993cd56d3305b0b7d9e55d4c1a8fb5dbb52f8e9a1e9b6201b165d015894e56c4d3570bee52fe205e28a78b91cdfbde71ce8d157db",
		"884a02576239ff7a2f2f63b2db6a9ff37047ac13568e1e30fe63c4a7ad1b3ee3a5700df34321d62077e63633c575c1c954514e99da7c179d",
	)

	verifyX448RFC7748Exchange(t)
}

func circlX448Shared(t *testing.T, priv, pub []byte) []byte {
	t.Helper()
	var cPriv, cPub, cSS circlx448.Key
	copy(cPriv[:], priv)
	copy(cPub[:], pub)
	if !circlx448.Shared(&cSS, &cPriv, &cPub) {
		t.Fatal("circl x448.Shared returned false")
	}
	return cSS[:]
}

func verifyX448RFC7748Exchange(t *testing.T) {
	t.Helper()
	aliceSeed := mustHex56(t, "9a8f4925d1519f5775cf46b04b5800d4ee9ee8bae8bc5565d498c28dd9c9baf574a9419744897391006382a6f127ab1d9ac2d8c0a598726b")
	bobSeed := mustHex56(t, "1c306a7ac2a0e2e0990b294470cba339e6453772b075811d8fad0d1d6927c120bb5ee8972b0d3e21374c9c921b09d1b0366f10b65173992d")
	wantAlicePK := mustHex56(t, "9b08f7cc31b7e3e67d22d5aea121074a273bd2b83de09c63faa73d2c22c5d9bbc836647241d953d40c5b12da88120d53177f80e532c41fa0")
	wantBobPK := mustHex56(t, "3eb7a829b0cd20f5bcfc0b599b6feccf6da4627107bdb0d4f345b43027d8b972fc3e34fb4232a13ca706dcb57aec3dae07bdc1c67bf33609")
	wantSS := mustHex56(t, "07fff4181ac6cc95ec1c16a94a0f74d12da232ce40a77552281d282bb60c0b56fd2464c335543936521c24403085d59a449a5037514a879d")

	assertX448KeyGenParity(t, "rfc7748-alice", aliceSeed)
	assertX448KeyGenParity(t, "rfc7748-bob", bobSeed)

	aliceSK, err := x448.ImportSeed(aliceSeed)
	mustOK(t, err, "alice ImportSeed")
	defer aliceSK.Destroy()
	bobSK, err := x448.ImportSeed(bobSeed)
	mustOK(t, err, "bob ImportSeed")
	defer bobSK.Destroy()

	alicePK := mustX448Raw(t, aliceSK.PublicKey())
	bobPK := mustX448Raw(t, bobSK.PublicKey())
	if !bytes.Equal(alicePK, wantAlicePK) || !bytes.Equal(bobPK, wantBobPK) {
		t.Fatal("RFC 7748 Alice/Bob public key mismatch")
	}

	ssPQC, err := aliceSK.ECDH(bobSK.PublicKey())
	mustOK(t, err, "pqc Alice->Bob ECDH")
	ssCirclA := circlX448Shared(t, aliceSeed, bobPK)
	ssCirclB := circlX448Shared(t, bobSeed, alicePK)
	if !bytes.Equal(ssPQC, wantSS) || !bytes.Equal(ssCirclA, wantSS) || !bytes.Equal(ssCirclB, wantSS) {
		t.Fatal("RFC 7748 shared secret mismatch")
	}
}

func makeX448DualParty(t *testing.T, seed []byte) (*x448.PrivateKey, *x448.PublicKey) {
	t.Helper()
	pqcSK, err := x448.ImportSeed(seed)
	mustOK(t, err, "pqc ImportSeed")

	var cPriv, cPub circlx448.Key
	copy(cPriv[:], seed)
	circlx448.KeyGen(&cPub, &cPriv)

	pqcPKFromCircl, err := x448.ImportPublicKey(cPub[:])
	mustOK(t, err, "pqc ImportPublicKey from circl")
	return pqcSK, pqcPKFromCircl
}

func verifyX448PairECDH(t *testing.T, idx uint64) {
	t.Helper()
	seedA := deterministicBytes("x448-ecdh-a", idx, x448.SeedSize)
	seedB := deterministicBytes("x448-ecdh-b", idx, x448.SeedSize)

	pqcSKA, circlPKA := makeX448DualParty(t, seedA)
	defer pqcSKA.Destroy()
	pqcSKB, circlPKB := makeX448DualParty(t, seedB)
	defer pqcSKB.Destroy()

	ssPqcACirclB, err := pqcSKA.ECDH(circlPKB)
	mustOK(t, err, "pqc skA+circl pkB")
	ssPqcBCirclA, err := pqcSKB.ECDH(circlPKA)
	mustOK(t, err, "pqc skB+circl pkA")
	ssCirclBPqcA := circlX448Shared(t, seedB, mustX448Raw(t, pqcSKA.PublicKey()))
	ssCirclAPqcB := circlX448Shared(t, seedA, mustX448Raw(t, pqcSKB.PublicKey()))

	if !bytes.Equal(ssPqcACirclB, ssCirclBPqcA) ||
		!bytes.Equal(ssPqcACirclB, ssPqcBCirclA) ||
		!bytes.Equal(ssPqcACirclB, ssCirclAPqcB) {
		t.Fatalf("pair %d bidirectional ECDH mismatch", idx)
	}
}

func TestX448BidirectionalECDH(t *testing.T) {
	t.Parallel()
	for i := range uint64(64) {
		verifyX448PairECDH(t, i)
	}
}

func TestX448LowOrderRejectionParity(t *testing.T) {
	t.Parallel()

	seed := deterministicBytes("x448-loworder-sk", 0, x448.SeedSize)
	sk, err := x448.ImportSeed(seed)
	mustOK(t, err, "pqc ImportSeed")
	defer sk.Destroy()

	var cPriv circlx448.Key
	copy(cPriv[:], seed)

	lowOrderHexes := []struct {
		name string
		hex  string
	}{
		{"zero", "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"},
		{"one", "0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"},
		{"p-minus-1", "fefffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff"},
		{"p", "fffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff"},
		{"p-plus-1", "00000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff"},
	}

	for _, tc := range lowOrderHexes {
		raw := mustHex56(t, tc.hex)
		pk, err := x448.ImportPublicKey(raw)
		mustOK(t, err, tc.name+" pqc ImportPublicKey")
		if _, err := sk.ECDH(pk); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("%s: pqc ECDH err = %v, want ErrInvalidKey", tc.name, err)
		}

		var cPub, cSS circlx448.Key
		copy(cPub[:], raw)
		if circlx448.Shared(&cSS, &cPriv, &cPub) {
			t.Fatalf("%s: circl Shared unexpectedly accepted low-order point", tc.name)
		}
	}
}

func TestX448NonCanonicalAndEdgeScalarParity(t *testing.T) {
	t.Parallel()

	// Non-canonical u = 5 + p (mod 2^448) reduces to basepoint u = 5 (non-low-order).
	// p = 2^448 - 2^224 - 1, so p + 5 = 4 + (2^224 - 1)*2^224.
	uFivePlusP := mustHex56(t,
		"04000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff")
	pkNonCanon, err := x448.ImportPublicKey(uFivePlusP)
	mustOK(t, err, "ImportPublicKey(5+p)")

	for i := range uint64(8) {
		seed := deterministicBytes("x448-noncanon-5p", i, x448.SeedSize)
		sk, err := x448.ImportSeed(seed)
		mustOK(t, err, "ImportSeed")
		ssPQC, err := sk.ECDH(pkNonCanon)
		mustOK(t, err, "pqc ECDH(5+p)")
		ssCircl := circlX448Shared(t, seed, uFivePlusP)
		if !bytes.Equal(ssPQC, ssCircl) || !bytes.Equal(ssPQC, mustX448Raw(t, sk.PublicKey())) {
			sk.Destroy()
			t.Fatalf("seed %d: u=5+p parity mismatch", i)
		}
		sk.Destroy()
	}

	// Edge scalar k = 4*L (already clamped: divisible by 4 and bit 447 set).
	// KeyGen must match CIRCL (all-zero output) and ECDH against a valid peer must reject.
	fourL := mustHex56(t,
		"cc1361ad4a0ae38d543d1637ca09b38540da58bb266d3b11a78f28f3fdffffffffffffffffffffffffffffffffffffffffffffffffffffff")
	assertX448KeyGenParity(t, "edge-4L", fourL)

	sk4L, err := x448.ImportSeed(fourL)
	mustOK(t, err, "ImportSeed(4L)")
	defer sk4L.Destroy()

	peerSeed := deterministicBytes("x448-4l-peer", 0, x448.SeedSize)
	peerSK, err := x448.ImportSeed(peerSeed)
	mustOK(t, err, "peer ImportSeed")
	defer peerSK.Destroy()

	if _, err := sk4L.ECDH(peerSK.PublicKey()); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("k=4L ECDH err = %v, want ErrInvalidKey", err)
	}
	// CIRCL's Shared only checks the peer public key for low-order points (not the all-zero output),
	// so verify raw ladder parity (all-zero shared secret) while pqc rejects all-zero output per RFC 7748.
	var cPriv4L, cPeerPK, cSS, zeroKey circlx448.Key
	copy(cPriv4L[:], fourL)
	copy(cPeerPK[:], mustX448Raw(t, peerSK.PublicKey()))
	_ = circlx448.Shared(&cSS, &cPriv4L, &cPeerPK)
	if cSS != zeroKey {
		t.Fatalf("circl Shared(k=4L, validPeer) = %x, want all-zero output", cSS[:])
	}
}
