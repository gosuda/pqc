package x448_test

import (
	"bytes"
	"crypto"
	"encoding/hex"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/x448"
)

func mustHex56(t *testing.T, s string) []byte {
	t.Helper()
	b, err := hex.DecodeString(s)
	if err != nil || len(b) != x448.PublicKeySize {
		t.Fatalf("bad 56-byte hex: err=%v len=%d", err, len(b))
	}
	return b
}

type rfc7748Vec struct {
	sk, u, want string
}

func verifyRFC7748Vector(t *testing.T, idx int, tc rfc7748Vec) {
	t.Helper()
	sk, err := x448.NewPrivateKey(mustHex56(t, tc.sk))
	if err != nil {
		t.Fatalf("vec %d NewPrivateKey: %v", idx, err)
	}
	defer sk.Destroy()
	pk, err := x448.NewPublicKey(mustHex56(t, tc.u))
	if err != nil {
		t.Fatalf("vec %d NewPublicKey: %v", idx, err)
	}
	got, err := sk.ECDH(pk)
	if err != nil {
		t.Fatalf("vec %d ECDH: %v", idx, err)
	}
	if !bytes.Equal(got, mustHex56(t, tc.want)) {
		t.Fatalf("vec %d mismatch:\ngot:  %x\nwant: %s", idx, got, tc.want)
	}
}

func verifyRFC7748SharedSecret(t *testing.T, aliceSK, bobSK *x448.PrivateKey, aliceSeedHex string) {
	t.Helper()
	ssWant := mustHex56(t, "07fff4181ac6cc95ec1c16a94a0f74d12da232ce40a77552281d282bb60c0b56fd2464c335543936521c24403085d59a449a5037514a879d")
	ssA, err := aliceSK.ECDH(bobSK.PublicKey())
	if err != nil || !bytes.Equal(ssA, ssWant) {
		t.Fatalf("Alice ECDH mismatch: err=%v ss=%x", err, ssA)
	}
	ssB, err := bobSK.ECDH(aliceSK.PublicKey())
	if err != nil || !bytes.Equal(ssB, ssWant) {
		t.Fatalf("Bob ECDH mismatch: err=%v ss=%x", err, ssB)
	}
	gotSeed, err := aliceSK.Seed()
	if err != nil || !bytes.Equal(gotSeed, mustHex56(t, aliceSeedHex)) {
		t.Fatalf("unclamped seed mismatch: err=%v", err)
	}
}

func verifyRFC7748KeyExchange(t *testing.T) {
	t.Helper()
	aliceSeedHex := "9a8f4925d1519f5775cf46b04b5800d4ee9ee8bae8bc5565d498c28dd9c9baf574a9419744897391006382a6f127ab1d9ac2d8c0a598726b"
	aliceSK, err := x448.NewPrivateKey(mustHex56(t, aliceSeedHex))
	if err != nil {
		t.Fatal(err)
	}
	defer aliceSK.Destroy()
	bobSK, err := x448.NewPrivateKey(mustHex56(t, "1c306a7ac2a0e2e0990b294470cba339e6453772b075811d8fad0d1d6927c120bb5ee8972b0d3e21374c9c921b09d1b0366f10b65173992d"))
	if err != nil {
		t.Fatal(err)
	}
	defer bobSK.Destroy()
	if !bytes.Equal(aliceSK.PublicKey().Bytes(), mustHex56(t, "9b08f7cc31b7e3e67d22d5aea121074a273bd2b83de09c63faa73d2c22c5d9bbc836647241d953d40c5b12da88120d53177f80e532c41fa0")) {
		t.Fatal("Alice PK mismatch")
	}
	if !bytes.Equal(bobSK.PublicKey().Bytes(), mustHex56(t, "3eb7a829b0cd20f5bcfc0b599b6feccf6da4627107bdb0d4f345b43027d8b972fc3e34fb4232a13ca706dcb57aec3dae07bdc1c67bf33609")) {
		t.Fatal("Bob PK mismatch")
	}
	verifyRFC7748SharedSecret(t, aliceSK, bobSK, aliceSeedHex)
}

func TestRFC7748Vectors(t *testing.T) {
	// Section 5.2 vectors
	vectors := []rfc7748Vec{
		{
			"3d262fddf9ec8e88495266fea19a34d28882acef045104d0d1aae121700a779c984c24f8cdd78fbff44943eba368f54b29259a4f1c600ad3",
			"06fce640fa3487bfda5f6cf2d5263f8aad88334cbd07437f020f08f9814dc031ddbdc38c19c6da2583fa5429db94ada18aa7a7fb4ef8a086",
			"ce3e4ff95a60dc6697da1db1d85e6afbdf79b50a2412d7546d5f239fe14fbaadeb445fc66a01b0779d98223961111e21766282f73dd96b6f",
		},
		{
			"203d494428b8399352665ddca42f9de8fef600908e0d461cb021f8c538345dd77c3e4806e25f46d3315c44e0a5b4371282dd2c8d5be3095f",
			"0fbcc2f993cd56d3305b0b7d9e55d4c1a8fb5dbb52f8e9a1e9b6201b165d015894e56c4d3570bee52fe205e28a78b91cdfbde71ce8d157db",
			"884a02576239ff7a2f2f63b2db6a9ff37047ac13568e1e30fe63c4a7ad1b3ee3a5700df34321d62077e63633c575c1c954514e99da7c179d",
		},
	}
	for i, tc := range vectors {
		verifyRFC7748Vector(t, i, tc)
	}
	verifyRFC7748KeyExchange(t)
}

func TestRFC7748IteratedAndOpenSSL(t *testing.T) {
	k := make([]byte, x448.SeedSize)
	u := make([]byte, x448.PublicKeySize)
	k[0] = 5
	u[0] = 5
	wantIter1 := mustHex56(t, "3f482c8a9f19b01e6c46ee9711d9dc14fd4bf67af30765c2ae2b846a4d23a8cd0db897086239492caf350b51f833868b9bc2b3bca9cf4113")
	wantIter1000 := mustHex56(t, "aa3b4749d55b9daf1e5b00288826c467274ce3ebbdd5c17b975e09d4af6c67cf10d087202db88286e2b79fceea3ec353ef54faa26e219f38")

	for i := range 1000 {
		sk, err := x448.NewPrivateKey(k)
		if err != nil {
			t.Fatal(err)
		}
		pk, err := x448.NewPublicKey(u)
		if err != nil {
			t.Fatal(err)
		}
		next, err := sk.ECDH(pk)
		sk.Destroy()
		if err != nil {
			t.Fatalf("iter %d: %v", i+1, err)
		}
		if i == 0 && !bytes.Equal(next, wantIter1) {
			t.Fatalf("iter 1 mismatch: %x", next)
		}
		u = k
		k = next
	}
	if !bytes.Equal(k, wantIter1000) {
		t.Fatalf("iter 1000 mismatch: %x", k)
	}
}

func TestLowOrderRejectionAndZeroAllocs(t *testing.T) {
	sk, err := x448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()

	lowOrderHex := []string{
		"0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
		"0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
		"fefffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff",
		"fffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff",
		"00000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
	}
	for i, h := range lowOrderHex {
		pk, err := x448.NewPublicKey(mustHex56(t, h))
		if err != nil {
			t.Fatalf("low-order %d parse: %v", i, err)
		}
		if _, err := sk.ECDH(pk); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("low-order %d err = %v, want ErrInvalidKey", i, err)
		}
	}

	peer, err := x448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer peer.Destroy()

	var ssBuf [x448.SharedKeySize]byte
	var seedBuf [x448.SeedSize]byte
	if allocs := testing.AllocsPerRun(20, func() {
		if err := sk.ECDHTo(ssBuf[:], peer.PublicKey()); err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("ECDHTo allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(20, func() {
		if err := sk.SeedTo(seedBuf[:]); err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("SeedTo allocs = %v, want 0", allocs)
	}
}

func verifyUninitX448PublicKey(t *testing.T) {
	t.Helper()
	var zeroPK x448.PublicKey
	var nilPK *x448.PublicKey
	if zeroPK.Bytes() != nil || nilPK.Bytes() != nil {
		t.Fatal("uninit PublicKey.Bytes should be nil")
	}
	if zeroPK.Equal(&zeroPK) || nilPK.Equal(nilPK) {
		t.Fatal("uninit PublicKey.Equal should be false")
	}
}

func verifyUninitX448Safety(t *testing.T) {
	t.Helper()
	verifyUninitX448PublicKey(t)

	var zeroSK x448.PrivateKey
	var nilSK *x448.PrivateKey
	if zeroSK.PublicKey() != nil || nilSK.PublicKey() != nil {
		t.Fatal("uninit PrivateKey.PublicKey should be nil")
	}
	if zeroSK.Public() != nil || nilSK.Public() != nil {
		t.Fatal("uninit PrivateKey.Public should be untyped nil")
	}
	if zeroSK.Equal(&zeroSK) || nilSK.Equal(nilSK) {
		t.Fatal("uninit PrivateKey.Equal should be false")
	}
	zeroSK.Destroy()
	nilSK.Destroy()
}

func TestCryptoPrivateKeyInterface(t *testing.T) {
	sk, err := x448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()

	var priv interface {
		Public() crypto.PublicKey
		Equal(crypto.PrivateKey) bool
	} = sk
	var pub interface {
		Equal(crypto.PublicKey) bool
	} = sk.PublicKey()

	gotPub, ok := priv.Public().(*x448.PublicKey)
	if !ok || !pub.Equal(gotPub) || !gotPub.Equal(sk.PublicKey()) {
		t.Fatal("PrivateKey.Public() did not return matching *x448.PublicKey")
	}
	if !priv.Equal(sk) {
		t.Fatal("PrivateKey.Equal(sk) = false, want true")
	}
}

func verifyDestroyedX448Safety(t *testing.T) {
	t.Helper()
	sk, err := x448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	sk.Destroy()
	sk.Destroy()
	if _, err := sk.Seed(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Seed err = %v, want ErrKeyDestroyed", err)
	}
	if _, err := sk.ECDH(sk.PublicKey()); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed ECDH err = %v, want ErrKeyDestroyed", err)
	}
	if sk.Equal(sk) {
		t.Fatal("destroyed sk.Equal(sk) should be false")
	}
}

func TestZeroValueAndNilSafety(t *testing.T) {
	verifyUninitX448Safety(t)

	var zeroSK x448.PrivateKey
	var nilSK *x448.PrivateKey
	var zeroPK x448.PublicKey
	var nilPK *x448.PublicKey
	if _, err := zeroSK.Seed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroSK.Seed err = %v, want ErrInvalidKey", err)
	}
	if _, err := nilSK.Seed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nilSK.Seed err = %v, want ErrInvalidKey", err)
	}
	if _, err := zeroSK.ECDH(&zeroPK); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroSK.ECDH err = %v, want ErrInvalidKey", err)
	}
	if _, err := nilSK.ECDH(nilPK); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nilSK.ECDH err = %v, want ErrInvalidKey", err)
	}
	verifyDestroyedX448Safety(t)
}
