package xwing_test

import (
	"bytes"
	"crypto"
	stdhpke "crypto/hpke"
	"crypto/sha3"
	"encoding/binary"
	"errors"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/hybrid/xwing"
	"gosuda.org/pqc/kem/kemtest"
)

type hpkeExportReq struct {
	kemID        uint16
	sharedSecret []byte
	info         []byte
	exporterCtx  string
	length       uint16
}

func hpkeSHAKE256Export(req hpkeExportReq) []byte {
	var sid [10]byte
	copy(sid[:4], "HPKE")
	binary.BigEndian.PutUint16(sid[4:6], req.kemID)
	binary.BigEndian.PutUint16(sid[6:8], 0x0011) // SHAKE256
	binary.BigEndian.PutUint16(sid[8:10], 0xFFFF)

	labeledDerive := func(ikm []byte, label string, ctx []byte, outLen uint16) []byte {
		h := sha3.NewSHAKE256()
		_, _ = h.Write(ikm)
		_, _ = h.Write([]byte("HPKE-v1"))
		_, _ = h.Write(sid[:])
		var lBuf [2]byte
		binary.BigEndian.PutUint16(lBuf[:], uint16(len(label)))
		_, _ = h.Write(lBuf[:])
		_, _ = h.Write([]byte(label))
		binary.BigEndian.PutUint16(lBuf[:], outLen)
		_, _ = h.Write(lBuf[:])
		_, _ = h.Write(ctx)
		out := make([]byte, outLen)
		_, _ = h.Read(out)
		return out
	}
	secrets := make([]byte, 0, 4+len(req.sharedSecret))
	secrets = binary.BigEndian.AppendUint16(secrets, 0)
	secrets = binary.BigEndian.AppendUint16(secrets, uint16(len(req.sharedSecret)))
	secrets = append(secrets, req.sharedSecret...)

	ksCtx := make([]byte, 0, 5+len(req.info))
	ksCtx = append(ksCtx, 0)
	ksCtx = binary.BigEndian.AppendUint16(ksCtx, 0)
	ksCtx = binary.BigEndian.AppendUint16(ksCtx, uint16(len(req.info)))
	ksCtx = append(ksCtx, req.info...)

	expSecret := labeledDerive(secrets, "secret", ksCtx, 64)
	return labeledDerive(expSecret, "sec", []byte(req.exporterCtx), req.length)
}

func TestXWingRoundTripAndStdlibHPKEInterop(t *testing.T) {
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte("gosuda.pqc.xwing.stdlib.interop.v1"))
	var seed [xwing.SeedSize]byte
	var encSeed [xwing.EncapsulationSeedSize]byte

	for range 25 {
		_, _ = xof.Read(seed[:])
		_, _ = xof.Read(encSeed[:])
		verifyXWingInteropRound(t, seed[:], encSeed[:])
	}
}

func verifyXWingInteropRound(t *testing.T, seed, encSeed []byte) {
	t.Helper()
	sk, err := xwing.NewPrivateKey(seed)
	if err != nil {
		t.Fatalf("NewPrivateKey: %v", err)
	}
	defer sk.Destroy()
	var _ crypto.Decapsulator = sk
	var _ crypto.Encapsulator = sk.PublicKey()

	stdPriv, err := stdhpke.MLKEM768X25519().NewPrivateKey(seed)
	if err != nil {
		t.Fatalf("stdlib NewPrivateKey: %v", err)
	}
	if !bytes.Equal(sk.PublicKey().Bytes(), stdPriv.PublicKey().Bytes()) {
		t.Fatal("X-Wing public key mismatch vs Go stdlib crypto/hpke.MLKEM768X25519")
	}

	ss1, ct, err := kemtest.EncapsulateDeterministic(sk.PublicKey(), encSeed)
	if err != nil {
		t.Fatalf("EncapsulateDeterministic: %v", err)
	}
	ss2, err := sk.Decapsulate(ct)
	if err != nil || !bytes.Equal(ss1, ss2) {
		t.Fatalf("Decapsulate mismatch: err=%v", err)
	}
	verifyStdlibHPKEBidirectionalParity(t, xwingParityCtx{sk: sk, stdPriv: stdPriv, ourSS: ss1, ourCT: ct})
}

type xwingParityCtx struct {
	sk      *xwing.PrivateKey
	stdPriv stdhpke.PrivateKey
	ourSS   []byte
	ourCT   []byte
}

func verifyStdlibHPKEBidirectionalParity(t *testing.T, p xwingParityCtx) {
	t.Helper()
	info := []byte("interop")
	kemID := stdhpke.MLKEM768X25519().ID()

	// Direction 1: stdlib Sender -> our Decapsulate -> RFC 9180 Export equality.
	stdPK, err := stdhpke.MLKEM768X25519().NewPublicKey(p.sk.PublicKey().Bytes())
	if err != nil {
		t.Fatalf("stdlib NewPublicKey: %v", err)
	}
	enc, sender, err := stdhpke.NewSender(stdPK, stdhpke.SHAKE256(), stdhpke.ExportOnly(), info)
	if err != nil {
		t.Fatalf("stdlib NewSender: %v", err)
	}
	expStdS, err := sender.Export("label", 32)
	if err != nil {
		t.Fatal(err)
	}
	gotSS, err := p.sk.Decapsulate(enc)
	if err != nil {
		t.Fatalf("our Decapsulate on stdlib enc failed: %v", err)
	}
	expOurR := hpkeSHAKE256Export(hpkeExportReq{kemID: kemID, sharedSecret: gotSS, info: info, exporterCtx: "label", length: 32})
	if !bytes.Equal(expStdS, expOurR) {
		t.Fatal("stdlib Sender -> our Decapsulate shared secret divergence")
	}

	// Direction 2: our Encapsulate -> stdlib Recipient -> RFC 9180 Export equality.
	recip, err := stdhpke.NewRecipient(p.ourCT, p.stdPriv, stdhpke.SHAKE256(), stdhpke.ExportOnly(), info)
	if err != nil {
		t.Fatalf("stdlib NewRecipient on our ct failed: %v", err)
	}
	expStdR, err := recip.Export("label", 32)
	if err != nil {
		t.Fatal(err)
	}
	expOurS := hpkeSHAKE256Export(hpkeExportReq{kemID: kemID, sharedSecret: p.ourSS, info: info, exporterCtx: "label", length: 32})
	if !bytes.Equal(expOurS, expStdR) {
		t.Fatal("our Encapsulate -> stdlib Recipient shared secret divergence")
	}
}

func TestXWingRejectLowOrderPublicKeysAndCiphertexts(t *testing.T) {
	sk, err := xwing.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()

	lowOrder := [][32]byte{
		{},
		{1},
		{0xe0, 0xeb, 0x7a, 0x7c, 0x3b, 0x41, 0xb8, 0xae, 0x16, 0x56, 0xe3, 0xfa, 0xf1, 0x9f, 0xc4, 0x6a, 0xda, 0x09, 0x8d, 0xeb, 0x9c, 0x32, 0xb1, 0xfd, 0x86, 0x62, 0x05, 0x16, 0x5f, 0x49, 0xb8, 0x00},
		{0x5f, 0x9c, 0x95, 0xbc, 0xa3, 0x50, 0x8c, 0x24, 0xb1, 0xd0, 0xb1, 0x55, 0x9c, 0x83, 0xef, 0x5b, 0x04, 0x44, 0x5c, 0xc4, 0x58, 0x1c, 0x8e, 0x86, 0xd8, 0x22, 0x4e, 0xdd, 0xd0, 0x9f, 0x11, 0x57},
		{0xec, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f},
		{0xed, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f},
		{0xee, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f},
	}
	basePK := sk.PublicKey().Bytes()
	ss, ct := sk.PublicKey().Encapsulate()
	for i, pt := range lowOrder {
		for _, hiBit := range []byte{0x00, 0x80} {
			mod := pt
			mod[31] ^= hiBit
			badPK := append([]byte(nil), basePK...)
			copy(badPK[len(badPK)-32:], mod[:])
			if _, err := xwing.NewPublicKey(badPK); !errors.Is(err, pqc.ErrInvalidKey) {
				t.Fatalf("low-order PK[%d] hi=0x%x accepted: %v", i, hiBit, err)
			}
			badCT := append([]byte(nil), ct...)
			copy(badCT[len(badCT)-32:], mod[:])
			if _, err := sk.Decapsulate(badCT); !errors.Is(err, pqc.ErrInvalidCiphertext) {
				t.Fatalf("low-order CT[%d] hi=0x%x err = %v, want ErrInvalidCiphertext", i, hiBit, err)
			}
		}
	}

	// 1-bit ML-KEM ct flip yields different shared secret (implicit reject).
	badCT := append([]byte(nil), ct...)
	badCT[0] ^= 0x01
	ssBad, err := sk.Decapsulate(badCT)
	if err != nil || bytes.Equal(ssBad, ss) {
		t.Fatalf("tampered ML-KEM ct: err=%v equal=%v", err, bytes.Equal(ssBad, ss))
	}
}

func TestXWingZeroKeyAndConcurrentDestroyEqual(t *testing.T) {
	verifyXWingZeroKey(t)
	sk1, err := xwing.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	sk2, err := xwing.NewPrivateKey(sk1.Bytes())
	if err != nil {
		t.Fatal(err)
	}
	ss, ct := sk1.PublicKey().Encapsulate()
	aliasBuf := append([]byte(nil), ct...)
	if err := sk1.DecapsulateTo(aliasBuf[:xwing.SharedKeySize], aliasBuf); err != nil || !bytes.Equal(aliasBuf[:xwing.SharedKeySize], ss) {
		t.Fatalf("aliased DecapsulateTo failed: %v", err)
	}
	var wg sync.WaitGroup
	wg.Go(func() { _ = sk1.Equal(sk2) })
	wg.Go(func() { _ = sk2.Equal(sk1) })
	wg.Go(func() { _, _ = sk1.Decapsulate(ct) })
	wg.Go(func() { sk1.Destroy(); sk1.Destroy() })
	wg.Wait()
	sk2.Destroy()
	if _, err := sk1.Decapsulate(ct); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Decapsulate = %v, want ErrKeyDestroyed", err)
	}
}

func verifyXWingZeroKey(t *testing.T) {
	t.Helper()
	var nilSK *xwing.PrivateKey
	var zeroSK xwing.PrivateKey
	if nilSK.Encapsulator() != nil || zeroSK.Encapsulator() != nil {
		t.Fatal("nil or zero PrivateKey.Encapsulator() returned non-nil interface")
	}
	if zeroSK.Bytes() != nil || zeroSK.Equal(&zeroSK) {
		t.Fatal("zero PrivateKey returned unexpected bytes or equality")
	}
	zeroSK.Destroy()
	if _, err := zeroSK.Decapsulate(make([]byte, xwing.CiphertextSize)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PrivateKey.Decapsulate err = %v, want ErrInvalidKey", err)
	}
	defer func() {
		if recover() == nil {
			t.Fatal("zero PublicKey.Encapsulate did not panic")
		}
	}()
	var zeroPK xwing.PublicKey
	_, _ = zeroPK.Encapsulate()
}

func TestXWingMetaDigest(t *testing.T) {
	got, err := kemtest.ComputeKEMTestVectorsSHA256("MLKEM768-X25519", func(seed []byte) (crypto.Decapsulator, error) {
		return xwing.NewPrivateKey(seed)
	}, xwing.SeedSize, xwing.EncapsulationSeedSize)
	if err != nil {
		t.Fatalf("ComputeKEMTestVectorsSHA256: %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got); err != nil {
		t.Fatal(err)
	}
}
