package mlkemecdh_test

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
	"gosuda.org/pqc/kem/hybrid/mlkemecdh"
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
	binary.BigEndian.PutUint16(sid[6:8], 0x0011)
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

type mlkemecdhInteropCase struct {
	params mlkemecdh.Parameters
	stdKEM stdhpke.KEM
}

func TestMLKEMECDHInteropWithStdlibHPKE(t *testing.T) {
	cases := []mlkemecdhInteropCase{
		{mlkemecdh.MLKEM768P256(), stdhpke.MLKEM768P256()},
		{mlkemecdh.MLKEM1024P384(), stdhpke.MLKEM1024P384()},
	}
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte("gosuda.pqc.mlkemecdh.interop.v1"))
	var seed [mlkemecdh.SeedSize]byte

	for _, tc := range cases {
		t.Run(tc.params.String(), func(t *testing.T) {
			encSeed := make([]byte, tc.params.EncapsulationSeedSize())
			for range 15 {
				_, _ = xof.Read(seed[:])
				_, _ = xof.Read(encSeed)
				verifyMLKEMECDHInteropRound(t, tc, seed[:], encSeed)
			}
		})
	}
}

func verifyMLKEMECDHInteropRound(t *testing.T, tc mlkemecdhInteropCase, seed, encSeed []byte) {
	t.Helper()
	sk, err := mlkemecdh.NewPrivateKey(tc.params, seed)
	if err != nil {
		t.Fatalf("NewPrivateKey: %v", err)
	}
	defer sk.Destroy()
	var _ crypto.Decapsulator = sk
	var _ crypto.Encapsulator = sk.PublicKey()

	stdPriv, err := tc.stdKEM.NewPrivateKey(seed)
	if err != nil {
		t.Fatalf("stdlib NewPrivateKey: %v", err)
	}
	if !bytes.Equal(sk.PublicKey().Bytes(), stdPriv.PublicKey().Bytes()) {
		t.Fatalf("%s PK mismatch vs stdlib crypto/hpke", tc.params)
	}
	ss1, ct, err := kemtest.EncapsulateDeterministic(sk.PublicKey(), encSeed)
	if err != nil {
		t.Fatalf("EncapsulateDeterministic: %v", err)
	}
	ss2, err := sk.Decapsulate(ct)
	if err != nil || !bytes.Equal(ss1, ss2) {
		t.Fatalf("Decapsulate mismatch: err=%v", err)
	}
	verifyMLKEMECDHBidirectional(t, ecdhParityCtx{sk: sk, stdPriv: stdPriv, stdKEM: tc.stdKEM, ourSS: ss1, ourCT: ct})

	badCT := append([]byte(nil), ct...)
	badCT[len(badCT)-1] ^= 0xFF
	if _, err := sk.Decapsulate(badCT); !errors.Is(err, pqc.ErrInvalidCiphertext) {
		t.Fatalf("invalid EC point err = %v, want ErrInvalidCiphertext", err)
	}
}

type ecdhParityCtx struct {
	sk      *mlkemecdh.PrivateKey
	stdPriv stdhpke.PrivateKey
	stdKEM  stdhpke.KEM
	ourSS   []byte
	ourCT   []byte
}

func verifyMLKEMECDHBidirectional(t *testing.T, p ecdhParityCtx) {
	t.Helper()
	info := []byte("ecdh-interop")
	enc, sender, err := stdhpke.NewSender(p.stdPriv.PublicKey(), stdhpke.SHAKE256(), stdhpke.ExportOnly(), info)
	if err != nil {
		t.Fatalf("stdlib NewSender: %v", err)
	}
	expStdS, err := sender.Export("label", 32)
	if err != nil {
		t.Fatal(err)
	}
	gotSS, err := p.sk.Decapsulate(enc)
	if err != nil {
		t.Fatalf("our Decapsulate(stdlib enc) failed: %v", err)
	}
	if !bytes.Equal(expStdS, hpkeSHAKE256Export(hpkeExportReq{kemID: p.stdKEM.ID(), sharedSecret: gotSS, info: info, exporterCtx: "label", length: 32})) {
		t.Fatal("stdlib Sender -> our Decapsulate shared secret divergence")
	}

	recip, err := stdhpke.NewRecipient(p.ourCT, p.stdPriv, stdhpke.SHAKE256(), stdhpke.ExportOnly(), info)
	if err != nil {
		t.Fatalf("stdlib NewRecipient(our ct) failed: %v", err)
	}
	expStdR, err := recip.Export("label", 32)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(expStdR, hpkeSHAKE256Export(hpkeExportReq{kemID: p.stdKEM.ID(), sharedSecret: p.ourSS, info: info, exporterCtx: "label", length: 32})) {
		t.Fatal("our Encapsulate -> stdlib Recipient shared secret divergence")
	}
}

func TestMLKEMECDHZeroKeyAliasAndConcurrentDestroy(t *testing.T) {
	verifyMLKEMECDHZeroKey(t)
	sk1, err := mlkemecdh.GenerateKey(mlkemecdh.MLKEM768P256())
	if err != nil {
		t.Fatal(err)
	}
	sk2, err := mlkemecdh.NewPrivateKey(mlkemecdh.MLKEM768P256(), sk1.Bytes())
	if err != nil {
		t.Fatal(err)
	}
	ss, ct := sk1.PublicKey().Encapsulate()
	aliasBuf := append([]byte(nil), ct...)
	if err := sk1.DecapsulateTo(aliasBuf[:mlkemecdh.SharedKeySize], aliasBuf); err != nil || !bytes.Equal(aliasBuf[:mlkemecdh.SharedKeySize], ss) {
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
		t.Fatalf("destroyed Decapsulate err = %v, want ErrKeyDestroyed", err)
	}
}

func verifyMLKEMECDHZeroKey(t *testing.T) {
	t.Helper()
	var nilSK *mlkemecdh.PrivateKey
	var zeroSK mlkemecdh.PrivateKey
	if nilSK.Encapsulator() != nil || zeroSK.Encapsulator() != nil {
		t.Fatal("nil or zero PrivateKey.Encapsulator() returned non-nil interface")
	}
	if zeroSK.Bytes() != nil || zeroSK.Equal(&zeroSK) {
		t.Fatal("zero PrivateKey returned unexpected bytes or equality")
	}
	zeroSK.Destroy()
	if _, err := zeroSK.Decapsulate(make([]byte, mlkemecdh.MLKEM768P256CiphertextSize)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PrivateKey.Decapsulate err = %v, want ErrInvalidKey", err)
	}
	func() {
		defer func() {
			if recover() == nil {
				t.Fatal("zero PublicKey.Encapsulate did not panic")
			}
		}()
		var zeroPK mlkemecdh.PublicKey
		_, _ = zeroPK.Encapsulate()
	}()
}

func TestMLKEMECDHMetaDigest(t *testing.T) {
	got768, err := kemtest.ComputeKEMTestVectorsSHA256("MLKEM768-P256", func(seed []byte) (crypto.Decapsulator, error) {
		return mlkemecdh.NewPrivateKey(mlkemecdh.MLKEM768P256(), seed)
	}, mlkemecdh.SeedSize, mlkemecdh.MLKEM768P256().EncapsulationSeedSize())
	if err != nil {
		t.Fatalf("ComputeKEMTestVectorsSHA256(768): %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got768); err != nil {
		t.Fatal(err)
	}
	for _, p := range []mlkemecdh.Parameters{mlkemecdh.MLKEM768P256(), mlkemecdh.MLKEM1024P384()} {
		got, err := kemtest.ComputeKEMTestVectorsSHA256(p.String(), func(seed []byte) (crypto.Decapsulator, error) {
			return mlkemecdh.NewPrivateKey(p, seed)
		}, mlkemecdh.SeedSize, p.EncapsulationSeedSize())
		if err != nil {
			t.Fatalf("ComputeKEMTestVectorsSHA256(%s): %v", p, err)
		}
		if err := kemtest.VerifyMetaParamDigest("META.yml", p.String(), got); err != nil {
			t.Fatal(err)
		}
	}
}
