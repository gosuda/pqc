//go:build pqckat

package xwing_test

import (
	"bytes"
	"crypto"
	stdhpke "crypto/hpke"
	"crypto/sha3"
	"encoding/binary"
	"testing"

	"gosuda.org/pqc/internal/kemtest"
	"gosuda.org/pqc/kem/hybrid/xwing"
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
