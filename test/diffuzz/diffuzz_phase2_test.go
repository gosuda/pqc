package diffuzz_test

import (
	"bytes"
	"context"
	"crypto/rand"
	"crypto/sha3"
	"testing"

	"gosuda.org/pqc/conservative/kem/frodo"
	"gosuda.org/pqc/conservative/kem/frodohybrid"
	"gosuda.org/pqc/conservative/kem/hqc"
	"gosuda.org/pqc/conservative/kem/mceliece"
	"gosuda.org/pqc/conservative/kem/openssh"
	"gosuda.org/pqc/conservative/kem/sntrup"
	"gosuda.org/pqc/conservative/kem/sntruphqc"
	"gosuda.org/pqc/conservative/sign/stateful"
	"gosuda.org/pqc/conservative/sign/stateful/lms"
	"gosuda.org/pqc/conservative/sign/stateful/statefultest"
	"gosuda.org/pqc/conservative/sign/stateful/xmss"
	"gosuda.org/pqc/sign/hybrid/mldsaed448"
)

func TestPhase2SuiteMetamorphicRoundTrip(t *testing.T) {
	checkSNTRUPAndOpenSSH(t)
	checkHQCAndFlagship(t)
	checkFrodoAndMcEliece(t)
	checkPhase2Signatures(t)
}

type kemRoundTripSpec struct {
	name      string
	encap     func() ([]byte, []byte)
	decap     func([]byte) ([]byte, error)
	tamperIdx int
}

func assertKEMRoundTrip(t *testing.T, spec kemRoundTripSpec) {
	t.Helper()
	ss, ct := spec.encap()
	ss2, err := spec.decap(ct)
	if err != nil || !bytes.Equal(ss, ss2) {
		t.Fatalf("%s round-trip mismatch", spec.name)
	}
	if spec.tamperIdx >= 0 {
		badCT := append([]byte(nil), ct...)
		badCT[spec.tamperIdx] ^= 0x81
		rej, err := spec.decap(badCT)
		if err != nil || bytes.Equal(rej, ss) {
			t.Fatalf("%s implicit reject failed", spec.name)
		}
	}
}

func checkSNTRUPAndOpenSSH(t *testing.T) {
	t.Helper()
	sSK, err := sntrup.GenerateKey(sntrup.SNTRUP761())
	if err != nil {
		t.Fatal(err)
	}
	defer sSK.Destroy()
	assertKEMRoundTrip(t, kemRoundTripSpec{"sntrup761", sSK.PublicKey().Encapsulate, sSK.Decapsulate, 0})

	oSK, err := openssh.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer oSK.Destroy()
	assertKEMRoundTrip(t, kemRoundTripSpec{"openssh", oSK.PublicKey().Encapsulate, oSK.Decapsulate, -1})
}

func checkHQCAndFlagship(t *testing.T) {
	t.Helper()
	hSK, err := hqc.GenerateKey(hqc.HQC128Draft2025())
	if err != nil {
		t.Fatal(err)
	}
	defer hSK.Destroy()
	assertKEMRoundTrip(t, kemRoundTripSpec{"hqc128", hSK.PublicKey().Encapsulate, hSK.Decapsulate, -1})

	fSK, err := sntruphqc.GenerateKey(sntruphqc.SNTRUP761HQC192Draft2025X448())
	if err != nil {
		t.Fatal(err)
	}
	defer fSK.Destroy()
	ctLen := fSK.PublicKey().Parameters().CiphertextSize()
	assertKEMRoundTrip(t, kemRoundTripSpec{"sntrup761+HQC192+X448", fSK.PublicKey().Encapsulate, fSK.Decapsulate, ctLen - 1})
}

func checkFrodoAndMcEliece(t *testing.T) {
	t.Helper()
	frSK, err := frodo.GenerateKey(frodo.FrodoKEM640SHAKE())
	if err != nil {
		t.Fatal(err)
	}
	defer frSK.Destroy()
	assertKEMRoundTrip(t, kemRoundTripSpec{"frodo640", frSK.PublicKey().Encapsulate, frSK.Decapsulate, -1})

	fhSK, err := frodohybrid.GenerateKey(frodohybrid.Frodo640SHAKEX25519())
	if err != nil {
		t.Fatal(err)
	}
	defer fhSK.Destroy()
	assertKEMRoundTrip(t, kemRoundTripSpec{"frodohybrid", fhSK.PublicKey().Encapsulate, fhSK.Decapsulate, -1})

	ws, err := mceliece.NewWorkspace(mceliece.McEliece348864())
	if err != nil {
		t.Fatal(err)
	}
	defer ws.Destroy()
	mcSK, err := mceliece.GenerateKeyWithWorkspace(ws)
	if err != nil {
		t.Fatal(err)
	}
	defer mcSK.Destroy()
	assertKEMRoundTrip(t, kemRoundTripSpec{"mceliece348864", mcSK.PublicKey().Encapsulate, mcSK.Decapsulate, -1})
}

type statefulSigCtx struct {
	ctx     context.Context
	store   stateful.StateStore
	wrapKey []byte
	msg     []byte
}

func checkPhase2Signatures(t *testing.T) {
	t.Helper()
	ctx := context.Background()
	msg := []byte("gosuda.pqc.phase2.diffuzz.message")

	cSK, err := mldsaed448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer cSK.Destroy()
	cSig, err := cSK.Sign(rand.Reader, msg, nil)
	if err != nil || mldsaed448.Verify(cSK.PublicKey(), msg, cSig, nil) != nil {
		t.Fatal("mldsa87+ed448 sign/verify failed")
	}

	var wrapKey [stateful.WrapKeySize]byte
	wrapKey[0] = 0x5A
	sc := statefulSigCtx{ctx: ctx, store: statefultest.NewMemStateStore(), wrapKey: wrapKey[:], msg: msg}
	checkLMSRoundTrip(t, sc)
	checkXMSSRoundTrip(t, sc)
}

func checkLMSRoundTrip(t *testing.T, sc statefulSigCtx) {
	t.Helper()
	_, lSK, err := lms.GenerateKey(sc.ctx, lms.LMSSHA256M32H5W8(), sc.store, sc.wrapKey)
	if err != nil {
		t.Fatal(err)
	}
	defer lSK.Destroy()
	lSig, err := lSK.SignContext(sc.ctx, sc.msg)
	if err != nil || lms.Verify(lSK.PublicKey(), sc.msg, lSig) != nil {
		t.Fatal("lms sign/verify failed")
	}
}

func checkXMSSRoundTrip(t *testing.T, sc statefulSigCtx) {
	t.Helper()
	_, xSK, err := xmss.GenerateKey(sc.ctx, xmss.XMSSSHA2_10_256(), sc.store, sc.wrapKey)
	if err != nil {
		t.Fatal(err)
	}
	defer xSK.Destroy()
	xSig, err := xSK.SignContext(sc.ctx, sc.msg)
	if err != nil || xmss.Verify(xSK.PublicKey(), sc.msg, xSig) != nil {
		t.Fatal("xmss sign/verify failed")
	}
}

type dudectKEMCase struct {
	label   string
	domain  string
	seedLen int
	initKEM func([]byte) (func() []byte, func([]byte, []byte) error, func(), error)
}

// TestPhase2DudectWelchT runs fixed-vs-random Welch's t-test timing checks over
// sntrup761 DecapsulateTo and HQC-128 DecapsulateTo.
func TestPhase2DudectWelchT(t *testing.T) {
	cfg := loadDudectConfig()
	runDudectKEM(t, cfg, dudectKEMCase{
		label:   "sntrup761 DecapsulateTo",
		domain:  "gosuda.pqc.dudect.sntrup761",
		seedLen: sntrup.SeedSize,
		initKEM: func(seed []byte) (func() []byte, func([]byte, []byte) error, func(), error) {
			sk, err := sntrup.NewPrivateKeyFromSeed(sntrup.SNTRUP761(), seed)
			if err != nil {
				return nil, nil, nil, err
			}
			enc := func() []byte { _, ct := sk.PublicKey().Encapsulate(); return ct }
			return enc, sk.DecapsulateTo, sk.Destroy, nil
		},
	})
	runDudectKEM(t, cfg, dudectKEMCase{
		label:   "HQC-128-Draft2025 DecapsulateTo",
		domain:  "gosuda.pqc.dudect.hqc128",
		seedLen: hqc.SeedSize,
		initKEM: func(seed []byte) (func() []byte, func([]byte, []byte) error, func(), error) {
			sk, err := hqc.NewPrivateKey(hqc.HQC128Draft2025(), seed)
			if err != nil {
				return nil, nil, nil, err
			}
			enc := func() []byte { _, ct := sk.PublicKey().Encapsulate(); return ct }
			return enc, sk.DecapsulateTo, sk.Destroy, nil
		},
	})
}

func runDudectKEM(t *testing.T, cfg dudectCfg, tc dudectKEMCase) {
	t.Helper()
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(tc.domain))
	seed := make([]byte, tc.seedLen)
	_, _ = xof.Read(seed)
	enc, decapTo, destroy, err := tc.initKEM(seed)
	if err != nil {
		t.Fatal(err)
	}
	defer destroy()
	validCT := enc()
	invalidCT := append([]byte(nil), validCT...)
	invalidCT[0] ^= 0xFF
	var ss [32]byte
	runWelchHarness(t, tc.label, cfg, func(cls uint8) {
		if cls == 0 {
			_ = decapTo(ss[:], validCT)
			return
		}
		_ = decapTo(ss[:], invalidCT)
	})
}
