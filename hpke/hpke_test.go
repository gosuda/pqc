package hpke

import (
	"bytes"
	"crypto"
	"crypto/fips140"
	stdhpke "crypto/hpke"
	"crypto/rand"
	"encoding/hex"
	"errors"
	"math"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/hybrid/xwing"
)

func mustDecodeHex(t *testing.T, s string) []byte {
	t.Helper()
	b, err := hex.DecodeString(s)
	if err != nil {
		t.Fatalf("bad hex %q: %v", s, err)
	}
	return b
}

// TestHPKEPQDraftVectors verifies our key schedule, encryption, and export against
// all 9 PQ test vectors from draft-ietf-hpke-pq.
func TestHPKEPQDraftVectors(t *testing.T) {
	const (
		infoHex   = "34663634363532303666366532303631323034373732363536333639363136653230353537323665"
		aad0Hex   = "436f756e742d30"
		pt0Hex    = "34323635363137353734373932303639373332303734373237353734363832633230373437323735373436383230363236353631373537343739"
		expCtxHex = "70736575646f72616e646f6d30"
	)
	vectors := []struct {
		name      string
		kemID     uint16
		kdf       KDF
		aead      AEAD
		ss        string
		baseNonce string
		expSecret string
		ct0       string
		expVal0   string
	}{
		{
			name: "MLKEM512_HKDFSHA256_AES128GCM", kemID: pqc.KEMIDMLKEM512, kdf: HKDFSHA256(), aead: AES128GCM(),
			ss: "2fc9533e0ba8e59f0753280bc099674320bae39a0d4f817b6271789b2f4aef33", baseNonce: "388be5ab975de38b6b63492e",
			expSecret: "51885fdc6e31c3628f35b26fcfbc232d904d7f4b6e22e6ede588c6e0aad60f90",
			ct0:       "7b2cbf3267568e7658d5f142438a320203d93dcc4da7c35cc6160cd3155d27476e84b45c97b8e99b4a4fdde2a4646f0fe22c126d95671b1eb02841aa6171843f901956d704ac203c16bb",
			expVal0:   "9a6166b51568ad9c72f80a718dff2b6bb3894b7b5dcac4c2323d1fbe1c8e80f8",
		},
		{
			name: "MLKEM768_HKDFSHA256_AES128GCM", kemID: pqc.KEMIDMLKEM768, kdf: HKDFSHA256(), aead: AES128GCM(),
			ss: "02a5ae918c2061093153b64a9ab0e7fd0557b83c525ae40b5105445562acf451", baseNonce: "4b26a28723c323f51bfe6e7c",
			expSecret: "e0fad26021e07668d9a455daa43aa39e21fe0fcb46cb479b1c71a44fc4f64cdd",
			ct0:       "f46dae7e4b18a6c14d9d8758d84997e74766bd1f79d59f28e53ee3fd610bbe4616ce1da84f186da448a6b9990c9cb7e299cc744d371116da846aa0346adc53474903e1ce604e7bbeea8a",
			expVal0:   "9f0882a3779fd74998b9c8ee1009e8bb00ef576b71cda1f0b3ce2a29df7872df",
		},
		{
			name: "MLKEM1024_HKDFSHA384_AES256GCM", kemID: pqc.KEMIDMLKEM1024, kdf: HKDFSHA384(), aead: AES256GCM(),
			ss: "82e39853d199735aa5bf8fb3fbee412de8b39ae39cbad0bd7326c3cf1f6c6232", baseNonce: "013887149dbdbc55d7839b50",
			expSecret: "8935fca4f779223c22ab972fe8a502fdf2a900679dfc2043daec923a367bb10b294386eaf52196dde82773c914c94f37",
			ct0:       "ba95e8b9f0e4379e073383af32ee83594859e83f2ccb767886fc9af7e7610181e6245a732465884ceecbfdb9301b6865e05cc45e3587d0655bddcaf72459649c92db3d0a40f343f9d344",
			expVal0:   "e35760f027e72a66915f5fa27d59383295a42242af91511563e6f0bd135fce81",
		},
		{
			name: "MLKEM768P256_HKDFSHA256_AES128GCM", kemID: pqc.KEMIDMLKEM768P256, kdf: HKDFSHA256(), aead: AES128GCM(),
			ss: "3688931682c215e9e06ad620eba7faa70dd0d38081b4ea3d5b636ee062578991", baseNonce: "3285a52336faa9bd2d1dc154",
			expSecret: "1109e3cdb4b327d00442091b96fdcf11d589d7b51485eaeef46a1969eb78d3ff",
			ct0:       "7be7af12b6976de87ef38a5454e94dbca114430bc8ebf32bd81a631b2c5c7fe67fe01acc69197d53dcb207c48073b9b3ea9fb5e1d20f817b48c7b3257291ae26742bba1be707d78202d6",
			expVal0:   "8ccc068f1e0364d9dfcd6f138f0f964e7d30275fa300548bd45b4022dc884851",
		},
		{
			name: "XWing_HKDFSHA256_ChaCha20Poly1305", kemID: pqc.KEMIDXWing, kdf: HKDFSHA256(), aead: ChaCha20Poly1305(),
			ss: "b90cf181d95351d1091569487caaf6c3434eeb181a2c4c04631980ce139afa67", baseNonce: "5ddfaaee10a4dfd0d8e1b49f",
			expSecret: "145e4b99cabeaa6f5a380367d140d308746ea25d96f937288f85403b5c4384ae",
			ct0:       "ac355d192158cd54250e1702be51e9d2eafe5f9292a9f153e02a2323e1ff071a30947836c38c63c986c28ccf05e00d4e5fe066a48ab8d5b39c69d32da80c93dc868daa0f853a6cbdd640",
			expVal0:   "74e80a263b1c880d6d71a7525e6ba39ddf1024e53e32765d91db4924d44baff1",
		},
		{
			name: "MLKEM1024P384_HKDFSHA384_AES256GCM", kemID: pqc.KEMIDMLKEM1024P384, kdf: HKDFSHA384(), aead: AES256GCM(),
			ss: "295f5c336824d9726e2d92b0f6c4bbc689038071ac6a61bd9427d6779e5ef3f6", baseNonce: "9860c77b82a05e053d4a27bf",
			expSecret: "8c9e05ea5fabd826b79fffb7af5024973728298ae7246b9b387333f5a26996cc2e203748fff2108dfaa79e71a236e1df",
			ct0:       "58d7c48ed3f702c537ee4329993917013a02c4bb4c6d859cf2a8babfcab3c1837af507b25ac10909742c0b8aa5f664879b0cce8714ab264767cc258514e950058a8b9fdfbaf4d00c5d19",
			expVal0:   "80c72970a944788041845d9e25708627692c7d3f0ecd1f4d5062a0c279e18b7d",
		},
		{
			name: "MLKEM768P256_SHAKE128_AES256GCM", kemID: pqc.KEMIDMLKEM768P256, kdf: SHAKE128(), aead: AES256GCM(),
			ss: "d429a36ef033a91f0d903b5bcb0b1a9c7e35ab0f071cce04e8e46ba60f5a1d44", baseNonce: "0e06b572ff5668e108569efd",
			expSecret: "60ae531b37a85f374827b7c1a5553548d6bdff998ff949d2b7a2df58dcb42ad1",
			ct0:       "04fce9b3e43bb7cede542dacf54e08ecc47097a30cefe707c9d8fbdec5f67ba33121a0ffed0a68abda27a8b536d7cc5dca6fa8e493c3e1c5106541ced45e52c8f69d333b0fe82121950f",
			expVal0:   "8461aca597f1e1eb0ea51f9ea5b08002cf6fed3a9c380ad232688e2c7a7d3bb1",
		},
		{
			name: "XWing_SHAKE256_ChaCha20Poly1305", kemID: pqc.KEMIDXWing, kdf: SHAKE256(), aead: ChaCha20Poly1305(),
			ss: "123e5d533b9b848e8a99543aa042a9a28cbae017a3d7730c5b6adcb23dfbc27f", baseNonce: "57bd1f0b8f5dd860e69d1f70",
			expSecret: "84512f28ef61a222be1cac276c4751c89bc3c6318ee548e713dd940f8e1d8066589b922674736919f42053b03451b97ac8a0ebabdcfe3df67260be07cd57b0a7",
			ct0:       "47178a0360cb65c161cc69702a7c8875827cfe17345d5d6048c4b964010b9291108b022107ebba751f76b571a46fd9357097fbb9a43ee985b5b9d889b364ea02e91cc37d847c0a890456",
			expVal0:   "fb85fd013ee7b6cbf28ab09a2e20af5621349fafa549baa292a90d8e51e83cb2",
		},
		{
			name: "MLKEM1024_TurboSHAKE256_AES128GCM", kemID: pqc.KEMIDMLKEM1024, kdf: TurboSHAKE256(), aead: AES128GCM(),
			ss: "c2575ffa4d3ac41eb1b7e31cff87172128a33a0f3065313351cb8e556e13a9b1", baseNonce: "310a20009a7d1a664530eafd",
			expSecret: "f8da246a278b45236e0f139a7d565a7a86981f0251996a2a8320aeb94ef09cf3917b54007e23bc3f6cd902716ddcdf5ca39f69884263020b06995939bd528d2c",
			ct0:       "356251f31223c1de2adeb0e15789fdda984b39a140d7cc979afc67cc1b336768678e48edb73a31aa4aa7fa38fd2f351aae8f772373a8c7027993b1d7bf8ec762afa26ac12e6cbad02304",
			expVal0:   "191181ed02b2f817fa25ded3752b71d8d61c34c051c362cc283f58002974c225",
		},
	}

	info := mustDecodeHex(t, infoHex)
	aad0 := mustDecodeHex(t, aad0Hex)
	pt0 := mustDecodeHex(t, pt0Hex)
	expCtx := string(mustDecodeHex(t, expCtxHex))

	for _, tc := range vectors {
		t.Run(tc.name, func(t *testing.T) {
			ctx, err := newContext(keyScheduleArgs{
				mode: ModeBase, sharedSecret: mustDecodeHex(t, tc.ss), kemID: tc.kemID,
				kdf: tc.kdf, aead: tc.aead, info: info,
			})
			if err != nil {
				t.Fatalf("newContext: %v", err)
			}
			defer ctx.destroy()
			ctx.mu.Lock()
			gotNonce := append([]byte(nil), ctx.baseNonce[:ctx.nonceLen]...)
			gotExpSec := append([]byte(nil), ctx.exporterSecret...)
			ctx.mu.Unlock()
			if !bytes.Equal(gotNonce, mustDecodeHex(t, tc.baseNonce)) {
				t.Fatalf("baseNonce mismatch")
			}
			if !bytes.Equal(gotExpSec, mustDecodeHex(t, tc.expSecret)) {
				t.Fatalf("exporterSecret mismatch")
			}
			s := &Sender{ctx: ctx}
			gotCT, err := s.Seal(aad0, pt0)
			if err != nil || !bytes.Equal(gotCT, mustDecodeHex(t, tc.ct0)) {
				t.Fatalf("ct0 mismatch: %v", err)
			}
			gotExp, err := s.Export(expCtx, 32)
			if err != nil || !bytes.Equal(gotExp, mustDecodeHex(t, tc.expVal0)) {
				t.Fatalf("exported value mismatch: %v", err)
			}
		})
	}
}

func TestHPKEModePSKRFC9180Vector(t *testing.T) {
	ctx, err := newContext(keyScheduleArgs{
		mode:         ModePSK,
		sharedSecret: mustDecodeHex(t, "fe0e18c9f024ce43799ae393c7e8fe8fce9d218875e8227b0187c04e7d2ea1fc"),
		kemID:        0x0020,
		kdf:          HKDFSHA256(),
		aead:         AES128GCM(),
		info:         mustDecodeHex(t, "4f6465206f6e2061204772656369616e2055726e"),
		psk: PSK{
			Key: mustDecodeHex(t, "0247fd33b913760fa1fa51e1892d9f307fbe65eb171e8132c2af18555a738b82"),
			ID:  mustDecodeHex(t, "456e6e796e20447572696e204172616e204d6f726961"),
		},
	})
	if err != nil {
		t.Fatalf("newContext ModePSK: %v", err)
	}
	defer ctx.destroy()
	ctx.mu.Lock()
	gotExpSec := append([]byte(nil), ctx.exporterSecret...)
	gotNonce := append([]byte(nil), ctx.baseNonce[:ctx.nonceLen]...)
	ctx.mu.Unlock()
	if !bytes.Equal(gotExpSec, mustDecodeHex(t, "1a83b75e2a55c7e6113bd383cce52e5e06c5513deaf2031587efc61e9afaf2b5")) {
		t.Fatalf("exporterSecret mismatch")
	}
	if !bytes.Equal(gotNonce, mustDecodeHex(t, "cacaed3281f31e15ce485cf7")) {
		t.Fatalf("baseNonce mismatch")
	}
}

func verifyDeriveKeyPairAndStdlib(t *testing.T, k KEM, ikm []byte) {
	t.Helper()
	sk, err := k.DeriveKeyPair(ikm)
	if err != nil {
		t.Fatalf("%s DeriveKeyPair: %v", k.Name(), err)
	}
	defer sk.Destroy()

	stdK, _ := stdlibKEM(k.ID())
	stdSK, err := stdK.DeriveKeyPair(ikm)
	if err != nil {
		t.Fatalf("%s std DeriveKeyPair: %v", k.Name(), err)
	}
	if !bytes.Equal(sk.PublicKey().Bytes(), stdSK.PublicKey().Bytes()) {
		t.Fatalf("%s DeriveKeyPair public key diverged from Go stdlib crypto/hpke", k.Name())
	}

	fromPK, err := FromStdlibPublicKey(stdSK.PublicKey())
	if err != nil || !fromPK.Equal(sk.PublicKey()) {
		t.Fatalf("%s FromStdlibPublicKey failed: %v", k.Name(), err)
	}
	fromSK, err := FromStdlibPrivateKey(stdSK)
	if err != nil || !fromSK.Equal(sk) {
		t.Fatalf("%s FromStdlibPrivateKey failed: %v", k.Name(), err)
	}
	defer fromSK.Destroy()

	buf := make([]byte, k.PrivateKeySize())
	if err := sk.BytesTo(buf); err != nil {
		t.Fatalf("%s BytesTo: %v", k.Name(), err)
	}
}

func TestDeriveKeyPairAndStdlibInterop(t *testing.T) {
	ikm := bytes.Repeat([]byte{0x33}, 64)
	for _, k := range []KEM{MLKEM768(), MLKEM1024(), MLKEM768P256(), MLKEM1024P384(), XWing()} {
		verifyDeriveKeyPairAndStdlib(t, k, ikm)
	}
	if _, err := MLKEM1024().DeriveKeyPair(ikm[:16]); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("short ikm err = %v, want ErrInvalidInput", err)
	}
}

func TestAppendSealOpenZeroAllocAndInPlace(t *testing.T) {
	if fips140.Enabled() {
		t.Skip("steady-state 0-alloc test targets non-FIPS path")
	}
	sk, err := MLKEM1024P384().GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()

	enc, sender, err := NewSender(sk.PublicKey(), HKDFSHA384(), AES256GCM(), []byte("info"))
	if err != nil {
		t.Fatalf("NewSender: %v", err)
	}
	defer sender.Destroy()
	rec, err := NewRecipient(enc, sk, HKDFSHA384(), AES256GCM(), []byte("info"))
	if err != nil {
		t.Fatalf("NewRecipient: %v", err)
	}
	defer rec.Destroy()

	pt := bytes.Repeat([]byte{0xAB}, 64)
	aad := []byte("aad")
	ctBuf := make([]byte, 0, len(pt)+sender.Overhead())
	ptBuf := make([]byte, 0, len(pt))

	// Exact overlap is allowed for unframed HPKE; inexact overlap is rejected.
	shared := make([]byte, 128)
	copy(shared[1:65], pt)
	if _, err := sender.AppendSeal(shared[:0], aad, shared[1:65]); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("inexact overlap AppendSeal err = %v, want ErrInvalidInput", err)
	}

	allocs := testing.AllocsPerRun(100, func() {
		ct, err := sender.AppendSeal(ctBuf[:0], aad, pt)
		if err != nil {
			t.Fatalf("AppendSeal: %v", err)
		}
		got, err := rec.AppendOpen(ptBuf[:0], aad, ct)
		if err != nil {
			t.Fatalf("AppendOpen: %v", err)
		}
		ctBuf = ct
		ptBuf = got
	})
	if allocs != 0 {
		t.Fatalf("steady-state non-FIPS AppendSeal+AppendOpen allocs = %v, want 0", allocs)
	}
	if !bytes.Equal(ptBuf, pt) {
		t.Fatalf("AppendOpen mismatch")
	}
}

type parityBundle struct {
	sk    *PrivateKey
	stdPK stdhpke.PublicKey
	stdSK stdhpke.PrivateKey
}

func makeParityBundles(t *testing.T) []parityBundle {
	t.Helper()
	kems := []KEM{MLKEM768(), MLKEM1024(), MLKEM768P256(), MLKEM1024P384(), XWing()}
	bundles := make([]parityBundle, len(kems))
	for i, k := range kems {
		sk, err := k.GenerateKey()
		if err != nil {
			t.Fatalf("GenerateKey(%s): %v", k.Name(), err)
		}
		t.Cleanup(sk.Destroy)
		stdPK, err := sk.PublicKey().ToStdlibHPKEKey()
		if err != nil {
			t.Fatalf("ToStdlibHPKEKey pub: %v", err)
		}
		stdSK, err := sk.ToStdlibHPKEKey()
		if err != nil {
			t.Fatalf("ToStdlibHPKEKey priv: %v", err)
		}
		bundles[i] = parityBundle{sk: sk, stdPK: stdPK, stdSK: stdSK}
	}
	return bundles
}

type parityInput struct {
	kdf  KDF
	aead AEAD
	info []byte
	aad  []byte
	msg  []byte
}

func TestStdlibParity10000(t *testing.T) {
	bundles := makeParityBundles(t)
	kdfs := []KDF{HKDFSHA256(), HKDFSHA384(), HKDFSHA512(), SHAKE128(), SHAKE256()}
	aeads := []AEAD{AES256GCM(), ChaCha20Poly1305(), ExportOnly()}

	rounds := 10000
	if testing.Short() {
		rounds = 200
	}
	var info [16]byte
	var aad [12]byte
	var msg [37]byte
	for i := range rounds {
		b := bundles[i%len(bundles)]
		in := parityInput{
			kdf:  kdfs[(i/len(bundles))%len(kdfs)],
			aead: aeads[(i/(len(bundles)*len(kdfs)))%len(aeads)],
			info: info[:], aad: aad[:], msg: msg[:],
		}
		_, _ = rand.Read(info[:])
		_, _ = rand.Read(aad[:])
		_, _ = rand.Read(msg[:])
		verifyOurToStd(t, b, in)
		verifyStdToOur(t, b, in)
	}
}

func verifyOurToStd(t *testing.T, b parityBundle, in parityInput) {
	t.Helper()
	skdf, _ := stdlibKDF(in.kdf.ID())
	saead, _ := stdlibAEAD(in.aead.ID())
	enc, sender, err := NewSender(b.sk.PublicKey(), in.kdf, in.aead, in.info)
	if err != nil {
		t.Fatalf("NewSender: %v", err)
	}
	defer sender.Destroy()
	stdR, err := stdhpke.NewRecipient(enc, b.stdSK, skdf, saead, in.info)
	if err != nil {
		t.Fatalf("std NewRecipient: %v", err)
	}
	assertExportEqual(t, [2]exportFn{sender.Export, stdR.Export}, "parity-ctx", 32)
	if in.aead.isExportOnly() {
		return
	}
	ct, err := sender.Seal(in.aad, in.msg)
	if err != nil {
		t.Fatalf("our Seal: %v", err)
	}
	pt, err := stdR.Open(in.aad, ct)
	if err != nil || !bytes.Equal(pt, in.msg) {
		t.Fatalf("std Open failed: %v", err)
	}
}

func verifyStdToOur(t *testing.T, b parityBundle, in parityInput) {
	t.Helper()
	skdf, _ := stdlibKDF(in.kdf.ID())
	saead, _ := stdlibAEAD(in.aead.ID())
	enc, stdS, err := stdhpke.NewSender(b.stdPK, skdf, saead, in.info)
	if err != nil {
		t.Fatalf("std NewSender: %v", err)
	}
	ourR, err := NewRecipient(enc, b.sk, in.kdf, in.aead, in.info)
	if err != nil {
		t.Fatalf("our NewRecipient: %v", err)
	}
	defer ourR.Destroy()
	assertExportEqual(t, [2]exportFn{stdS.Export, ourR.Export}, "parity-ctx-2", 48)
	if in.aead.isExportOnly() {
		return
	}
	ct, err := stdS.Seal(in.aad, in.msg)
	if err != nil {
		t.Fatalf("std Seal: %v", err)
	}
	pt, err := ourR.Open(in.aad, ct)
	if err != nil || !bytes.Equal(pt, in.msg) {
		t.Fatalf("our Open failed: %v", err)
	}
}

type exportFn func(string, int) ([]byte, error)

func assertExportEqual(t *testing.T, fns [2]exportFn, ctx string, n int) {
	t.Helper()
	a, err := fns[0](ctx, n)
	if err != nil {
		t.Fatalf("Export A: %v", err)
	}
	b, err := fns[1](ctx, n)
	if err != nil || !bytes.Equal(a, b) {
		t.Fatalf("exporter mismatch: %v", err)
	}
}

func TestFIPS140Delegation(t *testing.T) {
	sk, err := MLKEM1024P384().GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()

	enc, sender, err := NewSender(sk.PublicKey(), HKDFSHA384(), ExportOnly(), []byte("fips-test"))
	if err != nil {
		t.Fatalf("NewSender: %v", err)
	}
	defer sender.Destroy()
	r, err := NewRecipient(enc, sk, HKDFSHA384(), ExportOnly(), []byte("fips-test"))
	if err != nil {
		t.Fatalf("NewRecipient: %v", err)
	}
	defer r.Destroy()

	if fips140.Enabled() && (!sender.usesStdlib() || !r.usesStdlib()) {
		t.Fatalf("expected stdlib crypto/hpke delegation when fips140 is enabled")
	}
	assertExportEqual(t, [2]exportFn{sender.Export, r.Export}, "key", 32)
}

func TestModePSKAllKDFsAndValidation(t *testing.T) {
	sk, err := XWing().GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()

	pskKey := make([]byte, 32)
	for i := range pskKey {
		pskKey[i] = byte(i + 1)
	}
	cred := PSK{Key: pskKey, ID: []byte("peer-psk-id")}
	for _, kdf := range []KDF{HKDFSHA256(), HKDFSHA384(), HKDFSHA512(), SHAKE128(), SHAKE256(), TurboSHAKE128(), TurboSHAKE256()} {
		verifyPSKRoundTrip(t, sk, kdf, cred)
	}
	if _, _, err := NewSenderPSK(sk.PublicKey(), SHAKE256(), ExportOnly(), PSK{Key: pskKey[:16], ID: cred.ID}, nil); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("short PSK err = %v, want ErrInvalidInput", err)
	}
	if _, _, err := NewSenderPSK(sk.PublicKey(), SHAKE256(), ExportOnly(), PSK{Key: pskKey, ID: nil}, nil); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("empty pskID err = %v, want ErrInvalidInput", err)
	}
	cred.Destroy()
	if cred.Key != nil || cred.ID != nil {
		t.Fatalf("PSK.Destroy did not clear fields")
	}
}

func verifyPSKRoundTrip(t *testing.T, sk *PrivateKey, kdf KDF, cred PSK) {
	t.Helper()
	ct, err := SealPSK(sk.PublicKey(), kdf, AES256GCM(), cred, []byte("info-binding"), []byte("authenticated via PSK"))
	if err != nil {
		t.Fatalf("SealPSK(%x): %v", kdf.ID(), err)
	}
	pt, err := OpenPSK(sk, kdf, AES256GCM(), cred, []byte("info-binding"), ct)
	if err != nil || string(pt) != "authenticated via PSK" {
		t.Fatalf("OpenPSK(%x): %v", kdf.ID(), err)
	}
	badKey := append([]byte(nil), cred.Key...)
	badKey[0] ^= 0xFF
	if _, err := OpenPSK(sk, kdf, AES256GCM(), PSK{Key: badKey, ID: cred.ID}, []byte("info-binding"), ct); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong PSK(%x) err = %v, want ErrOpenFailed", kdf.ID(), err)
	}
}

func TestPrivateKEMDomainSeparationAndNonceOverflow(t *testing.T) {
	privKEM, err := NewPrivateKEM(KEMDesc{
		ID: 0xFF99, Name: "TestPrivateKEM",
		PublicKeySize: xwing.PublicKeySize, PrivateKeySize: xwing.SeedSize,
		EncSize: xwing.CiphertextSize, SharedSecretSize: xwing.SharedKeySize,
		GenerateKey:   func() (crypto.Decapsulator, error) { return xwing.GenerateKey() },
		NewPublicKey:  func(b []byte) (crypto.Encapsulator, error) { return xwing.NewPublicKey(b) },
		NewPrivateKey: func(b []byte) (crypto.Decapsulator, error) { return xwing.NewPrivateKey(b) },
	})
	if err != nil {
		t.Fatalf("NewPrivateKEM: %v", err)
	}
	if _, err := NewPrivateKEM(KEMDesc{ID: 0x0041, Name: "spoof"}); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("standard ID custom KEM err = %v, want ErrUnsupportedSuite", err)
	}
	verifyPrivateKEMSession(t, privKEM)
}

func verifyPrivateKEMSession(t *testing.T, privKEM KEM) {
	t.Helper()
	sk, err := privKEM.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()
	enc, sender, err := NewSender(sk.PublicKey(), SHAKE256(), AES256GCM(), []byte("priv"))
	if err != nil {
		t.Fatalf("NewSender: %v", err)
	}
	defer sender.Destroy()
	sender.ctx.mu.Lock()
	gotSID := append([]byte(nil), sender.ctx.suiteID...)
	sender.ctx.mu.Unlock()
	if !bytes.HasPrefix(gotSID, []byte(privateSuitePrefix)) {
		t.Fatalf("suiteID = %q, want prefix %q", gotSID, privateSuitePrefix)
	}
	r, err := NewRecipient(enc, sk, SHAKE256(), AES256GCM(), []byte("priv"))
	if err != nil {
		t.Fatalf("NewRecipient: %v", err)
	}
	defer r.Destroy()
	verifySessionSealOpenAndOverflow(t, sender, r)
}

func verifySessionSealOpenAndOverflow(t *testing.T, sender *Sender, r *Recipient) {
	t.Helper()
	ct, err := sender.Seal([]byte("aad"), []byte("payload"))
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	pt, err := r.Open([]byte("aad"), ct)
	if err != nil || string(pt) != "payload" {
		t.Fatalf("Open: %q, %v", pt, err)
	}
	sender.ctx.mu.Lock()
	sender.ctx.seqNum = math.MaxUint64
	sender.ctx.mu.Unlock()
	if _, err := sender.Seal(nil, []byte("x")); !errors.Is(err, pqc.ErrMessageTooLarge) {
		t.Fatalf("overflow Seal err = %v, want ErrMessageTooLarge", err)
	}
	r.ctx.mu.Lock()
	r.ctx.seqNum = math.MaxUint64
	r.ctx.mu.Unlock()
	if _, err := r.Open(nil, ct); !errors.Is(err, pqc.ErrMessageTooLarge) {
		t.Fatalf("overflow Open err = %v, want ErrMessageTooLarge", err)
	}
}

func TestZeroValueAndNilSafety(t *testing.T) {
	var zeroKEM KEM
	if zeroKEM.Name() != "hpke-invalid" {
		t.Fatalf("zero KEM Name = %q", zeroKEM.Name())
	}
	if _, err := zeroKEM.GenerateKey(); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("zero KEM GenerateKey = %v, want ErrUnsupportedSuite", err)
	}
	var zeroSK PrivateKey
	if _, err := zeroSK.Bytes(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PrivateKey.Bytes = %v, want ErrInvalidKey", err)
	}
	if _, err := Open(&zeroSK, HKDFSHA256(), AES256GCM(), nil, []byte("short")); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PrivateKey Open = %v, want ErrInvalidKey", err)
	}
	var zeroSender Sender
	if _, err := zeroSender.Seal(nil, []byte("x")); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero Sender.Seal = %v, want ErrInvalidKey", err)
	}
	var zeroRec Recipient
	if _, err := zeroRec.Open(nil, []byte("x")); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero Recipient.Open = %v, want ErrInvalidKey", err)
	}
	var nilPSK *PSK
	nilPSK.Destroy()
}

func setupHPKEPairForBYOB(t *testing.T) (*Sender, *Recipient) {
	t.Helper()
	sk, err := MLKEM1024().GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	t.Cleanup(sk.Destroy)
	enc, sender, err := NewSender(sk.PublicKey(), HKDFSHA384(), AES256GCM(), []byte("byob-info"))
	if err != nil {
		t.Fatalf("NewSender: %v", err)
	}
	t.Cleanup(sender.Destroy)
	rec, err := NewRecipient(enc, sk, HKDFSHA384(), AES256GCM(), []byte("byob-info"))
	if err != nil {
		t.Fatalf("NewRecipient: %v", err)
	}
	t.Cleanup(rec.Destroy)
	return sender, rec
}

func TestBYOBAliasChecks(t *testing.T) {
	sender, rec := setupHPKEPairForBYOB(t)

	buf := make([]byte, 128)
	copy(buf, "hello byob hpke")
	ct, err := sender.AppendSeal(buf[:0], []byte("aad"), buf[:15])
	if err != nil {
		t.Fatalf("exact in-place AppendSeal: %v", err)
	}
	pt, err := rec.AppendOpen(buf[:0], []byte("aad"), ct)
	if err != nil || string(pt) != "hello byob hpke" {
		t.Fatalf("exact in-place AppendOpen = (%q, %v)", pt, err)
	}

	verifyHPKEBYOBRejections(t, sender, rec, buf)
}

func verifyHPKEBYOBRejections(t *testing.T, sender *Sender, rec *Recipient, buf []byte) {
	t.Helper()
	if _, err := sender.AppendSeal(buf[:0], nil, buf[1:16]); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("inexact plaintext overlap err = %v, want ErrInvalidInput", err)
	}
	if _, err := sender.AppendSeal(buf[:0], buf[4:12], []byte("pt")); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("aad overlap err = %v, want ErrInvalidInput", err)
	}
	validCT, err := sender.Seal([]byte("aad"), []byte("payload"))
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	copy(buf[4:], validCT)
	if _, err := rec.AppendOpen(buf[:0], []byte("aad"), buf[4:4+len(validCT)]); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("inexact ciphertext overlap err = %v, want ErrInvalidInput", err)
	}
	if _, err := rec.AppendOpen(buf[:0], buf[2:5], validCT); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("open aad overlap err = %v, want ErrInvalidInput", err)
	}
	prefixed, err := rec.AppendOpen(append([]byte("PRE:"), make([]byte, 0, 64)...), []byte("aad"), validCT)
	if err != nil || string(prefixed) != "PRE:payload" {
		t.Fatalf("disjoint prefixed AppendOpen = (%q, %v)", prefixed, err)
	}
}

func TestSecurityIntrospection(t *testing.T) {
	verifyKEMSecurity(t)
	verifySessionSecurityCases(t)
	verifyPrivateKEMSecurity(t)
}

func verifyKEMSecurity(t *testing.T) {
	t.Helper()
	var zeroKEM KEM
	if zeroKEM.Security() != (pqc.Security{}) {
		t.Fatalf("zero KEM Security = %+v, want zero", zeroKEM.Security())
	}
	cases := []struct {
		kem  KEM
		cat  pqc.Category
		fips pqc.FIPSMode
		bits int
	}{
		{MLKEM512(), pqc.Category1, pqc.FIPSNone, 128},
		{MLKEM768(), pqc.Category3, pqc.FIPSOnly, 192},
		{MLKEM1024(), pqc.Category5, pqc.FIPSOnly, 256},
		{XWing(), pqc.Category3, pqc.FIPSHybrid, 128},
		{MLKEM768P256(), pqc.Category3, pqc.FIPSDelegated, 128},
		{MLKEM1024P384(), pqc.Category5, pqc.FIPSDelegated, 192},
	}
	for _, tc := range cases {
		sec := tc.kem.Security()
		if sec.Category != tc.cat || sec.FIPS != tc.fips || sec.ClassicalBits != tc.bits || sec.IND != pqc.INDCCA2 {
			t.Fatalf("%s Security = %+v", tc.kem.Name(), sec)
		}
	}
}

type sessionSecurityCase struct {
	name          string
	kem           KEM
	kdf           KDF
	aead          AEAD
	cat           pqc.Category
	classicalBits int
	ind           pqc.INDLevel
	symBits       int
	fips          pqc.FIPSMode
	intCTXT       bool
}

func verifySessionSecurityCases(t *testing.T) {
	t.Helper()
	var zeroSender Sender
	var zeroRec Recipient
	if zeroSender.Security() != (pqc.Security{}) || zeroRec.Security() != (pqc.Security{}) {
		t.Fatalf("zero Sender/Recipient Security must be zero")
	}
	cases := []sessionSecurityCase{
		{"MLKEM1024_HKDF384_AES256", MLKEM1024(), HKDFSHA384(), AES256GCM(), pqc.Category5, 256, pqc.INDCCA3, 256, pqc.FIPSDelegated, true},
		{"MLKEM1024_HKDF256_AES128", MLKEM1024(), HKDFSHA256(), AES128GCM(), pqc.Category1, 128, pqc.INDCCA3, 128, pqc.FIPSDelegated, true},
		{"MLKEM1024_SHAKE128_AES256", MLKEM1024(), SHAKE128(), AES256GCM(), pqc.Category1, 128, pqc.INDCCA3, 256, pqc.FIPSDelegated, true},
		{"MLKEM1024_TurboSHAKE128_AES256", MLKEM1024(), TurboSHAKE128(), AES256GCM(), pqc.Category1, 128, pqc.INDCCA3, 256, pqc.FIPSNone, true},
		{"MLKEM1024_HKDF384_ChaCha", MLKEM1024(), HKDFSHA384(), ChaCha20Poly1305(), pqc.Category5, 256, pqc.INDCCA3, 256, pqc.FIPSNone, true},
		{"MLKEM1024_TurboSHAKE_AES256", MLKEM1024(), TurboSHAKE256(), AES256GCM(), pqc.Category5, 256, pqc.INDCCA3, 256, pqc.FIPSNone, true},
		{"MLKEM1024P384_HKDF384_ExportOnly", MLKEM1024P384(), HKDFSHA384(), ExportOnly(), pqc.Category5, 192, pqc.INDCCA2, 0, pqc.FIPSDelegated, false},
		{"XWing_HKDF256_AES256", XWing(), HKDFSHA256(), AES256GCM(), pqc.Category3, 128, pqc.INDCCA3, 256, pqc.FIPSHybrid, true},
		{"MLKEM512_HKDF256_AES128", MLKEM512(), HKDFSHA256(), AES128GCM(), pqc.Category1, 128, pqc.INDCCA3, 128, pqc.FIPSNone, true},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			checkSessionSecurityCase(t, tc)
		})
	}
}

func assertSessionSecurityMatch(t *testing.T, tc sessionSecurityCase, sec pqc.Security) {
	t.Helper()
	if sec.Category != tc.cat || sec.ClassicalBits != tc.classicalBits || sec.IND != tc.ind || sec.Reject != pqc.RejectExplicit || sec.FIPS != tc.fips {
		t.Fatalf("%s tier/FIPS Security = %+v", tc.name, sec)
	}
	assertSessionSecurityAttrs(t, tc, sec)
}

func assertSessionSecurityAttrs(t *testing.T, tc sessionSecurityCase, sec pqc.Security) {
	t.Helper()
	if sec.SymmetricBits != tc.symBits || sec.CommitBits != 0 || sec.Assumptions&pqc.AssumptionSymmetric == 0 {
		t.Fatalf("%s symmetric/commit Security = %+v", tc.name, sec)
	}
	if sec.Has(pqc.AttrINTCTXT) != tc.intCTXT || sec.Has(pqc.AttrCMT4) {
		t.Fatalf("%s attrs Security = %+v", tc.name, sec)
	}
}

func checkSessionSecurityCase(t *testing.T, tc sessionSecurityCase) {
	t.Helper()
	sk, err := tc.kem.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()
	enc, sender, err := NewSender(sk.PublicKey(), tc.kdf, tc.aead, []byte("sec-info"))
	if err != nil {
		t.Fatalf("NewSender: %v", err)
	}
	defer sender.Destroy()
	rec, err := NewRecipient(enc, sk, tc.kdf, tc.aead, []byte("sec-info"))
	if err != nil {
		t.Fatalf("NewRecipient: %v", err)
	}
	defer rec.Destroy()
	if sender.Security() != rec.Security() {
		t.Fatalf("Sender/Recipient Security mismatch: %+v vs %+v", sender.Security(), rec.Security())
	}
	assertSessionSecurityMatch(t, tc, sender.Security())
}

func newCustomSecPrivateKEM(t *testing.T, customSec pqc.Security) KEM {
	t.Helper()
	privKEM, err := NewPrivateKEM(KEMDesc{
		ID: 0xFF9A, Name: "CustomSecKEM", Security: customSec,
		PublicKeySize: xwing.PublicKeySize, PrivateKeySize: xwing.SeedSize,
		EncSize: xwing.CiphertextSize, SharedSecretSize: xwing.SharedKeySize,
		GenerateKey:   func() (crypto.Decapsulator, error) { return xwing.GenerateKey() },
		NewPublicKey:  func(b []byte) (crypto.Encapsulator, error) { return xwing.NewPublicKey(b) },
		NewPrivateKey: func(b []byte) (crypto.Decapsulator, error) { return xwing.NewPrivateKey(b) },
	})
	if err != nil {
		t.Fatalf("NewPrivateKEM: %v", err)
	}
	if privKEM.Security() != customSec {
		t.Fatalf("privKEM.Security() = %+v, want %+v", privKEM.Security(), customSec)
	}
	return privKEM
}

func verifyPrivateKEMSecurity(t *testing.T) {
	t.Helper()
	customSec := xwing.Security()
	customSec.Status = pqc.StatusProvisional
	privKEM := newCustomSecPrivateKEM(t, customSec)
	sk, err := privKEM.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()
	psk := PSK{Key: bytes.Repeat([]byte{0x42}, 32), ID: []byte("sec-psk")}
	enc, sender, err := NewSenderPSK(sk.PublicKey(), SHAKE256(), AES256GCM(), psk, []byte("info"))
	if err != nil {
		t.Fatalf("NewSenderPSK: %v", err)
	}
	defer sender.Destroy()
	rec, err := NewRecipientPSK(enc, sk, SHAKE256(), AES256GCM(), psk, []byte("info"))
	if err != nil {
		t.Fatalf("NewRecipientPSK: %v", err)
	}
	defer rec.Destroy()
	if sender.Security() != rec.Security() || sender.Security().Status != pqc.StatusProvisional ||
		sender.Security().FIPS != pqc.FIPSHybrid || !sender.Security().Has(pqc.AttrINTCTXT) {
		t.Fatalf("custom PSK Security = %+v", sender.Security())
	}
}
