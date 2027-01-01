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
