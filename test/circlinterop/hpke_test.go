package circlinterop_test

import (
	"bytes"
	"crypto/rand"
	"testing"

	circlhpke "github.com/cloudflare/circl/hpke"
	"github.com/cloudflare/circl/kem"

	"gosuda.org/pqc/hpke"
	"gosuda.org/pqc/kem/hybrid/xwing"
)

type hpkeKDFPair struct {
	name  string
	pqc   hpke.KDF
	circl circlhpke.KDF
}

type hpkeAEADPair struct {
	name  string
	pqc   hpke.AEAD
	circl circlhpke.AEAD
}

type hpkeSuitePair struct {
	name       string
	pqcKDF     hpke.KDF
	pqcAEAD    hpke.AEAD
	circlSuite circlhpke.Suite
}

type hpkeKeyBundle struct {
	pqcSK   *hpke.PrivateKey
	pqcPK   *hpke.PublicKey
	circlSK kem.PrivateKey
	circlPK kem.PublicKey
}

type hpkeRunArgs struct {
	sp   hpkeSuitePair
	keys hpkeKeyBundle
	info []byte
	psk  *hpke.PSK
}

type hpkeMsg struct {
	aad []byte
	pt  []byte
}

func hpkeXWingSuites() []hpkeSuitePair {
	kdfs := []hpkeKDFPair{
		{"HKDF-SHA256", hpke.HKDFSHA256(), circlhpke.KDF_HKDF_SHA256},
		{"HKDF-SHA384", hpke.HKDFSHA384(), circlhpke.KDF_HKDF_SHA384},
		{"HKDF-SHA512", hpke.HKDFSHA512(), circlhpke.KDF_HKDF_SHA512},
	}
	aeads := []hpkeAEADPair{
		{"AES-128-GCM", hpke.AES128GCM(), circlhpke.AEAD_AES128GCM},
		{"AES-256-GCM", hpke.AES256GCM(), circlhpke.AEAD_AES256GCM},
		{"ChaCha20Poly1305", hpke.ChaCha20Poly1305(), circlhpke.AEAD_ChaCha20Poly1305},
	}
	out := make([]hpkeSuitePair, 0, len(kdfs)*len(aeads))
	for _, k := range kdfs {
		for _, a := range aeads {
			out = append(out, hpkeSuitePair{
				name:       "XWing/" + k.name + "/" + a.name,
				pqcKDF:     k.pqc,
				pqcAEAD:    a.pqc,
				circlSuite: circlhpke.NewSuite(circlhpke.KEM_XWING, k.circl, a.circl),
			})
		}
	}
	return out
}

func importHPKEXWingKeys(t *testing.T, seed []byte) hpkeKeyBundle {
	t.Helper()
	// Import raw 32-byte X-Wing seed directly on both sides rather than DeriveKeyPair
	// because CIRCL's genericNoAuthKEM.DeriveKeyPair adds an extra SHAKE256 pass.
	pqcSK, err := hpke.XWing().NewPrivateKey(seed)
	mustOK(t, err, "pqc hpke NewPrivateKey")

	rawPK := pqcSK.PublicKey().Bytes()
	rawSK, err := pqcSK.Bytes()
	mustOK(t, err, "pqc hpke PrivateKey.Bytes")

	scheme := circlhpke.KEM_XWING.Scheme()
	cPK, err := scheme.UnmarshalBinaryPublicKey(rawPK)
	mustOK(t, err, "circl UnmarshalBinaryPublicKey")
	cSK, err := scheme.UnmarshalBinaryPrivateKey(rawSK)
	mustOK(t, err, "circl UnmarshalBinaryPrivateKey")

	cPKRoundTrip, err := cPK.MarshalBinary()
	mustOK(t, err, "circl PK MarshalBinary")
	cSKRoundTrip, err := cSK.MarshalBinary()
	mustOK(t, err, "circl SK MarshalBinary")
	if !bytes.Equal(cPKRoundTrip, rawPK) || !bytes.Equal(cSKRoundTrip, rawSK) {
		pqcSK.Destroy()
		t.Fatal("circl HPKE raw key round-trip mismatch")
	}

	return hpkeKeyBundle{
		pqcSK:   pqcSK,
		pqcPK:   pqcSK.PublicKey(),
		circlSK: cSK,
		circlPK: cPK,
	}
}

func hpkeTestMessages() []hpkeMsg {
	return []hpkeMsg{
		{aad: nil, pt: []byte{}},
		{aad: []byte("seq-1-aad"), pt: []byte("first HPKE message")},
		{aad: []byte{}, pt: deterministicBytes("hpke-pt-2", 2, 257)},
		{aad: deterministicBytes("hpke-aad-3", 3, 64), pt: deterministicBytes("hpke-pt-3", 3, 1024)},
	}
}

func verifyHPKEExports(t *testing.T, pqcExport func(string, int) ([]byte, error), circlCtx circlhpke.Context) {
	t.Helper()
	cases := []struct {
		ctx string
		len uint16
	}{
		{"", 0},
		{"", 32},
		{"exporter-context-alpha", 16},
		{"exporter-context-beta", 64},
	}
	for _, tc := range cases {
		gotPQC, err := pqcExport(tc.ctx, int(tc.len))
		mustOK(t, err, "pqc Export")
		gotCircl := circlCtx.Export([]byte(tc.ctx), uint(tc.len))
		if !bytes.Equal(gotPQC, gotCircl) {
			t.Fatalf("Export(%q, %d) mismatch\npqc:   %x\ncircl: %x", tc.ctx, tc.len, gotPQC, gotCircl)
		}
	}
}

func openPQCSender(t *testing.T, args hpkeRunArgs) ([]byte, *hpke.Sender) {
	t.Helper()
	if args.psk == nil {
		enc, s, err := hpke.NewSender(args.keys.pqcPK, args.sp.pqcKDF, args.sp.pqcAEAD, args.info)
		mustOK(t, err, "pqc NewSender")
		return enc, s
	}
	enc, s, err := hpke.NewSenderPSK(args.keys.pqcPK, args.sp.pqcKDF, args.sp.pqcAEAD, *args.psk, args.info)
	mustOK(t, err, "pqc NewSenderPSK")
	return enc, s
}

func openCirclOpener(t *testing.T, args hpkeRunArgs, enc []byte) circlhpke.Opener {
	t.Helper()
	receiver, err := args.sp.circlSuite.NewReceiver(args.keys.circlSK, args.info)
	mustOK(t, err, "circl NewReceiver")
	if args.psk == nil {
		opener, err := receiver.Setup(enc)
		mustOK(t, err, "circl Receiver.Setup")
		return opener
	}
	opener, err := receiver.SetupPSK(enc, args.psk.Key, args.psk.ID)
	mustOK(t, err, "circl Receiver.SetupPSK")
	return opener
}

func verifyPQCSenderToCirclReceiver(t *testing.T, args hpkeRunArgs) {
	t.Helper()
	enc, sender := openPQCSender(t, args)
	defer sender.Destroy()
	opener := openCirclOpener(t, args, enc)

	for i, m := range hpkeTestMessages() {
		ct, err := sender.Seal(m.aad, m.pt)
		mustOK(t, err, "pqc Seal")
		if _, err := opener.Open(ct, append(bytes.Clone(m.aad), 0xFF)); err == nil {
			t.Fatalf("msg %d circl Open accepted wrong AAD", i)
		}
		pt, err := opener.Open(ct, m.aad)
		mustOK(t, err, "circl Open")
		if !bytes.Equal(pt, m.pt) {
			t.Fatalf("msg %d plaintext mismatch", i)
		}
	}

	verifyHPKEExports(t, sender.Export, opener)

	if args.psk != nil {
		badArgs := args
		badKey := bytes.Clone(args.psk.Key)
		badKey[0] ^= 0x01
		badArgs.psk = &hpke.PSK{Key: badKey, ID: args.psk.ID}
		badOpener := openCirclOpener(t, badArgs, enc)
		ct, err := sender.Seal([]byte("check"), []byte("payload"))
		mustOK(t, err, "pqc Seal(badPSK check)")
		if _, err := badOpener.Open(ct, []byte("check")); err == nil {
			t.Fatal("circl Open unexpectedly succeeded with wrong PSK")
		}
	}
}

func openCirclSealer(t *testing.T, args hpkeRunArgs) ([]byte, circlhpke.Sealer) {
	t.Helper()
	sender, err := args.sp.circlSuite.NewSender(args.keys.circlPK, args.info)
	mustOK(t, err, "circl NewSender")
	if args.psk == nil {
		enc, sealer, err := sender.Setup(rand.Reader)
		mustOK(t, err, "circl Sender.Setup")
		return enc, sealer
	}
	enc, sealer, err := sender.SetupPSK(rand.Reader, args.psk.Key, args.psk.ID)
	mustOK(t, err, "circl Sender.SetupPSK")
	return enc, sealer
}

func openPQCRecipient(t *testing.T, args hpkeRunArgs, enc []byte) *hpke.Recipient {
	t.Helper()
	if args.psk == nil {
		r, err := hpke.NewRecipient(enc, args.keys.pqcSK, args.sp.pqcKDF, args.sp.pqcAEAD, args.info)
		mustOK(t, err, "pqc NewRecipient")
		return r
	}
	r, err := hpke.NewRecipientPSK(enc, args.keys.pqcSK, args.sp.pqcKDF, args.sp.pqcAEAD, *args.psk, args.info)
	mustOK(t, err, "pqc NewRecipientPSK")
	return r
}

func verifyCirclSenderToPQCReceiver(t *testing.T, args hpkeRunArgs) {
	t.Helper()
	enc, sealer := openCirclSealer(t, args)
	recipient := openPQCRecipient(t, args, enc)
	defer recipient.Destroy()

	for i, m := range hpkeTestMessages() {
		ct, err := sealer.Seal(m.pt, m.aad)
		mustOK(t, err, "circl Seal")
		badCT := bytes.Clone(ct)
		badCT[len(badCT)-1] ^= 0x01
		if _, err := recipient.Open(m.aad, badCT); err == nil {
			t.Fatalf("msg %d pqc Open accepted corrupted ciphertext", i)
		}
		pt, err := recipient.Open(m.aad, ct)
		mustOK(t, err, "pqc Open")
		if !bytes.Equal(pt, m.pt) {
			t.Fatalf("msg %d plaintext mismatch", i)
		}
	}

	verifyHPKEExports(t, recipient.Export, sealer)

	if args.psk != nil {
		badArgs := args
		badKey := bytes.Clone(args.psk.Key)
		badKey[0] ^= 0x01
		badArgs.psk = &hpke.PSK{Key: badKey, ID: args.psk.ID}
		badRecip := openPQCRecipient(t, badArgs, enc)
		defer badRecip.Destroy()
		ct, err := sealer.Seal([]byte("payload"), []byte("check"))
		mustOK(t, err, "circl Seal(badPSK check)")
		if _, err := badRecip.Open([]byte("check"), ct); err == nil {
			t.Fatal("pqc Open unexpectedly succeeded with wrong PSK")
		}
	}
}

func TestHPKEXWingInterop(t *testing.T) {
	t.Parallel()
	infos := [][]byte{nil, []byte("circl-hpke-xwing-interop-info")}
	psk := &hpke.PSK{
		Key: deterministicBytes("hpke-psk-key", 0, 32),
		ID:  []byte("circl-interop-psk-id"),
	}

	for idx, sp := range hpkeXWingSuites() {
		t.Run(sp.name, func(t *testing.T) {
			t.Parallel()
			seed := deterministicBytes("hpke-xwing-seed", uint64(idx), xwing.SeedSize)
			keys := importHPKEXWingKeys(t, seed)
			defer keys.pqcSK.Destroy()

			for _, info := range infos {
				baseArgs := hpkeRunArgs{sp: sp, keys: keys, info: info}
				pskArgs := hpkeRunArgs{sp: sp, keys: keys, info: info, psk: psk}
				verifyPQCSenderToCirclReceiver(t, baseArgs)
				verifyCirclSenderToPQCReceiver(t, baseArgs)
				verifyPQCSenderToCirclReceiver(t, pskArgs)
				verifyCirclSenderToPQCReceiver(t, pskArgs)
			}
		})
	}
}
