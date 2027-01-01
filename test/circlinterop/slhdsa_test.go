package circlinterop_test

import (
	"bytes"
	"crypto"
	"crypto/rand"
	"testing"

	circlslh "github.com/cloudflare/circl/sign/slhdsa"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/slhdsa"
)

type slhdsaInteropCase struct {
	name     string
	params   slhdsa.Parameters
	id       circlslh.ID
	fast     bool
	deterCtx string
	randTest bool
}

type slhdsaKeyBundle struct {
	pqcSK *slhdsa.PrivateKey
	pqcPK *slhdsa.PublicKey
	cPriv circlslh.PrivateKey
	cPub  circlslh.PublicKey
}

func slhdsaCases() []slhdsaInteropCase {
	return []slhdsaInteropCase{
		{"SLH-DSA-SHA2-128s", slhdsa.SLHDSASHA2_128s(), circlslh.SHA2_128s, false, "", true},
		{"SLH-DSA-SHA2-128f", slhdsa.SLHDSASHA2_128f(), circlslh.SHA2_128f, true, "", true},
		{"SLH-DSA-SHAKE-128s", slhdsa.SLHDSASHAKE_128s(), circlslh.SHAKE_128s, false, "slh-shake-128s", false},
		{"SLH-DSA-SHAKE-128f", slhdsa.SLHDSASHAKE_128f(), circlslh.SHAKE_128f, true, "", true},
		{"SLH-DSA-SHA2-192s", slhdsa.SLHDSASHA2_192s(), circlslh.SHA2_192s, false, "", false},
		{"SLH-DSA-SHA2-192f", slhdsa.SLHDSASHA2_192f(), circlslh.SHA2_192f, true, "", true},
		{"SLH-DSA-SHAKE-192s", slhdsa.SLHDSASHAKE_192s(), circlslh.SHAKE_192s, false, "slh-shake-192s", false},
		{"SLH-DSA-SHAKE-192f", slhdsa.SLHDSASHAKE_192f(), circlslh.SHAKE_192f, true, "", true},
		{"SLH-DSA-SHA2-256s", slhdsa.SLHDSASHA2_256s(), circlslh.SHA2_256s, false, "", false},
		{"SLH-DSA-SHA2-256f", slhdsa.SLHDSASHA2_256f(), circlslh.SHA2_256f, true, "", true},
		{"SLH-DSA-SHAKE-256s", slhdsa.SLHDSASHAKE_256s(), circlslh.SHAKE_256s, false, "slh-shake-256s", false},
		{"SLH-DSA-SHAKE-256f", slhdsa.SLHDSASHAKE_256f(), circlslh.SHAKE_256f, true, "", true},
	}
}

func importSLHDSAKeys(t *testing.T, tc slhdsaInteropCase, seed []byte) slhdsaKeyBundle {
	t.Helper()
	pqcSK, err := tc.params.ImportSeed(seed)
	mustOK(t, err, "pqc ImportSeed")
	t.Cleanup(pqcSK.Destroy)

	pqcPubRaw, err := pqcSK.PublicKey().ExportRaw()
	mustOK(t, err, "pqc ExportRaw")
	pqcPrivRaw, err := pqcSK.ExportExpanded()
	mustOK(t, err, "pqc ExportExpanded")
	defer clear(pqcPrivRaw)

	cGenPub, cGenPriv, err := circlslh.GenerateKey(bytes.NewReader(seed), tc.id)
	mustOK(t, err, "circl GenerateKey")

	cGenPubRaw, err := cGenPub.MarshalBinary()
	mustOK(t, err, "circl pub MarshalBinary")
	cGenPrivRaw, err := cGenPriv.MarshalBinary()
	mustOK(t, err, "circl priv MarshalBinary")

	if !bytes.Equal(pqcPubRaw, cGenPubRaw) || !bytes.Equal(pqcPrivRaw, cGenPrivRaw) {
		t.Fatal("key generation mismatch between PQC and CIRCL")
	}

	cPriv := circlslh.PrivateKey{ID: tc.id}
	mustOK(t, cPriv.UnmarshalBinary(pqcPrivRaw), "circl priv UnmarshalBinary")
	cPub := circlslh.PublicKey{ID: tc.id}
	mustOK(t, cPub.UnmarshalBinary(pqcPubRaw), "circl pub UnmarshalBinary")

	pqcPK, err := tc.params.ImportPublicKey(cGenPubRaw)
	mustOK(t, err, "pqc ImportPublicKey")

	return slhdsaKeyBundle{pqcSK: pqcSK, pqcPK: pqcPK, cPriv: cPriv, cPub: cPub}
}

func (kb *slhdsaKeyBundle) assertRejects(t *testing.T, msg []byte, ctxStr string, sig []byte) {
	t.Helper()
	if err := kb.pqcPK.VerifyContext(msg, sig, ctxStr); err == nil {
		t.Fatal("pqc Verify accepted tampered input")
	}
	if circlslh.Verify(&kb.cPub, circlslh.NewMessage(msg), sig, []byte(ctxStr)) {
		t.Fatal("circl Verify accepted tampered input")
	}
}

func verifySLHDSADeterministic(t *testing.T, kb slhdsaKeyBundle, msg []byte, ctxStr string) {
	t.Helper()
	ctxBytes := []byte(ctxStr)

	sigPQC, err := kb.pqcSK.SignDeterministicWithOptions(msg, slhdsa.Options{Context: ctxStr})
	mustOK(t, err, "pqc SignDeterministic")
	sigCircl, err := circlslh.SignDeterministic(&kb.cPriv, circlslh.NewMessage(msg), ctxBytes)
	mustOK(t, err, "circl SignDeterministic")

	if !bytes.Equal(sigPQC, sigCircl) {
		t.Fatalf("deterministic SLH-DSA signature mismatch (ctx=%q)", ctxStr)
	}
	mustOK(t, kb.pqcPK.VerifyContext(msg, sigCircl, ctxStr), "pqc VerifyContext circl deterministic sig")
	if !circlslh.Verify(&kb.cPub, circlslh.NewMessage(msg), sigPQC, ctxBytes) {
		t.Fatal("circl Verify rejected pqc deterministic sig")
	}

	// Tamper rejection parity.
	kb.assertRejects(t, append(bytes.Clone(msg), 0x42), ctxStr, sigPQC)
	kb.assertRejects(t, msg, ctxStr+"!", sigPQC)
	badSig := bytes.Clone(sigPQC)
	badSig[len(badSig)/2] ^= 0x01
	kb.assertRejects(t, msg, ctxStr, badSig)
}

func verifySLHDSARandomized(t *testing.T, kb slhdsaKeyBundle, msg []byte, ctxStr string) {
	t.Helper()
	ctxBytes := []byte(ctxStr)

	sigPQC, err := kb.pqcSK.SignWithOptions(msg, slhdsa.Options{Context: ctxStr})
	mustOK(t, err, "pqc SignWithOptions")
	if !circlslh.Verify(&kb.cPub, circlslh.NewMessage(msg), sigPQC, ctxBytes) {
		t.Fatal("circl Verify rejected pqc randomized sig")
	}

	sigCircl, err := circlslh.SignRandomized(&kb.cPriv, rand.Reader, circlslh.NewMessage(msg), ctxBytes)
	mustOK(t, err, "circl SignRandomized")
	mustOK(t, kb.pqcPK.VerifyContext(msg, sigCircl, ctxStr), "pqc VerifyContext circl randomized sig")
}

func verifySLHDSAPreHashSHA256(t *testing.T, tc slhdsaInteropCase, kb slhdsaKeyBundle, seed, msg []byte, ctxStr string) {
	t.Helper()
	params, err := tc.params.WithPreHash(pqc.PreHashSHA256)
	mustOK(t, err, "pqc WithPreHash")
	sk, err := params.ImportSeed(seed)
	mustOK(t, err, "pqc HashSLH-DSA ImportSeed")
	defer sk.Destroy()
	raw, err := kb.pqcPK.ExportRaw()
	mustOK(t, err, "pqc ExportRaw")
	pk, err := params.ImportPublicKey(raw)
	mustOK(t, err, "pqc HashSLH-DSA ImportPublicKey")
	sigPQC, err := sk.SignDeterministicWithOptions(msg, slhdsa.Options{Context: ctxStr})
	mustOK(t, err, "pqc HashSLH-DSA SignDeterministicWithOptions")

	ph, err := circlslh.NewPreHashWithHash(crypto.SHA256)
	mustOK(t, err, "circl NewPreHashWithHash")
	_, err = ph.Write(msg)
	mustOK(t, err, "circl PreHash Write")
	cMsg, err := ph.BuildMessage()
	mustOK(t, err, "circl PreHash BuildMessage")

	sigCircl, err := circlslh.SignDeterministic(&kb.cPriv, cMsg, []byte(ctxStr))
	mustOK(t, err, "circl HashSLH-DSA SignDeterministic")

	if !bytes.Equal(sigPQC, sigCircl) {
		t.Fatal("HashSLH-DSA SHA-256 deterministic signature mismatch")
	}
	if !circlslh.Verify(&kb.cPub, cMsg, sigPQC, []byte(ctxStr)) {
		t.Fatal("circl Verify rejected pqc HashSLH-DSA signature")
	}
	mustOK(t, pk.VerifyContext(msg, sigCircl, ctxStr), "pqc VerifyContext circl HashSLH-DSA sig")
}

func TestSLHDSAInterop(t *testing.T) {
	t.Parallel()
	for _, tc := range slhdsaCases() {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			seed := deterministicBytes("slhdsa-seed-"+tc.name, 0, tc.params.SeedSize())
			kb := importSLHDSAKeys(t, tc, seed)

			msg := []byte("FIPS 205 SLH-DSA bit-level interop: " + tc.name)
			verifySLHDSADeterministic(t, kb, msg, tc.deterCtx)

			if tc.randTest {
				verifySLHDSARandomized(t, kb, msg, "slhdsa-rand-ctx")
			}
			if tc.fast {
				verifySLHDSADeterministic(t, kb, []byte{}, "non-empty-ctx")
				verifySLHDSAPreHashSHA256(t, tc, kb, seed, msg, "prehash-ctx")
			}
		})
	}
}
