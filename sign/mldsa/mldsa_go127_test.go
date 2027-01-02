//go:build go1.27

package mldsa_test

import (
	"bytes"
	"crypto"
	"crypto/fips140"
	stdmldsa "crypto/mldsa"
	"crypto/rand"
	"crypto/sha3"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/mldsa"
)

type mldsaParityCase struct {
	p    mldsa.Parameters
	stdP stdmldsa.Parameters
}

func TestMLDSAStdlibAndCleanroomParityAllParams(t *testing.T) {
	cases := []mldsaParityCase{
		{mldsa.MLDSA44(), stdmldsa.MLDSA44()},
		{mldsa.MLDSA65(), stdmldsa.MLDSA65()},
		{mldsa.MLDSA87(), stdmldsa.MLDSA87()},
	}
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte("gosuda.pqc.mldsa.parity.v1"))
	var seed [mldsa.SeedSize]byte

	for _, tc := range cases {
		t.Run(tc.p.String(), func(t *testing.T) {
			for i := range 20 {
				_, _ = xof.Read(seed[:])
				verifyMLDSAParityRound(t, tc, seed[:], i)
			}
		})
	}
}

func mustLoadExpandedMLDSAKey(t *testing.T, p mldsa.Parameters, sk *mldsa.PrivateKey) *mldsa.PrivateKey {
	t.Helper()
	exp, err := sk.ExportExpanded()
	if err != nil {
		t.Fatalf("ExportExpanded: %v", err)
	}
	cleanSK, err := p.ImportExpandedKey(exp)
	if err != nil {
		t.Fatalf("ImportExpandedKey: %v", err)
	}
	return cleanSK
}

func verifyMLDSAParityRound(t *testing.T, tc mldsaParityCase, seed []byte, round int) {
	t.Helper()
	msg := []byte("fips204-parity-message")
	ctxStr := "ctx-parity"
	if round%2 == 0 {
		ctxStr = ""
	}
	stdSK, err := stdmldsa.NewPrivateKey(tc.stdP, seed)
	ourSK, err2 := tc.p.ImportSeed(seed)
	if err != nil || err2 != nil {
		t.Fatalf("ImportSeed: %v / %v", err, err2)
	}
	defer ourSK.Destroy()
	if !bytes.Equal(stdSK.PublicKey().Bytes(), mustExportRaw(t, ourSK.PublicKey())) {
		t.Fatalf("PK mismatch vs Go 1.27 stdlib at round %d", round)
	}
	stdSig, err := stdSK.SignDeterministic(msg, &stdmldsa.Options{Context: ctxStr})
	if err != nil {
		t.Fatalf("stdlib SignDeterministic at round %d: %v", round, err)
	}
	sample := mldsaParitySample{pk: ourSK.PublicKey(), msg: msg, ctx: ctxStr, sig: stdSig}
	compareMLDSAParitySig(t, tc.p, ourSK, sample)
	verifyMLDSAPureAndMu(t, sample, wantExtendedVerifyError(ourSK, nil))
}

func compareMLDSAParitySig(t *testing.T, p mldsa.Parameters, ourSK *mldsa.PrivateKey, s mldsaParitySample) {
	t.Helper()
	if fips140.Enabled() {
		if _, expErr := ourSK.ExportExpanded(); !errors.Is(expErr, pqc.ErrKeyNotExportable) {
			t.Fatalf("FIPS ExportExpanded err = %v, want ErrKeyNotExportable", expErr)
		}
		ourSig, err := ourSK.SignDeterministicWithOptions(s.msg, mldsa.Options{Context: s.ctx})
		if err != nil || !bytes.Equal(s.sig, ourSig) {
			t.Fatalf("FIPS SignDeterministic != Go 1.27 stdlib: %v", err)
		}
		return
	}
	cleanSK := mustLoadExpandedMLDSAKey(t, p, ourSK)
	defer cleanSK.Destroy()
	cleanSig, err := cleanSK.SignDeterministicWithOptions(s.msg, mldsa.Options{Context: s.ctx})
	if err != nil || !bytes.Equal(s.sig, cleanSig) {
		t.Fatalf("cleanroom SignDeterministic != Go 1.27 stdlib: %v", err)
	}
}

type mldsaParitySample struct {
	pk  *mldsa.PublicKey
	msg []byte
	ctx string
	sig []byte
}

func verifyMLDSAPureAndMu(t *testing.T, s mldsaParitySample, wantMuErr error) {
	t.Helper()
	if err := s.pk.VerifyContext(s.msg, s.sig, s.ctx); err != nil {
		t.Fatalf("Verify failed: %v", err)
	}
	var tr [64]byte
	tXof := sha3.NewSHAKE256()
	_, _ = tXof.Write(mustExportRaw(t, s.pk))
	_, _ = tXof.Read(tr[:])
	mXof := sha3.NewSHAKE256()
	_, _ = mXof.Write(tr[:])
	_, _ = mXof.Write([]byte{0x00, byte(len(s.ctx))})
	_, _ = mXof.Write([]byte(s.ctx))
	_, _ = mXof.Write(s.msg)
	var mu [mldsa.MuSize]byte
	_, _ = mXof.Read(mu[:])
	if err := s.pk.VerifyExternalMu(mu[:], s.sig); !errors.Is(err, wantMuErr) {
		t.Fatalf("ExternalMu Verify: err = %v, want %v", err, wantMuErr)
	}
}

func TestMLDSAStdlibCryptoMLDSAMuOption(t *testing.T) {
	sk, err := mldsa.GenerateKey(mldsa.MLDSA65())
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	var mu [mldsa.MuSize]byte
	for i := range mu {
		mu[i] = byte(i + 7)
	}
	sig, err := sk.AsSigner().Sign(rand.Reader, mu[:], crypto.MLDSAMu)
	if err != nil {
		t.Fatalf("Sign(crypto.MLDSAMu): %v", err)
	}
	want := wantExtendedVerifyError(sk, nil)
	if err := sk.PublicKey().VerifyExternalMu(mu[:], sig); !errors.Is(err, want) {
		t.Fatalf("Verify(crypto.MLDSAMu sig): err = %v, want %v", err, want)
	}
	verifySignOptionsMLDSAMu(t, sk, mu[:])
}

func verifySignOptionsMLDSAMu(t *testing.T, sk *mldsa.PrivateKey, mu []byte) {
	t.Helper()
	optsMu := &pqc.SignOptions{Hash: crypto.MLDSAMu}
	sigOpt, err := sk.AsSigner().Sign(rand.Reader, mu, optsMu)
	if err != nil {
		t.Fatalf("Sign(Hash: crypto.MLDSAMu): %v", err)
	}
	want := wantExtendedVerifyError(sk, nil)
	if err := sk.PublicKey().VerifyExternalMu(mu, sigOpt); !errors.Is(err, want) {
		t.Fatalf("Verify(Hash: crypto.MLDSAMu): err = %v, want %v", err, want)
	}
	digest := mustDigest(t, pqc.PreHashSHAKE256, mu)
	if err := sk.PublicKey().VerifyDigest(digest, sigOpt); !errors.Is(err, wantExtendedVerifyError(sk, pqc.ErrInvalidSignature)) {
		t.Fatalf("VerifyDigest on ExternalMu signature: %v", err)
	}
	if _, err := sk.AsSigner().SignMessage(rand.Reader, mu, optsMu); err != nil {
		t.Fatalf("SignMessage(Hash: crypto.MLDSAMu): %v", err)
	}
	if _, err := sk.AsSigner().Sign(rand.Reader, mu, &pqc.SignOptions{Hash: crypto.MLDSAMu, Context: "bad"}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("MLDSAMu+Context err = %v, want ErrInvalidInput", err)
	}
	if _, err := sk.AsSigner().Sign(rand.Reader, mu, &pqc.SignOptions{Hash: crypto.MLDSAMu, PreHash: pqc.PreHashSHA256}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("MLDSAMu+PreHash err = %v, want ErrInvalidInput", err)
	}
}
