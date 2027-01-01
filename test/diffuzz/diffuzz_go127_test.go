//go:build go1.27

package diffuzz_test

import (
	"bytes"
	"crypto/fips140"
	stdmldsa "crypto/mldsa"
	"crypto/sha3"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/mldsa"
)

type mldsaDiffRound struct {
	p     mldsa.Parameters
	stdP  stdmldsa.Parameters
	seed  []byte
	msg   []byte
	round int
}

func TestDiffMLDSAStdlibAllParams(t *testing.T) {
	cases := []struct {
		p    mldsa.Parameters
		stdP stdmldsa.Parameters
	}{
		{mldsa.MLDSA44(), stdmldsa.MLDSA44()},
		{mldsa.MLDSA65(), stdmldsa.MLDSA65()},
		{mldsa.MLDSA87(), stdmldsa.MLDSA87()},
	}
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte("gosuda.pqc.diffuzz.mldsa.v1"))
	var seed [mldsa.SeedSize]byte
	var msg [48]byte

	perParam := 3334
	if testing.Short() {
		perParam = 25
	}
	for _, tc := range cases {
		t.Run(tc.p.String(), func(t *testing.T) {
			for round := range perParam {
				_, _ = xof.Read(seed[:])
				_, _ = xof.Read(msg[:])
				checkMLDSADiffRound(t, mldsaDiffRound{
					p: tc.p, stdP: tc.stdP, seed: seed[:], msg: msg[:], round: round,
				})
			}
		})
	}
}

func checkMLDSADiffRound(t *testing.T, r mldsaDiffRound) {
	t.Helper()
	stdSK, err := stdmldsa.NewPrivateKey(r.stdP, r.seed)
	if err != nil {
		t.Fatal(err)
	}
	ourSK, err := r.p.ImportSeed(r.seed)
	if err != nil {
		t.Fatal(err)
	}
	defer ourSK.Destroy()
	if !bytes.Equal(stdSK.PublicKey().Bytes(), exportPublic(t, ourSK.PublicKey())) {
		t.Fatalf("round %d %s PK mismatch vs stdlib", r.round, r.p)
	}
	checkMLDSADiffSignVerify(t, r, stdSK, ourSK)
}

func mldsaDiffSigner(t *testing.T, r mldsaDiffRound, ourSK *mldsa.PrivateKey) *mldsa.PrivateKey {
	t.Helper()
	if fips140.Enabled() {
		if _, err := ourSK.ExportExpanded(); !errors.Is(err, pqc.ErrKeyNotExportable) {
			t.Fatalf("round %d %s FIPS ExportExpanded err = %v, want ErrKeyNotExportable", r.round, r.p, err)
		}
		return ourSK
	}
	exp, err := ourSK.ExportExpanded()
	if err != nil {
		t.Fatal(err)
	}
	cleanSK, err := r.p.ImportExpandedKey(exp)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(cleanSK.Destroy)
	return cleanSK
}

func checkMLDSADiffSignVerify(t *testing.T, r mldsaDiffRound, stdSK *stdmldsa.PrivateKey, ourSK *mldsa.PrivateKey) {
	t.Helper()
	ctxStr := ""
	if r.round%2 == 1 {
		ctxStr = "diffuzz-mldsa-ctx"
	}
	signSK := mldsaDiffSigner(t, r, ourSK)
	stdSig, err := stdSK.SignDeterministic(r.msg, &stdmldsa.Options{Context: ctxStr})
	ourSig, err2 := signSK.SignDeterministicWithOptions(r.msg, mldsa.Options{Context: ctxStr})
	if err != nil || err2 != nil || !bytes.Equal(stdSig, ourSig) {
		t.Fatalf("round %d %s SignDeterministic divergence vs stdlib: %v / %v", r.round, r.p, err, err2)
	}
	if err := ourSK.PublicKey().VerifyContext(r.msg, stdSig, ctxStr); err != nil {
		t.Fatalf("round %d %s Verify failed: %v", r.round, r.p, err)
	}
	if err := stdmldsa.Verify(stdSK.PublicKey(), r.msg, ourSig, &stdmldsa.Options{Context: ctxStr}); err != nil {
		t.Fatalf("round %d %s stdlib Verify(ourSig) failed: %v", r.round, r.p, err)
	}
}
