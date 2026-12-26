package psk_test

import (
	"bytes"
	"errors"
	"fmt"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox/psk"
	"gosuda.org/pqc/sealbox"
)

func ExampleSeal() {
	s := psk.SuiteX448MLKEM1024AEGIS256()
	k, err := psk.GeneratePSK(s)
	if err != nil {
		panic(err)
	}
	defer k.Destroy()
	recipSK, err := psk.GenerateRecipientKey(s)
	if err != nil {
		panic(err)
	}
	defer recipSK.Destroy()

	ct, err := psk.Seal(k, recipSK.PublicKey(), []byte("peer-1"), []byte("deniable message"), []byte("aad"))
	if err != nil {
		panic(err)
	}
	pt, err := psk.Open(k, recipSK, []byte("peer-1"), ct, []byte("aad"))
	if err != nil {
		panic(err)
	}
	fmt.Printf("%s\n", pt)
	// Output:
	// deniable message
}

func TestAuthBoxPSKRoundTripIsolationAndFailures(t *testing.T) {
	suites := []psk.Suite{
		psk.SuiteX448MLKEM1024AEGIS256(),
		psk.SuiteP384MLKEM1024AES256GCM(),
	}
	for _, s := range suites {
		t.Run(s.Name(), func(t *testing.T) {
			k1, err := psk.GeneratePSK(s)
			if err != nil {
				t.Fatalf("GeneratePSK: %v", err)
			}
			defer k1.Destroy()
			k2, err := psk.GeneratePSK(s)
			if err != nil {
				t.Fatalf("GeneratePSK k2: %v", err)
			}
			defer k2.Destroy()
			rsk, err := psk.GenerateRecipientKey(s)
			if err != nil {
				t.Fatalf("GenerateRecipientKey: %v", err)
			}
			defer rsk.Destroy()

			k1Parsed := verifyPSKKeyIsolation(t, s, k1, rsk)
			defer k1Parsed.Destroy()
			verifyPSKSealOpenCases(t, pskSealOpenCase{
				s: s, rsk: rsk, k1: k1Parsed, k2: k2,
			})
		})
	}
}

func verifyPSKKeyIsolation(t *testing.T, s psk.Suite, k1 *psk.PSK, rsk *psk.RecipientPrivateKey) *psk.PSK {
	t.Helper()
	k1Parsed := verifyPSKSerialization(t, s, k1)
	verifyPSKCrossSuiteRejection(t, s, rsk)
	return k1Parsed
}

func verifyPSKSerialization(t *testing.T, s psk.Suite, k1 *psk.PSK) *psk.PSK {
	t.Helper()
	var rawBuf [psk.PSKSize]byte
	if err := k1.BytesTo(rawBuf[:]); err != nil {
		t.Fatalf("BytesTo: %v", err)
	}
	rawCopy, err := k1.Bytes()
	if err != nil || !bytes.Equal(rawCopy, rawBuf[:]) {
		t.Fatalf("Bytes mismatch: %v", err)
	}
	pskBin, err := k1.MarshalBinary()
	if err != nil {
		t.Fatalf("k1 MarshalBinary: %v", err)
	}
	k1Parsed, err := s.UnmarshalPSK(pskBin)
	if err != nil || !k1Parsed.Equal(k1) {
		t.Fatalf("UnmarshalPSK: %v", err)
	}
	return k1Parsed
}

func verifyPSKCrossSuiteRejection(t *testing.T, s psk.Suite, rsk *psk.RecipientPrivateKey) {
	t.Helper()
	rpkBin, err := rsk.PublicKey().MarshalBinary()
	if err != nil {
		t.Fatalf("rpk MarshalBinary: %v", err)
	}
	if _, err := sealbox.SuiteX448MLKEM1024AEGIS256().UnmarshalPublicKey(rpkBin); err == nil {
		t.Fatalf("authbox/psk RecipientPublicKey accepted by sealbox")
	}
	if _, err := s.UnmarshalPSK(rpkBin); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("recipPK accepted as PSK: %v", err)
	}
}

type pskSealOpenCase struct {
	s      psk.Suite
	rsk    *psk.RecipientPrivateKey
	k1, k2 *psk.PSK
}

func verifyPSKSealOpenCases(t *testing.T, tc pskSealOpenCase) {
	t.Helper()
	msg := []byte("compact deniable pq payload")
	aad := []byte("psk-aad")
	pskID := []byte("session-psk-01")
	ct, err := psk.Seal(tc.k1, tc.rsk.PublicKey(), pskID, msg, aad)
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	if overhead := len(ct) - len(msg); overhead != tc.s.SealOverhead() {
		t.Fatalf("overhead = %d bytes, want %d", overhead, tc.s.SealOverhead())
	}
	pt, err := psk.Open(tc.k1, tc.rsk, pskID, ct, aad)
	if err != nil || !bytes.Equal(pt, msg) {
		t.Fatalf("Open: %v", err)
	}
	if _, err := psk.Open(tc.k2, tc.rsk, pskID, ct, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong PSK err = %v, want ErrOpenFailed", err)
	}
	if _, err := psk.Open(tc.k1, tc.rsk, []byte("other-id"), ct, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong pskID err = %v, want ErrOpenFailed", err)
	}
	if _, err := psk.Seal(tc.k1, tc.rsk.PublicKey(), nil, msg, aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("empty pskID err = %v, want ErrInvalidInput", err)
	}
}

func TestZeroValueAndNilSafety(t *testing.T) {
	var zeroSuite psk.Suite
	if zeroSuite.Name() != "psk-invalid" || zeroSuite.SealOverhead() != 0 {
		t.Fatalf("zero Suite unexpected: %q %d", zeroSuite.Name(), zeroSuite.SealOverhead())
	}
	var zeroPSK psk.PSK
	if _, err := psk.Seal(&zeroPSK, nil, []byte("id"), []byte("x"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PSK Seal = %v, want ErrInvalidKey", err)
	}
	deadPSK, _ := psk.GeneratePSK(psk.SuiteX448MLKEM1024AEGIS256())
	deadPSK.Destroy()
	if _, err := psk.Open(deadPSK, nil, []byte("id"), []byte("short"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed PSK Open = %v, want ErrKeyDestroyed", err)
	}
}
