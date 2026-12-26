package suite_test

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/conservative/suite"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/sealbox"
)

func ExampleSuites() {
	reg := registry.NewTier1()
	if err := reg.Add(suite.Suites()...); err != nil {
		panic(err)
	}
	s, ok := reg.LookupSealBox(pqc.SuiteSealBoxX448MLKEM1024HQC5)
	fmt.Println(ok, s.Name())
	// Output:
	// true SealBox-X448-MLKEM1024-HQC5-AEGIS256-CMT
}

func TestTier2SealBoxSuitesAndProvisionalFlags(t *testing.T) {
	cases := []struct {
		s           sealbox.Suite
		provisional bool
		slow        bool
	}{
		{suite.SealBoxX448MLKEM1024HQC5(), true, false},
		{suite.SealBoxX448SNTRUP1013HQC5(), true, false},
		{suite.SealBoxX448Frodo976(), false, false},
		{suite.SealBoxX448SNTRUP761Frodo976(), false, false},
		{suite.SealBoxX448McEliece460896(), false, true},
	}
	for _, tc := range cases {
		t.Run(tc.s.Name(), func(t *testing.T) {
			if tc.slow && testing.Short() {
				t.Skip("skipping McEliece-460896 keygen in -short mode")
			}
			verifyTier2SealBoxSuite(t, tc.s, tc.provisional)
		})
	}
}

func verifyTier2SealBoxSuite(t *testing.T, s sealbox.Suite, provisional bool) {
	t.Helper()
	sk, err := sealbox.GenerateKey(s)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()

	ct, err := sealbox.Seal(sk.PublicKey(), []byte("conservative payload"), []byte("aad"))
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	if len(ct)-len("conservative payload") != s.SealOverhead() {
		t.Fatalf("overhead = %d, want %d", len(ct)-len("conservative payload"), s.SealOverhead())
	}
	if provisional {
		verifyProvisionalFlag(t, sk, ct)
	}
	pt, err := sealbox.Open(sk, ct, []byte("aad"))
	if err != nil || string(pt) != "conservative payload" {
		t.Fatalf("Open: %q, %v", pt, err)
	}
	if s.ID() == pqc.SuiteSealBoxX448MLKEM1024HQC5 || s.ID() == pqc.SuiteSealBoxX448Frodo976 {
		verifyTier2Stream(t, sk)
	}
}

func verifyProvisionalFlag(t *testing.T, sk *sealbox.PrivateKey, ct []byte) {
	t.Helper()
	if ct[8]&byte(pqc.FlagProvisionalSpec) == 0 {
		t.Fatalf("expected FlagProvisionalSpec bit set in header flags %#x", ct[8])
	}
	stripped := append([]byte(nil), ct...)
	stripped[8] &^= byte(pqc.FlagProvisionalSpec)
	if _, err := sealbox.Open(sk, stripped, []byte("aad")); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("stripped FlagProvisionalSpec err = %v, want ErrOpenFailed", err)
	}
}

func verifyTier2Stream(t *testing.T, sk *sealbox.PrivateKey) {
	t.Helper()
	var buf bytes.Buffer
	sw, err := sealbox.NewStreamWriter(&buf, sk.PublicKey(), []byte("st"), &sealbox.StreamOptions{ChunkSize: 1024})
	if err != nil {
		t.Fatalf("NewStreamWriter: %v", err)
	}
	payload := bytes.Repeat([]byte("Q"), 2500)
	if _, err := sw.Write(payload); err != nil {
		t.Fatalf("Write: %v", err)
	}
	if err := sw.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	sr, err := sealbox.NewStreamReader(bytes.NewReader(buf.Bytes()), sk, []byte("st"))
	if err != nil {
		t.Fatalf("NewStreamReader: %v", err)
	}
	got, err := io.ReadAll(sr)
	if err != nil || !bytes.Equal(got, payload) {
		t.Fatalf("stream mismatch: %v", err)
	}
}

func TestTier2AuthBoxAndRegistryIntegration(t *testing.T) {
	reg := registry.NewTier1()
	if err := reg.Add(suite.Suites()...); err != nil {
		t.Fatalf("reg.Add: %v", err)
	}
	for _, id := range []pqc.SuiteID{
		pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024HQC5,
		pqc.SuiteAuthBoxMLDSA87Ed448X448SNTRUP1013HQC5,
	} {
		verifyTier2AuthBoxSuite(t, reg, id)
	}
}

func verifyTier2AuthBoxSuite(t *testing.T, reg *registry.Registry, id pqc.SuiteID) {
	t.Helper()
	s, ok := reg.LookupAuthBox(id)
	if !ok {
		t.Fatalf("suite %#04x missing from registry", uint16(id))
	}
	aliceSK, err := authbox.GenerateSigningKey(s)
	if err != nil {
		t.Fatalf("GenerateSigningKey: %v", err)
	}
	defer aliceSK.Destroy()
	bobSK, err := authbox.GenerateRecipientKey(s)
	if err != nil {
		t.Fatalf("GenerateRecipientKey: %v", err)
	}
	defer bobSK.Destroy()

	ct, err := authbox.Seal(aliceSK, bobSK.PublicKey(), []byte("flagship 3-way cat5 authbox"), []byte("aad"))
	if err != nil {
		t.Fatalf("authbox.Seal: %v", err)
	}
	if ct[8]&byte(pqc.FlagProvisionalSpec) == 0 {
		t.Fatalf("expected FlagProvisionalSpec set on suite %#04x", uint16(id))
	}
	pt, err := authbox.Open(aliceSK.VerifyKey(), bobSK, ct, []byte("aad"))
	if err != nil || string(pt) != "flagship 3-way cat5 authbox" {
		t.Fatalf("authbox.Open: %q, %v", pt, err)
	}
}
