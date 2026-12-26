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
	"gosuda.org/pqc/hpke"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/sealbox"
)

func ExampleSuites() {
	reg := registry.NewTier1()
	if err := reg.Add(suite.Suites()...); err != nil {
		panic(err)
	}
	s, ok := reg.LookupSealBox(pqc.SuiteSealBoxSNTRUP761HQC192Draft2025)
	fmt.Println(ok, s.Name())
	// Output:
	// true SealBox-SNTRUP761-HQC192Draft2025-X448-SHAKE256-AEGIS256-CMT
}

func TestTier2SealBoxSuitesAndProvisionalFlags(t *testing.T) {
	cases := []struct {
		s           sealbox.Suite
		provisional bool
	}{
		{suite.SealBoxFrodo976X448AEGIS(), false},
		{suite.SealBoxSNTRUP761Frodo976X448AEGIS(), false},
		{suite.SealBoxSNTRUP761HQC192Draft2025X448(), true},
		{suite.SealBoxSNTRUP1013HQC256Draft2025X448(), true},
		{suite.SealBoxSNTRUP1277HQC256Draft2025X448(), true},
	}
	for _, tc := range cases {
		t.Run(tc.s.Name(), func(t *testing.T) {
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
	if provisional {
		verifyProvisionalFlag(t, sk, ct)
	}
	pt, err := sealbox.Open(sk, ct, []byte("aad"))
	if err != nil || string(pt) != "conservative payload" {
		t.Fatalf("Open: %q, %v", pt, err)
	}
	if s.ID() == pqc.SuiteSealBoxSNTRUP761HQC192Draft2025 || s.ID() == pqc.SuiteSealBoxFrodo976X448AEGIS {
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
	s, ok := reg.LookupAuthBox(pqc.SuiteAuthBoxSNTRUP761HQC192Draft2025)
	if !ok {
		t.Fatalf("suite 0x8201 missing from registry")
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

	ct, err := authbox.Seal(aliceSK, bobSK.PublicKey(), []byte("flagship 3-way authbox"), []byte("aad"))
	if err != nil {
		t.Fatalf("authbox.Seal: %v", err)
	}
	if ct[8]&byte(pqc.FlagProvisionalSpec) == 0 {
		t.Fatalf("expected FlagProvisionalSpec set on suite 0x8201")
	}
	pt, err := authbox.Open(aliceSK.VerifyKey(), bobSK, ct, []byte("aad"))
	if err != nil || string(pt) != "flagship 3-way authbox" {
		t.Fatalf("authbox.Open: %q, %v", pt, err)
	}
}

func TestTier2PrivateHPKEKEMMcEliece(t *testing.T) {
	if testing.Short() {
		t.Skip("skipping McEliece-460896 keygen in -short mode")
	}
	kem := suite.KEMMcEliece460896X448()
	sk, err := kem.GenerateKey()
	if err != nil {
		t.Fatalf("McEliece GenerateKey: %v", err)
	}
	defer sk.Destroy()
	s := hpke.Suite{KDF: hpke.SHAKE256(), AEAD: hpke.AES256GCM()}
	ct, err := s.Seal(sk.PublicKey(), []byte("mc-info"), []byte("mceliece hpke"))
	if err != nil {
		t.Fatalf("hpke.Seal: %v", err)
	}
	pt, err := s.Open(sk, []byte("mc-info"), ct)
	if err != nil || string(pt) != "mceliece hpke" {
		t.Fatalf("hpke.Open: %q, %v", pt, err)
	}
}
