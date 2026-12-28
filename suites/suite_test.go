package suites_test

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/sealbox"
	"gosuda.org/pqc/suites"
)

func ExampleAll() {
	reg := registry.NewDefault()
	if err := reg.Add(suites.All()...); err != nil {
		panic(err)
	}
	s, ok := reg.LookupSealBox(pqc.SuiteSealBoxX448MLKEM1024HQC5)
	fmt.Println(ok, s.Name())
	// Output:
	// true SealBox-X448-MLKEM1024-HQC5-AEGIS256-CMT
}

func TestSealBoxPresets(t *testing.T) {
	cases := []struct {
		s    sealbox.Suite
		slow bool
	}{
		{suites.SealBoxNonNIST(), false},
		{suites.SealBoxConservative(), false},
		{suites.SealBoxSNTRUP1277HQC5(), false},
		{suites.SealBoxFrodo976(), false},
		{suites.SealBoxSNTRUP761Frodo976(), false},
		{suites.SealBoxMcEliece460896(), true},
	}
	for _, tc := range cases {
		t.Run(tc.s.Name(), func(t *testing.T) {
			if tc.slow && testing.Short() {
				t.Skip("skipping McEliece-460896 keygen in -short mode")
			}
			verifySealBoxPreset(t, tc.s)
		})
	}
}

type wantPacketHeader struct {
	family pqc.Family
	mode   pqc.Mode
	id     pqc.SuiteID
}

func assertPacketHeader(t *testing.T, ct []byte, want wantPacketHeader) {
	t.Helper()
	info, err := pqc.InspectPacket(ct)
	if err != nil {
		t.Fatalf("InspectPacket: %v", err)
	}
	if info.Version != pqc.WireVersion || info.Family != want.family || info.Mode != want.mode || info.SuiteID != want.id {
		t.Fatalf("InspectPacket = %+v, want ver=%d family=%d mode=%d id=%#04x",
			info, pqc.WireVersion, want.family, want.mode, uint16(want.id))
	}
}

func verifySealBoxPreset(t *testing.T, s sealbox.Suite) {
	t.Helper()
	spec := s.Spec()
	if s.Security() != spec.Security {
		t.Fatalf("Security() mismatch for %s", s.Name())
	}
	sk, err := s.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()

	ct, err := sk.PublicKey().Seal([]byte("conservative payload"), []byte("aad"))
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	wantOverhead := 2 + spec.EncOrSaltSize + spec.TagSize
	if got := len(ct) - len("conservative payload"); got != wantOverhead {
		t.Fatalf("overhead = %d, want %d", got, wantOverhead)
	}
	assertPacketHeader(t, ct, wantPacketHeader{pqc.FamilySealBox, pqc.ModeSingle, s.ID()})
	pt, err := sk.Open(ct, []byte("aad"))
	if err != nil || string(pt) != "conservative payload" {
		t.Fatalf("Open: %q, %v", pt, err)
	}
	verifySealBoxExtraModes(t, s.ID(), sk, ct)
}

func verifySealBoxExtraModes(t *testing.T, id pqc.SuiteID, sk *sealbox.PrivateKey, anonCT []byte) {
	t.Helper()
	if id == pqc.SuiteSealBoxX448SNTRUP1277AEGIS256 || id == pqc.SuiteSealBoxX448MLKEM1024HQC5 {
		verifySealBoxPSK(t, sk, anonCT)
	}
	if id == pqc.SuiteSealBoxX448MLKEM1024HQC5 || id == pqc.SuiteSealBoxX448Frodo976 {
		verifySealBoxStream(t, sk)
	}
}

func verifySealBoxPSK(t *testing.T, sk *sealbox.PrivateKey, anonCT []byte) {
	t.Helper()
	psk, err := sealbox.GeneratePSK()
	if err != nil {
		t.Fatalf("GeneratePSK: %v", err)
	}
	defer psk.Destroy()

	ct, err := sk.PublicKey().SealWithPSK(psk, []byte("psk payload"), []byte("aad"))
	if err != nil {
		t.Fatalf("SealWithPSK: %v", err)
	}
	assertPacketHeader(t, ct, wantPacketHeader{pqc.FamilySealBox, pqc.ModeSinglePSK, sk.PublicKey().Suite().ID()})
	pt, err := sk.OpenWithPSK(psk, ct, []byte("aad"))
	if err != nil || string(pt) != "psk payload" {
		t.Fatalf("OpenWithPSK: %q, %v", pt, err)
	}
	verifySealBoxPSKCrossModeReject(t, sk, psk, [2][]byte{ct, anonCT})
}

func verifySealBoxPSKCrossModeReject(t *testing.T, sk *sealbox.PrivateKey, psk *sealbox.PSK, cts [2][]byte) {
	t.Helper()
	if _, err := sk.Open(cts[0], []byte("aad")); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("anonymous Open on PSK ciphertext err = %v, want ErrOpenFailed", err)
	}
	if _, err := sk.OpenWithPSK(psk, cts[1], []byte("aad")); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("OpenWithPSK on anonymous ciphertext err = %v, want ErrOpenFailed", err)
	}
}

func verifySealBoxStream(t *testing.T, sk *sealbox.PrivateKey) {
	t.Helper()
	var buf bytes.Buffer
	sw, err := sk.PublicKey().NewWriter(&buf, []byte("st"), sealbox.WithChunkSize(1024))
	if err != nil {
		t.Fatalf("NewWriter: %v", err)
	}
	payload := bytes.Repeat([]byte("Q"), 2500)
	if _, err := sw.Write(payload); err != nil {
		t.Fatalf("Write: %v", err)
	}
	if err := sw.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	sr, err := sk.NewReader(bytes.NewReader(buf.Bytes()), []byte("st"))
	if err != nil {
		t.Fatalf("NewReader: %v", err)
	}
	got, err := io.ReadAll(sr)
	if err != nil || !bytes.Equal(got, payload) {
		t.Fatalf("stream mismatch: %v", err)
	}
}

func TestAuthBoxPresetsAndRegistryIntegration(t *testing.T) {
	all := suites.All()
	if len(all) != 9 {
		t.Fatalf("len(suites.All()) = %d, want 9", len(all))
	}
	reg := registry.NewDefault()
	if err := reg.Add(all...); err != nil {
		t.Fatalf("reg.Add: %v", err)
	}
	if got := len(reg.List()); got != 16 {
		t.Fatalf("combined registry count = %d, want 16", got)
	}
	for _, id := range []pqc.SuiteID{
		pqc.SuiteAuthBoxMLDSA87Ed448P521MLKEM1024,
		pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024HQC5,
		pqc.SuiteAuthBoxMLDSA87Ed448X448SNTRUP1277HQC5,
	} {
		verifyAuthBoxPreset(t, reg, id)
	}
}

func verifyAuthBoxPreset(t *testing.T, reg *registry.Registry, id pqc.SuiteID) {
	t.Helper()
	s, ok := reg.LookupAuthBox(id)
	if !ok {
		t.Fatalf("suite %#04x missing from registry", uint16(id))
	}
	spec := s.Spec()
	if s.Security() != spec.Security {
		t.Fatalf("Security() mismatch for %s", s.Name())
	}
	aliceSK, err := s.GenerateSigningKey()
	if err != nil {
		t.Fatalf("GenerateSigningKey: %v", err)
	}
	defer aliceSK.Destroy()
	bobSK, err := s.GenerateRecipientKey()
	if err != nil {
		t.Fatalf("GenerateRecipientKey: %v", err)
	}
	defer bobSK.Destroy()

	ct, err := aliceSK.SealTo(bobSK.PublicKey(), []byte("flagship authbox"), []byte("aad"))
	if err != nil {
		t.Fatalf("SealTo: %v", err)
	}
	wantOverhead := 2 + spec.EncOrSaltSize + spec.TagSize + spec.SigSize
	if got := len(ct) - len("flagship authbox"); got != wantOverhead {
		t.Fatalf("authbox overhead = %d, want %d", got, wantOverhead)
	}
	assertPacketHeader(t, ct, wantPacketHeader{pqc.FamilyAuthBox, pqc.ModeSingle, id})
	pt, err := bobSK.OpenFrom(aliceSK.VerifyKey(), ct, []byte("aad"))
	if err != nil || string(pt) != "flagship authbox" {
		t.Fatalf("OpenFrom: %q, %v", pt, err)
	}
}
