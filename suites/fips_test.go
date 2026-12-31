package suites_test

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/cascade"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/sealbox"
	"gosuda.org/pqc/suites"
)

func TestFIPS140OnlyContract(t *testing.T) {
	if !fips140.Enforced() {
		t.Skip("requires GODEBUG=fips140=only")
	}
	presets := []registry.Entry{
		registry.FromCascade(suites.CascadeConservative()),
		registry.FromCascade(suites.CascadeHybridAES()),
		registry.FromSealBox(suites.SealBoxConservative()),
		registry.FromAuthBox(suites.AuthBoxConservative()),
		registry.FromAuthBox(suites.AuthBoxHybridAES()),
	}
	all := suites.All()
	reg := registry.NewDefault()
	if err := reg.Add(all...); err != nil {
		t.Fatal(err)
	}
	for _, preset := range presets {
		t.Run(preset.Name, func(t *testing.T) {
			checkStrictFIPSEntry(t, preset)
			for _, entry := range all {
				if entry.SuiteID == preset.SuiteID {
					checkStrictFIPSEntry(t, entry)
					break
				}
			}
			entry, ok := reg.Lookup(preset.SuiteID)
			if !ok {
				t.Fatalf("preset %#02x missing from registry", preset.SuiteID)
			}
			checkStrictFIPSEntry(t, entry)
		})
	}
	t.Run("SLH-DSA-SHA2-256s with AEGIS", func(t *testing.T) {
		checkStrictFIPSAEGISStreamHeader(t, suites.AuthBoxConservativeAlt())
	})
}

func checkStrictFIPSAEGISStreamHeader(t *testing.T, s authbox.Suite) {
	t.Helper()
	sender, err := s.GenerateSigningKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sender.Destroy()
	recip, err := s.GenerateRecipientKey()
	if err != nil {
		t.Fatal(err)
	}
	defer recip.Destroy()

	// Nondelegated stream setup does not sign; only the AES profiles are gated.
	var dst bytes.Buffer
	sw, err := sender.NewWriterTo(&dst, recip.PublicKey(), nil)
	if err != nil {
		t.Fatalf("NewWriterTo with AEGIS: %v", err)
	}
	defer sw.Destroy()
	assertPacketHeader(t, dst.Bytes(), wantPacketHeader{pqc.FamilyAuthBox, pqc.ModeStream, 0x45})
	sr, err := recip.NewReaderFrom(&dst, sender.VerifyKey(), nil)
	if err != nil {
		t.Fatalf("NewReaderFrom with AEGIS: %v", err)
	}
	defer sr.Destroy()
	if dst.Len() != 0 {
		t.Fatalf("stream header left %d unread bytes", dst.Len())
	}
}

func checkStrictFIPSEntry(t *testing.T, entry registry.Entry) {
	t.Helper()
	switch entry.Family {
	case pqc.FamilyCascade:
		checkStrictFIPSCascade(t, entry.Cascade)
	case pqc.FamilySealBox:
		checkStrictFIPSSealBox(t, entry.SealBox)
	case pqc.FamilyAuthBox:
		checkStrictFIPSAuthBox(t, entry.AuthBox)
	default:
		t.Fatalf("unexpected preset: %+v", entry)
	}
}

func checkStrictFIPSCascade(t *testing.T, s cascade.Suite) {
	t.Helper()
	id := mustCascadeIdentity(t, s)
	cfg := &cascade.Config{Suite: s, LocalIdentity: id, ReplayWindow: -1}
	if _, err := cascade.NewClient(cfg); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("NewClient: got %v, want ErrUnsupportedSuite before replay window validation", err)
	}
	if _, err := cascade.NewServer(cfg); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("NewServer: got %v, want ErrUnsupportedSuite before replay window validation", err)
	}
}

func checkStrictFIPSSealBox(t *testing.T, s sealbox.Suite) {
	t.Helper()
	sk, err := s.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	psk, err := sealbox.GeneratePSK()
	if err != nil {
		t.Fatal(err)
	}
	defer psk.Destroy()
	pk := sk.PublicKey()
	buf := make([]byte, 1, 1+s.SealOverhead())
	buf[0] = 0xa5
	if _, err := pk.AppendSeal(buf[:0], buf, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) || buf[0] != 0xa5 {
		t.Fatalf("AppendSeal with overlapping plaintext: got %v, buffer %x", err, buf)
	}
	if _, err := pk.SealWithPSK(psk, nil, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("SealWithPSK: got %v, want ErrUnsupportedSuite", err)
	}
	badHeader := []byte{0xff, 0xff}
	if _, err := sk.Open(badHeader, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("Open with malformed header: got %v, want ErrUnsupportedSuite", err)
	}
	if _, err := sk.OpenWithPSK(psk, badHeader, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("OpenWithPSK with malformed header: got %v, want ErrUnsupportedSuite", err)
	}
	checkStrictFIPSSealStream(t, sk, psk)
}

func checkStrictFIPSSealStream(t *testing.T, sk *sealbox.PrivateKey, psk *sealbox.PSK) {
	t.Helper()
	pk := sk.PublicKey()
	var dst bytes.Buffer
	_, err := pk.NewWriter(&dst, nil)
	assertStrictFIPSNoIO(t, "NewWriter", err, dst.Len())
	_, err = pk.NewWriterWithPSK(&dst, psk, nil)
	assertStrictFIPSNoIO(t, "NewWriterWithPSK", err, dst.Len())
	if _, err := pk.NewWriter(&dst, nil, sealbox.WithChunkSize(0)); !errors.Is(err, pqc.ErrInvalidInput) || dst.Len() != 0 {
		t.Fatalf("NewWriter with invalid options: wrote %d bytes, error %v", dst.Len(), err)
	}
	src := bytes.NewReader([]byte{0xff, 0xff})
	_, err = sk.NewReader(src, nil)
	assertStrictFIPSNoIO(t, "NewReader", err, 2-src.Len())
	_, err = sk.NewReaderWithPSK(src, psk, nil)
	assertStrictFIPSNoIO(t, "NewReaderWithPSK", err, 2-src.Len())
}

func checkStrictFIPSAuthBox(t *testing.T, s authbox.Suite) {
	t.Helper()
	sender, err := s.GenerateSigningKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sender.Destroy()
	recip, err := s.GenerateRecipientKey()
	if err != nil {
		t.Fatal(err)
	}
	defer recip.Destroy()
	pk, vk := recip.PublicKey(), sender.VerifyKey()
	if _, err := sender.SealTo(pk, []byte("plaintext"), nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("SealTo: got %v, want ErrUnsupportedSuite", err)
	}
	badHeader := []byte{0xff, 0xff}
	if _, err := recip.OpenFrom(vk, badHeader, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("OpenFrom: got %v, want ErrUnsupportedSuite", err)
	}
	var dst bytes.Buffer
	_, err = sender.NewWriterTo(&dst, pk, nil)
	assertStrictFIPSNoIO(t, "NewWriterTo", err, dst.Len())
	if _, err := sender.NewWriterTo(&dst, pk, nil, authbox.WithChunkSize(0)); !errors.Is(err, pqc.ErrInvalidInput) || dst.Len() != 0 {
		t.Fatalf("NewWriterTo with invalid options: wrote %d bytes, error %v", dst.Len(), err)
	}
	src := bytes.NewReader(badHeader)
	_, err = recip.NewReaderFrom(src, vk, nil)
	assertStrictFIPSNoIO(t, "NewReaderFrom", err, len(badHeader)-src.Len())
}

func assertStrictFIPSNoIO(t *testing.T, operation string, err error, moved int) {
	t.Helper()
	if !errors.Is(err, pqc.ErrUnsupportedSuite) || moved != 0 {
		t.Fatalf("%s: transferred %d bytes, got %v; want no I/O and ErrUnsupportedSuite", operation, moved, err)
	}
}
