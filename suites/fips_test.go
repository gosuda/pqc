package suites_test

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"io"
	"slices"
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
	reg := wireRegistry(t)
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
	t.Run("SLH-DSA-SHAKE-256s with XAES", func(t *testing.T) {
		s := suites.AuthBoxConservative()
		if s.ID() != 0x44 || s.Support(pqc.OpSeal).Allowed || s.Support(pqc.OpNewWriter).Allowed {
			t.Fatal("unexpected strict XAES profile")
		}
		checkStrictFIPSAuthBox(t, s)
	})
	t.Run("SLH-DSA-SHA2-256s with AEGIS", func(t *testing.T) {
		checkStrictFIPSAEGISAuthBox(t, suites.AuthBoxConservativeAlt())
	})
}

func checkStrictFIPSAEGISAuthBox(t *testing.T, s authbox.Suite) {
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

	checkSLHSingle(t, sender, recip)
	for _, msg := range [][]byte{nil, []byte("final"), bytes.Repeat([]byte{0x5c}, (64<<10)+1)} {
		checkSLHStream(t, sender, recip, msg)
	}
}

func checkSLHSingle(t *testing.T, sender *authbox.SigningKey, recip *authbox.RecipientPrivateKey) {
	t.Helper()
	if !sender.Support(pqc.OpSeal).Allowed || !recip.Support(pqc.OpOpen).Allowed {
		t.Fatal("strict local profile denied")
	}
	ct, err := sender.SealTo(recip.PublicKey(), []byte("single"), nil)
	if err != nil {
		t.Fatal(err)
	}
	got, err := recip.OpenFrom(sender.VerifyKey(), ct, nil)
	if err != nil || string(got) != "single" {
		t.Fatalf("strict single: %v", err)
	}
	wrong := wireOK(suites.AuthBoxConservativeAlt().GenerateSigningKey()).must(t)
	defer wrong.Destroy()
	wireRejectSingle(t, "wrong signer", wireOK(recip.OpenFrom(wrong.VerifyKey(), ct, nil)), pqc.ErrOpenFailed)
	ct[len(ct)-1] ^= 1
	wireRejectSingle(t, "altered packet", wireOK(recip.OpenFrom(sender.VerifyKey(), ct, nil)), pqc.ErrOpenFailed)
}

func checkSLHStream(t *testing.T, sender *authbox.SigningKey, recip *authbox.RecipientPrivateKey, msg []byte) {
	t.Helper()
	if !sender.Support(pqc.OpNewWriter).Allowed || !recip.Support(pqc.OpNewReader).Allowed {
		t.Fatal("strict stream denied")
	}
	var dst bytes.Buffer
	sw, err := sender.NewWriterToWithConfig(&dst, recip.PublicKey(), nil, authbox.WriterConfig{ChunkSize: wireChunk})
	if err != nil {
		t.Fatalf("NewWriterTo with AEGIS: %v", err)
	}
	defer sw.Abort()
	assertPacketHeader(t, dst.Bytes(), wantPacketHeader{pqc.FamilyAuthBox, pqc.ModeStream, 0x45})
	header := bytes.Clone(dst.Bytes())
	sr, err := recip.NewReaderFrom(&dst, sender.VerifyKey(), nil)
	if err != nil {
		t.Fatalf("NewReaderFrom with AEGIS: %v", err)
	}
	defer sr.Abort()
	if dst.Len() != 0 {
		t.Fatalf("stream header left %d unread bytes", dst.Len())
	}
	wireOK(sw.Write(msg)).must(t)
	wireNoError(t, sw.Close())
	packet := slices.Concat(header, dst.Bytes())
	checkSLHStreamEnd(t, sr, msg)
	if len(msg) > wireChunk {
		checkSLHFrames(t, sender, recip, packet)
	} else if len(msg) > 0 {
		checkSLHBadPeers(t, sender, recip, packet)
	}
	checkSLHTruncation(t, sender, recip, packet)
}

func checkSLHFrames(t *testing.T, sender *authbox.SigningKey, recip *authbox.RecipientPrivateKey, packet []byte) {
	t.Helper()
	seed := fuzzV3StreamSeed{packet: packet, spec: suites.AuthBoxConservativeAlt().Spec()}
	header := 2 + seed.spec.EncOrSaltSize + 4
	final := seed.nextFrame(t, header, 0)
	if end := seed.nextFrame(t, final, 1); end != len(packet) {
		t.Fatalf("multiframe stream ended at %d of %d", end, len(packet))
	}
	open := func(r io.Reader, aad []byte) (wireStreamReader, error) {
		return wireReader(recip.NewReaderFrom(r, sender.VerifyKey(), aad))
	}
	bad := bytes.Clone(packet)
	bad[final-1] ^= 1
	wireRejectSingle(t, "modified data frame", wireOK(readWireStream(open, bad, nil)), pqc.ErrOpenFailed)
	swapped := slices.Concat(packet[:header], packet[final:], packet[header:final])
	wireRejectSingle(t, "reordered frames", wireOK(readWireStream(open, swapped, nil)), pqc.ErrOpenFailed)
}

func checkSLHBadPeers(t *testing.T, sender *authbox.SigningKey, recip *authbox.RecipientPrivateKey, packet []byte) {
	t.Helper()
	s := suites.AuthBoxConservativeAlt()
	other := wireOK(s.GenerateSigningKey()).must(t)
	defer other.Destroy()
	wrong := wireOK(s.GenerateRecipientKey()).must(t)
	defer wrong.Destroy()
	reject := func(sk *authbox.RecipientPrivateKey, vk *authbox.VerifyKey, data []byte) {
		open := func(r io.Reader, aad []byte) (wireStreamReader, error) {
			return wireReader(sk.NewReaderFrom(r, vk, aad))
		}
		wireRejectSingle(t, "invalid signed stream", wireOK(readWireStream(open, data, nil)), pqc.ErrOpenFailed)
	}
	reject(wrong, sender.VerifyKey(), packet)
	reject(recip, other.VerifyKey(), packet)
	bad := bytes.Clone(packet)
	bad[len(bad)-1] ^= 1
	reject(recip, sender.VerifyKey(), bad)
}

func checkSLHTruncation(t *testing.T, sender *authbox.SigningKey, recip *authbox.RecipientPrivateKey, packet []byte) {
	t.Helper()
	short := wireOK(recip.NewReaderFrom(bytes.NewReader(packet[:len(packet)-1]), sender.VerifyKey(), nil)).must(t)
	defer short.Abort()
	if err := short.VerifyEnd(); !errors.Is(err, pqc.ErrTruncatedStream) || short.Complete() {
		t.Fatalf("short stream: %v", err)
	}
}

func checkSLHStreamEnd(t *testing.T, sr *authbox.StreamReader, msg []byte) {
	t.Helper()
	got := wireOK(io.ReadAll(sr)).must(t)
	wireEqual(t, "strict authenticated output", got, msg)
	if err := sr.VerifyEnd(); err != nil || !sr.Complete() {
		t.Fatalf("incomplete authenticated stream: %v", err)
	}
	if err := sr.Close(); err != nil {
		t.Fatal(err)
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
	dg := cascade.DatagramConfig{ReplayWindow: -1}
	if _, err := cascade.NewClient(cascade.ClientConfig{Identity: id, Peer: cascade.AnyPeer(), Datagram: dg}); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("NewClient: got %v, want ErrUnsupportedSuite before replay window validation", err)
	}
	if _, err := cascade.NewServer(cascade.ServerConfig{Identity: id, Peer: cascade.AnyPeer(), Datagram: dg}); !errors.Is(err, pqc.ErrUnsupportedSuite) {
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
	if _, err := pk.NewWriterWithConfig(&dst, nil, sealbox.WriterConfig{ChunkSize: -1}); !errors.Is(err, pqc.ErrInvalidInput) || dst.Len() != 0 {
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
	if _, err := sender.NewWriterToWithConfig(&dst, pk, nil, authbox.WriterConfig{ChunkSize: -1}); !errors.Is(err, pqc.ErrInvalidInput) || dst.Len() != 0 {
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
