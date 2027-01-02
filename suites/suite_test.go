package suites_test

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/sealbox"
	"gosuda.org/pqc/suites"
)

func ExampleAll() {
	b := registry.NewBuilder()
	if err := b.AddBaseline(); err != nil {
		panic(err)
	}
	if err := b.Add(suites.All()...); err != nil {
		panic(err)
	}
	reg := b.Build()
	s, ok := reg.LookupSealBox(pqc.SuiteSealBoxX448MLKEM1024HQC5)
	fmt.Println(ok, s.Name())
	// Output:
	// true SealBox-X448-MLKEM1024-HQC5-XAES256GCM-CTX
}

func TestSealBoxPresets(t *testing.T) {
	for _, s := range []sealbox.Suite{
		suites.SealBoxAlternative(),
		suites.SealBoxConservative(),
		suites.SealBoxConservativeAlt(),
	} {
		t.Run(s.Name(), func(t *testing.T) {
			verifySealBoxPreset(t, s)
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
	if id == pqc.SuiteSealBoxX448MLKEM1024HQC5 {
		verifySealBoxConservativeTags(t, sk, anonCT)
		verifySealBoxStream(t, sk)
	}
}

func verifySealBoxConservativeTags(t *testing.T, sk *sealbox.PrivateKey, ct []byte) {
	t.Helper()
	// Flip the final byte of each 48-byte tag, including both encapsulation tags.
	const mlkemTagEnd = 2 + 56 + 1568 + 48
	const hqcTagEnd = mlkemTagEnd + 14421 + 48
	const wantOverhead = hqcTagEnd + 48
	if got := sk.Suite().SealOverhead(); got != wantOverhead || len(ct) != wantOverhead+len("conservative payload") {
		t.Fatalf("conservative SealBox overhead = %d, packet length = %d; want overhead %d", got, len(ct), wantOverhead)
	}
	tampered := bytes.Clone(ct)
	for _, offset := range []int{mlkemTagEnd - 1, hqcTagEnd - 1, len(ct) - 1} {
		tampered[offset] ^= 1
		if pt, err := sk.Open(tampered, []byte("aad")); !errors.Is(err, pqc.ErrOpenFailed) || len(pt) != 0 {
			t.Fatalf("Open with changed tag byte %d: plaintext length %d, err %v", offset, len(pt), err)
		}
		tampered[offset] ^= 1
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
	psk, err := sealbox.GeneratePSK()
	if err != nil {
		t.Fatal(err)
	}
	defer psk.Destroy()
	verifySealBoxStreamMode(t, sk, nil)
	verifySealBoxStreamMode(t, sk, psk)
}

func verifySealBoxStreamMode(t *testing.T, sk *sealbox.PrivateKey, psk *sealbox.PSK) {
	t.Helper()
	var buf bytes.Buffer
	sw, err := newSealBoxTestWriter(&buf, sk.PublicKey(), psk)
	if err != nil {
		t.Fatalf("NewWriter: %v", err)
	}
	defer sw.Abort()
	payload := bytes.Repeat([]byte("Q"), 2500)
	if _, err := sw.Write(payload); err != nil {
		t.Fatalf("Write: %v", err)
	}
	if err := sw.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	sr := openSealBoxTestStream(t, sk, psk, buf.Bytes())
	defer sr.Abort()
	got, err := io.ReadAll(sr)
	if err != nil || !bytes.Equal(got, payload) {
		t.Fatalf("stream mismatch: %v", err)
	}
}

func newSealBoxTestWriter(dst io.Writer, pk *sealbox.PublicKey, psk *sealbox.PSK) (*sealbox.StreamWriter, error) {
	if psk == nil {
		return pk.NewWriterWithConfig(dst, []byte("st"), sealbox.WriterConfig{ChunkSize: 1024})
	}
	return pk.NewWriterWithPSKWithConfig(dst, psk, []byte("st"), sealbox.WriterConfig{ChunkSize: 1024})
}

func openSealBoxTestStream(t *testing.T, sk *sealbox.PrivateKey, psk *sealbox.PSK, ct []byte) *sealbox.StreamReader {
	t.Helper()
	wantMode := pqc.ModeStream
	if psk != nil {
		wantMode = pqc.ModeStreamPSK
	}
	assertPacketHeader(t, ct, wantPacketHeader{pqc.FamilySealBox, wantMode, sk.Suite().ID()})
	if psk != nil {
		if _, err := sk.NewReader(bytes.NewReader(ct), []byte("st")); !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("anonymous NewReader on a PSK stream: %v", err)
		}
		sr, err := sk.NewReaderWithPSK(bytes.NewReader(ct), psk, []byte("st"))
		if err != nil {
			t.Fatalf("NewReaderWithPSK: %v", err)
		}
		return sr
	}
	sr, err := sk.NewReader(bytes.NewReader(ct), []byte("st"))
	if err != nil {
		t.Fatalf("NewReader: %v", err)
	}
	return sr
}

func TestAuthBoxPresetsAndRegistryIntegration(t *testing.T) {
	all := suites.All()
	verifyPresetMetadata(t, all)
	reg := wireRegistry(t)
	if got := len(reg.List()); got != 20 {
		t.Fatalf("combined registry count = %d, want 20", got)
	}
	for _, id := range []pqc.SuiteID{
		pqc.SuiteAuthBoxMLDSA87Ed448X448SNTRUP1277,
		pqc.SuiteAuthBoxMLDSA87Ed448P521MLKEM1024,
	} {
		verifyAuthBoxPreset(t, reg, id)
	}
	for _, id := range []pqc.SuiteID{
		pqc.SuiteCascadeDecaf448MLKEM1024AES256GCM,
		pqc.SuiteCascadeDecaf448SNTRUP1277AEGIS256,
		pqc.SuiteCascadeDecaf448MLKEM1024HQC5AES256GCM,
		pqc.SuiteCascadeDecaf448SNTRUP1277HQC5AEGIS256,
	} {
		verifyCascadePreset(t, reg, id)
	}
}

type presetSizes struct {
	stages  uint8
	pk, enc int
	tag     int
	sigAlg  pqc.SigAlgID
	sig     [3]int
}

func verifyPresetMetadata(t *testing.T, entries []registry.Entry) {
	t.Helper()
	want := map[pqc.SuiteID]presetSizes{
		0x23: {2, 2123, 0, 32, 0, [3]int{}},
		0x24: {3, 8861, 0, 16, 0, [3]int{}},
		0x25: {3, 9360, 0, 32, 0, [3]int{}},
		0x26: {2, 1624, 0, 16, 0, [3]int{}},
		0x33: {2, 2123, 1935, 32, 0, [3]int{}},
		0x34: {3, 8861, 16141, 48, 0, [3]int{}},
		0x35: {3, 9360, 16388, 32, 0, [3]int{}},
		0x43: {2, 2123, 1935, 32, 0x12, [3]int{2649, 32, 4741}},
		0x44: {3, 8861, 16141, 48, 0x2b, [3]int{64, 96, 29792}},
		0x45: {3, 9360, 16388, 32, 0x25, [3]int{64, 96, 29792}},
		0x46: {2, 1701, 1749, 48, 0x12, [3]int{2649, 32, 4741}},
	}
	for _, entry := range entries {
		spec := presetSpec(entry)
		got := presetSizes{
			spec.StageCount, spec.KEMPKSize, spec.EncOrSaltSize, spec.TagSize,
			spec.SigAlgID,
			[3]int{spec.SigPKSize, spec.SigSKSize, spec.SigSize},
		}
		expect, ok := want[entry.SuiteID]
		if !ok || got != expect {
			t.Fatalf("suite %#02x: sizes %+v, want %+v (listed: %v)", entry.SuiteID, got, expect, ok)
		}
		delete(want, entry.SuiteID)
		if spec.ID == 0x44 || spec.ID == 0x45 {
			verifySLHPresetSecurity(t, spec)
		}
	}
	if len(want) != 0 {
		t.Fatalf("missing opt-in presets: %v", want)
	}
}

func presetSpec(entry registry.Entry) pqc.SuiteSpec {
	switch entry.Family {
	case pqc.FamilyCascade:
		return entry.Cascade.Spec()
	case pqc.FamilySealBox:
		return entry.SealBox.Spec()
	default:
		return entry.AuthBox.Spec()
	}
}

func verifySLHPresetSecurity(t *testing.T, spec pqc.SuiteSpec) {
	t.Helper()
	sec := spec.Security
	if sec.Status != pqc.StatusProvisional || sec.FIPS != pqc.FIPSNone ||
		sec.Has(pqc.AttrKCIResistant) || !sec.Has(pqc.AttrCMT4) ||
		sec.Assumptions&pqc.AssumptionHash == 0 || sec.Assumptions&pqc.AssumptionCode == 0 {
		t.Fatalf("SLH suite %#02x: unexpected security metadata %+v", spec.ID, sec)
	}
}

func mustCascadeFlight(t *testing.T, hs *cascade.Handshake, payload []byte) []byte {
	t.Helper()
	f, err := hs.WriteFlight(nil, payload)
	if err != nil {
		t.Fatalf("WriteFlight: %v", err)
	}
	return f
}

func mustCascadeRead(t *testing.T, hs *cascade.Handshake, flight []byte, want string) {
	t.Helper()
	got, err := hs.ReadFlight(flight)
	if err != nil || string(got) != want {
		t.Fatalf("ReadFlight = (%q, %v), want %q", got, err, want)
	}
}

type cascadeRunSpec struct {
	cli   *cascade.Handshake
	srv   *cascade.Handshake
	peers cascadePeers
	isXX  bool
	psk   bool
}

func runCascadeRoundTrip(t *testing.T, sp cascadeRunSpec) (*cascade.Session, *cascade.Session) {
	t.Helper()
	f1 := mustCascadeFlight(t, sp.cli, nil)
	wantMode := pqc.ModeIK
	if sp.isXX {
		wantMode = pqc.ModeXX
	}
	assertPacketHeader(t, f1, wantPacketHeader{pqc.FamilyCascade, wantMode, sp.peers.suite.ID()})
	mustCascadeRead(t, sp.srv, f1, "")
	if sp.isXX {
		mustCascadeRead(t, sp.cli, mustCascadeFlight(t, sp.srv, nil), "")
		mustCascadeRead(t, sp.srv, mustCascadeFlight(t, sp.cli, []byte("xx-15rtt")), "xx-15rtt")
		mustCascadeRead(t, sp.cli, mustCascadeFlight(t, sp.srv, nil), "")
	} else {
		mustCascadeRead(t, sp.cli, mustCascadeFlight(t, sp.srv, []byte("ik-1rtt")), "ik-1rtt")
	}
	iSess, iInfo, err := sp.cli.Finish()
	if err != nil {
		t.Fatalf("cli.Finish: %v", err)
	}
	t.Cleanup(iSess.Destroy)
	rSess, rInfo, err := sp.srv.Finish()
	if err != nil {
		t.Fatalf("srv.Finish: %v", err)
	}
	t.Cleanup(rSess.Destroy)
	if iInfo.TranscriptHash != rInfo.TranscriptHash {
		t.Fatal("cascade transcript hash mismatch")
	}
	assertCascadeSessionInfo(t, sp, iInfo, rInfo)
	return iSess, rSess
}

func assertCascadeSessionInfo(t *testing.T, sp cascadeRunSpec, initiator, responder *cascade.SessionInfo) {
	t.Helper()
	if initiator.UsedPSK != sp.psk || responder.UsedPSK != sp.psk {
		t.Fatalf("used PSK = %v/%v, want %v", initiator.UsedPSK, responder.UsedPSK, sp.psk)
	}
	if !initiator.PeerStatic.Equal(sp.peers.bob.PublicKey()) || !responder.PeerStatic.Equal(sp.peers.alice.PublicKey()) {
		t.Fatal("handshake authenticated different static keys")
	}
}

func mustOpenCascadeData(t *testing.T, sess *cascade.Session, pkt, want []byte) cascade.Event {
	t.Helper()
	ev, pt, err := sess.Open(pkt, []byte("suite-dg-aad"))
	if err != nil || ev.Kind != cascade.EventData || !bytes.Equal(pt, want) {
		t.Fatalf("Open = (%+v, %q, %v), want %q", ev, pt, err, want)
	}
	return ev
}

func verifyCascadeDatagramRoundTrip(t *testing.T, s cascade.Suite, iSess, rSess *cascade.Session) {
	t.Helper()
	aad := []byte("suite-dg-aad")
	pkt, err := iSess.Seal([]byte("hello-cascade"), aad)
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	wantTag := s.Spec().TagSize
	if s.ID() == pqc.SuiteCascadeDecaf448MLKEM1024HQC5AES256GCM {
		wantTag = 16
		verifyAESDatagramSecurity(t, iSess.Security())
	}
	// The encrypted frame kind adds one byte to the application payload.
	if got := len(pkt) - len("hello-cascade") - 1; got != 9+wantTag {
		t.Fatalf("datagram header plus tag = %d, want %d", got, 9+wantTag)
	}
	verifyCascadeDatagramTag(t, rSess, pkt, aad)
	ev := mustOpenCascadeData(t, rSess, pkt, []byte("hello-cascade"))
	if !ev.PeerJustConfirmed {
		t.Fatal("responder PeerJustConfirmed did not fire on first datagram")
	}
	resp, err := rSess.Seal([]byte("reply-cascade"), aad)
	if err != nil {
		t.Fatalf("Seal R->I: %v", err)
	}
	_ = mustOpenCascadeData(t, iSess, resp, []byte("reply-cascade"))
}

func verifyAESDatagramSecurity(t *testing.T, sec pqc.Security) {
	t.Helper()
	if sec.CommitBits != 0 || sec.Has(pqc.AttrCMT4) || !sec.Has(pqc.AttrSessionCommit) {
		t.Fatalf("AES transport security: %+v", sec)
	}
}

func verifyCascadeDatagramTag(t *testing.T, receiver *cascade.Session, pkt, aad []byte) {
	t.Helper()
	pkt[len(pkt)-1] ^= 1
	if _, pt, err := receiver.Open(pkt, aad); !errors.Is(err, pqc.ErrOpenFailed) || len(pt) != 0 {
		t.Fatalf("Open tampered datagram: plaintext length %d, err %v", len(pt), err)
	}
	pkt[len(pkt)-1] ^= 1
}

type cascadePeers struct {
	suite cascade.Suite
	alice *cascade.Identity
	bob   *cascade.Identity
}

func mustCascadeIdentity(t *testing.T, s cascade.Suite) *cascade.Identity {
	t.Helper()
	id, err := s.GenerateIdentity()
	if err != nil {
		t.Fatalf("GenerateIdentity(%s): %v", s.Name(), err)
	}
	t.Cleanup(id.Destroy)
	return id
}

func verifyCascadePreset(t *testing.T, reg *registry.Registry, id pqc.SuiteID) {
	t.Helper()
	s, ok := reg.LookupCascade(id)
	if !ok {
		t.Fatalf("cascade suite %#04x missing from registry", uint16(id))
	}
	if s.Security() != s.Spec().Security {
		t.Fatalf("Security() mismatch for %s", s.Name())
	}
	peers := cascadePeers{
		suite: s,
		alice: mustCascadeIdentity(t, s),
		bob:   mustCascadeIdentity(t, s),
	}
	pskRaw, pskID := verifyCascadePresetXX(t, peers)
	verifyCascadePresetIK(t, peers, pskRaw, pskID)
	if id == pqc.SuiteCascadeDecaf448MLKEM1024HQC5AES256GCM {
		verifyConservativeCascadeStream(t, peers)
	}
}

func verifyCascadePresetXX(t *testing.T, p cascadePeers) ([32]byte, [8]byte) {
	t.Helper()
	cliXX, err := cascade.NewClient(cascade.ClientConfig{Identity: p.alice, Peer: cascade.AnyPeer(), Datagram: cascade.DatagramConfig{HeaderMask: true}})
	if err != nil {
		t.Fatalf("NewClient XX (%s): %v", p.suite.Name(), err)
	}
	defer cliXX.Destroy()
	srvXX, err := cascade.NewServer(cascade.ServerConfig{Identity: p.bob, Peer: cascade.AnyPeer(), Datagram: cascade.DatagramConfig{HeaderMask: true}})
	if err != nil {
		t.Fatalf("NewServer XX (%s): %v", p.suite.Name(), err)
	}
	defer srvXX.Destroy()
	iXX, rXX := runCascadeRoundTrip(t, cascadeRunSpec{cli: cliXX, srv: srvXX, peers: p, isXX: true})
	verifyCascadeDatagramRoundTrip(t, p.suite, iXX, rXX)

	pskRaw, pskID, err := rXX.NextPSK()
	if err != nil {
		t.Fatalf("rXX.NextPSK (%s): %v", p.suite.Name(), err)
	}
	return pskRaw, pskID
}

func verifyCascadePresetIK(t *testing.T, p cascadePeers, pskRaw [32]byte, pskID [8]byte) {
	t.Helper()
	resPSK, err := cascade.ImportPSK(pskRaw[:])
	if err != nil {
		t.Fatalf("ImportPSK: %v", err)
	}
	defer resPSK.Destroy()

	cliIK, err := cascade.NewClient(cascade.ClientConfig{
		Identity: p.alice, Peer: cascade.PinnedPeer(p.bob.PublicKey()),
		Auth: cascade.ResumeWith(resPSK, pskID[:]),
	})
	if err != nil {
		t.Fatalf("NewClient IK (%s): %v", p.suite.Name(), err)
	}
	defer cliIK.Destroy()
	srvIK, err := cascade.NewServer(cascade.ServerConfig{
		Identity: p.bob, Peer: cascade.AnyPeer(), Auth: cascade.SharedPSK(resPSK),
	})
	if err != nil {
		t.Fatalf("NewServer IK (%s): %v", p.suite.Name(), err)
	}
	defer srvIK.Destroy()
	iIK, rIK := runCascadeRoundTrip(t, cascadeRunSpec{cli: cliIK, srv: srvIK, peers: p, psk: true})
	verifyCascadeDatagramRoundTrip(t, p.suite, iIK, rIK)
}

func verifyConservativeCascadeStream(t *testing.T, p cascadePeers) {
	t.Helper()
	cli, err := cascade.NewClient(cascade.ClientConfig{Identity: p.alice, Peer: cascade.PinnedPeer(p.bob.PublicKey())})
	if err != nil {
		t.Fatal(err)
	}
	defer cli.Destroy()
	srv, err := cascade.NewServer(cascade.ServerConfig{Identity: p.bob, Peer: cascade.AnyPeer()})
	if err != nil {
		t.Fatal(err)
	}
	defer srv.Destroy()
	iSess, rSess := runCascadeRoundTrip(t, cascadeRunSpec{cli: cli, srv: srv, peers: p})
	var buf bytes.Buffer
	writeConservativeCascadeStream(t, iSess, &buf)
	sr, err := rSess.NewReader(&buf, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer sr.Abort()
	got, err := io.ReadAll(sr)
	if err != nil || string(got) != "beforeafter" {
		t.Fatalf("rekeyed stream: %q, %v", got, err)
	}
}

func writeConservativeCascadeStream(t *testing.T, iSess *cascade.Session, buf io.Writer) {
	t.Helper()
	sw, err := iSess.NewWriter(buf, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer sw.Abort()
	if _, err := iSess.Seal(nil, nil); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("datagram Seal after stream setup: %v", err)
	}
	if _, err := sw.Write([]byte("before")); err != nil {
		t.Fatal(err)
	}
	if err := sw.Rekey(); err != nil {
		t.Fatal(err)
	}
	if _, err := sw.Write([]byte("after")); err != nil {
		t.Fatal(err)
	}
	if err := sw.Close(); err != nil {
		t.Fatal(err)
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
