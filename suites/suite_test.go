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
	if len(all) != 13 {
		t.Fatalf("len(suites.All()) = %d, want 13", len(all))
	}
	reg := registry.NewDefault()
	if err := reg.Add(all...); err != nil {
		t.Fatalf("reg.Add: %v", err)
	}
	if got := len(reg.List()); got != 22 {
		t.Fatalf("combined registry count = %d, want 22", got)
	}
	for _, id := range []pqc.SuiteID{
		pqc.SuiteAuthBoxMLDSA87Ed448P521MLKEM1024,
		pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024HQC5,
		pqc.SuiteAuthBoxMLDSA87Ed448X448SNTRUP1277HQC5,
	} {
		verifyAuthBoxPreset(t, reg, id)
	}
	for _, id := range []pqc.SuiteID{
		pqc.SuiteCascadeDecaf448MLKEM1024AES256GCM,
		pqc.SuiteCascadeDecaf448SNTRUP1277AEGIS256,
		pqc.SuiteCascadeDecaf448MLKEM1024HQC5AEGIS256,
		pqc.SuiteCascadeDecaf448SNTRUP1277HQC5AEGIS256,
	} {
		verifyCascadePreset(t, reg, id)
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
	cli  *cascade.Handshake
	srv  *cascade.Handshake
	id   pqc.SuiteID
	isXX bool
}

func runCascadeRoundTrip(t *testing.T, sp cascadeRunSpec) (*cascade.Session, *cascade.Session) {
	t.Helper()
	f1 := mustCascadeFlight(t, sp.cli, nil)
	wantMode := pqc.ModeIK
	if sp.isXX {
		wantMode = pqc.ModeXX
	}
	assertPacketHeader(t, f1, wantPacketHeader{pqc.FamilyCascade, wantMode, sp.id})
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
	return iSess, rSess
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
	wantOverhead := 10 + s.Spec().TagSize
	if got := len(pkt) - len("hello-cascade"); got != wantOverhead {
		t.Fatalf("datagram overhead = %d, want %d", got, wantOverhead)
	}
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
}

func verifyCascadePresetXX(t *testing.T, p cascadePeers) ([32]byte, [8]byte) {
	t.Helper()
	cliXX, err := cascade.NewClient(&cascade.Config{Suite: p.suite, LocalIdentity: p.alice, HeaderMask: true})
	if err != nil {
		t.Fatalf("NewClient XX (%s): %v", p.suite.Name(), err)
	}
	defer cliXX.Destroy()
	srvXX, err := cascade.NewServer(&cascade.Config{Suite: p.suite, LocalIdentity: p.bob, HeaderMask: true})
	if err != nil {
		t.Fatalf("NewServer XX (%s): %v", p.suite.Name(), err)
	}
	defer srvXX.Destroy()
	iXX, rXX := runCascadeRoundTrip(t, cascadeRunSpec{cli: cliXX, srv: srvXX, id: p.suite.ID(), isXX: true})
	verifyCascadeDatagramRoundTrip(t, p.suite, iXX, rXX)

	pskRaw, pskID, err := rXX.NextPSK()
	if err != nil {
		t.Fatalf("rXX.NextPSK (%s): %v", p.suite.Name(), err)
	}
	return pskRaw, pskID
}

func verifyCascadePresetIK(t *testing.T, p cascadePeers, pskRaw [32]byte, pskID [8]byte) {
	t.Helper()
	resPSK, err := cascade.NewPSK(pskRaw[:])
	if err != nil {
		t.Fatalf("NewPSK: %v", err)
	}
	defer resPSK.Destroy()

	cliIK, err := cascade.NewClient(&cascade.Config{
		Suite: p.suite, LocalIdentity: p.alice, RemoteStatic: p.bob.PublicKey(),
		PSK: resPSK, PSKHint: pskID[:],
	})
	if err != nil {
		t.Fatalf("NewClient IK (%s): %v", p.suite.Name(), err)
	}
	defer cliIK.Destroy()
	srvIK, err := cascade.NewServer(&cascade.Config{
		Suite: p.suite, LocalIdentity: p.bob, PSK: resPSK, RequirePSK: true,
	})
	if err != nil {
		t.Fatalf("NewServer IK (%s): %v", p.suite.Name(), err)
	}
	defer srvIK.Destroy()
	iIK, rIK := runCascadeRoundTrip(t, cascadeRunSpec{cli: cliIK, srv: srvIK, id: p.suite.ID(), isXX: false})
	verifyCascadeDatagramRoundTrip(t, p.suite, iIK, rIK)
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
