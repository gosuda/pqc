package suites_test

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"runtime"
	"slices"
	"testing"
	"testing/cryptotest"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
)

const wireCascadeFile = "wire-v3-cascade.json.gz"

type wireCascadeFixture struct {
	wireFixture
	XX, IK wireHistory
}

type wireHistory struct {
	Flights    [][]byte
	Transcript [2][]byte
	Traffic    [2][]byte
}

func TestWireV3ArchivedCascade(t *testing.T) {
	// Keep this test sequential: only its test binary uses the deterministic
	// RNG. The archived boxes need no RNG control to replay.
	if fips140.Enabled() {
		replayCascadeWithArchiveRNG(t)
		return
	}
	fixtures := decodeWireFixture[[]wireCascadeFixture](t, wireCascadeFile)
	if len(fixtures) != 6 {
		t.Fatalf("got %d Cascade fixtures, want 6", len(fixtures))
	}
	r := wireRegistry(t)
	for i, f := range fixtures {
		id := pqc.SuiteID(0x21 + i)
		f.Spec = wireSpec(t, f.Spec, id)
		s, ok := r.LookupCascade(id)
		if !ok {
			t.Fatalf("no Cascade binding for %02x", id)
		}
		t.Run(fmt.Sprintf("%02x", id), func(t *testing.T) {
			wireCascadeSessions(t, s, f.wireFixture, &f)
		})
	}
}

// FIPS-enabled ML-KEM consumes randomness differently. Re-execute this test
// in the same binary under the archive's RNG configuration, leaving the
// process-wide mode of the other tests unchanged.
func replayCascadeWithArchiveRNG(t *testing.T) {
	t.Helper()
	const child = "PQC_WIRE_CASCADE_REPLAY"
	if os.Getenv(child) == "1" {
		t.Fatal("the archive replay process did not start with FIPS mode off")
	}
	exe := wireOK(os.Executable()).must(t)
	cmd := exec.CommandContext(t.Context(), exe, "-test.run=^TestWireV3ArchivedCascade$", "-test.v")
	cmd.Env = append(os.Environ(), child+"=1", "GODEBUG="+os.Getenv("GODEBUG")+",fips140=off")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("archive RNG replay: %v\n%s", err, out)
	}
}

func wireCascadeSessions(t *testing.T, s cascade.Suite, f wireFixture, golden *wireCascadeFixture) wireCascadeFixture {
	t.Helper()
	a := wireKey(t, f, pqc.KeyKindCascadeStaticSK, s.ParseIdentity)
	wireKey(t, f, pqc.KeyKindCascadeStaticPK, s.ParseStaticPublicKey)
	wireEqual(t, "derived Cascade public key", wireOK(a.PublicKey().MarshalBinary()).must(t), f.Keys[pqc.KeyKindCascadeStaticPK])
	b := wireOK(s.ImportIdentitySeed(bytes.Repeat([]byte{0xb2}, len(f.Keys[pqc.KeyKindCascadeStaticSK])-2))).must(t)
	t.Cleanup(b.Destroy)
	peers := cascadePeers{suite: s, alice: a, bob: b}
	var xx, ik *wireHistory
	if golden != nil {
		xx, ik = &golden.XX, &golden.IK
	}
	run := wireHandshake{t: t, peers: peers}
	first, responder := run.exchange(xx)
	seed, hint, err := responder.NextPSK()
	wireNoError(t, err)
	run.psk = wireOK(cascade.ImportPSK(seed[:])).must(t)
	defer run.psk.Destroy()
	run.hint = hint[:]
	second, _ := run.exchange(ik)
	return wireCascadeFixture{wireFixture: f, XX: first, IK: second}
}

type wireHandshake struct {
	t     *testing.T
	peers cascadePeers
	psk   *cascade.PSK
	hint  []byte
}

func (w wireHandshake) exchange(want *wireHistory) (wireHistory, *cascade.Session) {
	w.t.Helper()
	seed := uint64(w.peers.suite.ID()) << 32
	if w.psk != nil {
		seed++
	}
	cryptotest.SetGlobalRandom(w.t, seed)
	cli, srv := w.newPeers()
	defer cli.Destroy()
	defer srv.Destroy()
	got := wireHistory{Flights: w.flights(cli, srv, want)}
	i, r := w.finish(&got, cli, srv)
	if want != nil {
		for side := range got.Transcript {
			wireEqual(w.t, fmt.Sprintf("peer %d transcript hash", side), got.Transcript[side], want.Transcript[side])
		}
	}
	if w.psk == nil {
		got.Traffic[0] = wireCascadeDatagram(w.t, i, r, wireTraffic{golden: want, direction: 0})
		got.Traffic[1] = wireCascadeDatagram(w.t, r, i, wireTraffic{golden: want, direction: 1})
	} else {
		// Cascade's stream API binds each session to a single stream role.
		got.Traffic[0] = wireCascadeStream(w.t, i, r, wireTraffic{golden: want})
	}
	return got, r
}

func (w wireHandshake) newPeers() (*cascade.Handshake, *cascade.Handshake) {
	w.t.Helper()
	context := []byte("archive channel\x00")
	dg := cascade.DatagramConfig{HeaderMask: w.psk == nil}
	client := cascade.ClientConfig{Identity: w.peers.alice, Peer: cascade.AnyPeer(), Context: context, Datagram: dg}
	server := cascade.ServerConfig{Identity: w.peers.bob, Peer: cascade.AnyPeer(), Context: context, Datagram: dg}
	if w.psk != nil {
		client.Peer = cascade.PinnedPeer(w.peers.bob.PublicKey())
		client.Auth = cascade.ResumeWith(w.psk, w.hint)
		server.Auth = cascade.SharedPSK(w.psk)
	}
	cli := wireOK(cascade.NewClient(client)).must(w.t)
	return cli, wireOK(cascade.NewServer(server)).must(w.t)
}

func (w wireHandshake) flights(cli, srv *cascade.Handshake, want *wireHistory) [][]byte {
	w.t.Helper()
	payloads, mode := []string{"", "", "xx client payload", ""}, pqc.ModeXX
	if w.psk != nil {
		payloads, mode = []string{"", "ik server payload"}, pqc.ModeIK
	}
	if want != nil && len(want.Flights) != len(payloads) {
		w.t.Fatalf("mode %d: archive has %d flights, want %d", mode, len(want.Flights), len(payloads))
	}
	flights := make([][]byte, len(payloads))
	for step, plain := range payloads {
		f := mustCascadeFlight(w.t, cli, []byte(plain))
		if step == 0 {
			assertPacketHeader(w.t, f, wantPacketHeader{pqc.FamilyCascade, mode, w.peers.suite.ID()})
		}
		flights[step] = f
		if want != nil {
			wireEqual(w.t, fmt.Sprintf("mode %d flight %d (%s)", mode, step+1, runtime.Version()), f, want.Flights[step])
			f = want.Flights[step]
		}
		mustCascadeRead(w.t, srv, f, plain)
		cli, srv = srv, cli
	}
	return flights
}

func (w wireHandshake) finish(h *wireHistory, cli, srv *cascade.Handshake) (*cascade.Session, *cascade.Session) {
	w.t.Helper()
	i, iInfo, err := cli.Finish()
	if err != nil {
		w.t.Fatalf("initiator Finish: %v", err)
	}
	w.t.Cleanup(i.Destroy)
	r, rInfo, err := srv.Finish()
	if err != nil {
		w.t.Fatalf("responder Finish: %v", err)
	}
	w.t.Cleanup(r.Destroy)
	assertCascadeSessionInfo(w.t, cascadeRunSpec{peers: w.peers, psk: w.psk != nil}, iInfo, rInfo)
	pattern := cascade.PatternXX
	if w.psk != nil {
		pattern = cascade.PatternIK
	}
	if iInfo.Pattern != pattern || rInfo.Pattern != pattern || !i.PeerConfirmed() || r.PeerConfirmed() {
		w.t.Fatal("wrong pattern or peer confirmation state at Finish")
	}
	wireEqual(w.t, "peer transcript agreement", iInfo.TranscriptHash[:], rInfo.TranscriptHash[:])
	h.Transcript = [2][]byte{iInfo.TranscriptHash[:], rInfo.TranscriptHash[:]}
	return i, r
}

type wireTraffic struct {
	golden    *wireHistory
	direction int
}

func (w wireTraffic) replay(t *testing.T, got []byte) []byte {
	t.Helper()
	if w.golden == nil {
		return got
	}
	want := w.golden.Traffic[w.direction]
	wireEqual(t, fmt.Sprintf("session traffic direction %d", w.direction), got, want)
	return want
}

func wireCascadeDatagram(t *testing.T, send, recv *cascade.Session, w wireTraffic) []byte {
	t.Helper()
	plain := []byte{0xde, 0xad, byte(w.direction)}
	packet := wireOK(send.Seal(plain, wireAAD)).must(t)
	archived := w.replay(t, packet)
	if _, got, err := recv.Open(archived, nil); len(got) != 0 || !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong datagram AAD: got %d bytes and %v, want ErrOpenFailed", len(got), err)
	}
	event, got, err := recv.Open(archived, wireAAD)
	wireNoError(t, err)
	if event.Kind != cascade.EventData || event.PeerJustConfirmed != (w.direction == 0) {
		t.Fatalf("unexpected datagram event: %+v", event)
	}
	wireEqual(t, "datagram plaintext", got, plain)
	return packet
}

func wireCascadeStream(t *testing.T, send, recv *cascade.Session, w wireTraffic) []byte {
	t.Helper()
	var buf bytes.Buffer
	sw, err := send.NewWriter(&buf, wireAAD)
	if err != nil {
		t.Fatalf("direction %d Cascade NewWriter: %v", w.direction, err)
	}
	first := []byte(fmt.Sprintf("direction %d", w.direction))
	writeWireStream(t, sw, first)
	archived := w.replay(t, buf.Bytes())
	got, err := readWireStream(func(r io.Reader, aad []byte) (wireStreamReader, error) {
		return wireReader(recv.NewReader(r, aad))
	}, archived, wireAAD)
	if err != nil {
		t.Fatalf("direction %d reading Cascade stream: %v", w.direction, err)
	}
	wireEqual(t, "Cascade stream plaintext", got, slices.Concat(first, wirePlain))
	return buf.Bytes()
}

func writeWireStream(t *testing.T, w wireStreamWriter, first []byte) {
	t.Helper()
	defer w.Abort()
	wireOK(w.Write(first)).must(t)
	wireNoError(t, w.Rekey())
	wireOK(w.Write(wirePlain)).must(t)
	wireNoError(t, w.Close())
}
