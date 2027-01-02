// Compiled into suites_test only by scripts/check_protocol_traces.py.
package suites_test

import (
	"bytes"
	"errors"
	"io"
	"testing"
	"testing/cryptotest"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/sealbox"
)

func TestProtocolTrace(t *testing.T) {
	r := wireRegistry(t)
	for _, f := range decodeWireFixture[[]wireCascadeFixture](t, wireCascadeFile) {
		if f.Spec.ID != 0x24 && f.Spec.ID != 0x25 {
			continue
		}
		s, ok := r.LookupCascade(f.Spec.ID)
		if !ok {
			t.Fatal("missing three-stage Cascade suite")
		}
		f.Spec = wireSpec(t, f.Spec, f.Spec.ID)
		wireCascadeSessions(t, s, f.wireFixture, &f)
	}
	for _, f := range loadWireFixtures(t, wireBoxesFile) {
		if wireSLH(f.Spec.ID) {
			s, ok := r.LookupAuthBox(f.Spec.ID)
			if !ok {
				t.Fatal("missing SLH-DSA AuthBox suite")
			}
			f.Spec = wireSpec(t, f.Spec, f.Spec.ID)
			traceStream(t, s, f, false)
			traceStream(t, s, f, true)
			continue
		}
		if f.Spec.ID == 0x31 || f.Spec.ID == 0x32 {
			s, ok := r.LookupSealBox(f.Spec.ID)
			if !ok {
				t.Fatal("missing SealBox suite")
			}
			f.Spec = wireSpec(t, f.Spec, f.Spec.ID)
			traceSealBoxStreamPSK(t, s, f)
		}
	}
}

// Replay the same initial state but cut the last byte of the incoming flight.
// A failure on the second flight must not publish the responder payload.
func traceRejectedFlights(w wireHandshake, history *wireHistory) {
	t := w.t
	id := w.peers.suite.ID()
	for i, packet := range history.Flights {
		cryptotest.SetGlobalRandom(t, uint64(id)<<32|1)
		client, server := w.newPeers()
		t.Cleanup(client.Destroy)
		t.Cleanup(server.Destroy)
		receiver := server
		if i == 1 {
			wireEqual(t, "IK rejection setup", mustCascadeFlight(t, client, nil), history.Flights[0])
			receiver = client
		}
		println("PQC32:begin", id, "reject", i)
		got, err := receiver.ReadFlight(packet[:len(packet)-1])
		if !errors.Is(err, pqc.ErrOpenFailed) || len(got) != 0 || receiver.Done() {
			t.Fatalf("truncated flight %d: payload length %d, error %v", i+1, len(got), err)
		}
		if session, info, err := receiver.Finish(); session != nil || info != nil || err == nil {
			t.Fatalf("truncated flight %d produced a session or peer info", i+1)
		}
		println("PQC32:end")
	}
}

func traceStream(t *testing.T, s authbox.Suite, f wireFixture, delegated bool) {
	t.Helper()
	id := f.Spec.ID
	sk := wireKey(t, f, pqc.KeyKindAuthSK, s.ParseSigningKey)
	recipient := wireKey(t, f, pqc.KeyKindAuthRecipSK, s.ParseRecipientPrivateKey)
	cfg := authbox.WriterConfig{ChunkSize: wireChunk, EphemeralDelegate: delegated}
	archived := f.Packets[pqc.ModeStream]
	mode := "direct"
	if delegated {
		archived, mode = f.FullDelegate, "delegate"
	}
	first := wireStreamFirst(id, pqc.ModeStream)
	var buf bytes.Buffer
	println("PQC32:begin", id, mode, "send")
	writer := wireOK(sk.NewWriterToWithConfig(&buf, recipient.PublicKey(), wireAAD, cfg)).must(t)
	writeWireStream(t, writer, first)
	println("PQC32:end")
	open := func(src io.Reader, aad []byte) (wireStreamReader, error) {
		return wireReader(recipient.NewReaderFromWithConfig(src, sk.VerifyKey(), aad, authbox.ReaderConfig{MaxChunkSize: wireChunk}))
	}
	for _, packet := range [][]byte{buf.Bytes(), archived} {
		println("PQC32:begin", id, mode, "receive")
		got, err := readWireStream(open, packet, wireAAD)
		wireNoError(t, err)
		wireEqual(t, "signed stream", got, append(bytes.Clone(first), wirePlain...))
		println("PQC32:end")
	}
	bad := bytes.Clone(archived)
	bad[len(bad)-1] ^= 1
	println("PQC32:begin", id, mode, "reject")
	got, err := readWireStream(open, bad, wireAAD)
	if !errors.Is(err, pqc.ErrOpenFailed) || !bytes.Equal(got, first) {
		t.Fatalf("corrupt final frame: returned %d bytes, error %v", len(got), err)
	}
	println("PQC32:end")
}

func traceSealBoxStreamPSK(t *testing.T, s sealbox.Suite, f wireFixture) {
	t.Helper()
	id := f.Spec.ID
	recipient := wireKey(t, f, pqc.KeyKindSealSK, s.ParsePrivateKey)
	psk := wireOK(sealbox.ImportPSK(wirePSKBytes)).must(t)
	defer psk.Destroy()
	cfg := sealbox.WriterConfig{ChunkSize: wireChunk}
	first := wirePlain
	var buf bytes.Buffer
	println("PQC32:begin", id, "sealbox_psk", "send")
	writer := wireOK(recipient.PublicKey().NewWriterWithPSKWithConfig(&buf, psk, wireAAD, cfg)).must(t)
	writeWireStream(t, writer, first)
	println("PQC32:end")
	open := func(src io.Reader, aad []byte) (wireStreamReader, error) {
		return wireReader(recipient.NewReaderWithPSKWithConfig(src, psk, aad, sealbox.ReaderConfig{MaxChunkSize: wireChunk}))
	}
	packet := buf.Bytes()
	println("PQC32:begin", id, "sealbox_psk", "receive")
	got, err := readWireStream(open, packet, wireAAD)
	wireNoError(t, err)
	wireEqual(t, "sealbox psk stream", got, append(bytes.Clone(first), wirePlain...))
	println("PQC32:end")

	bad := bytes.Clone(packet)
	bad[len(bad)-1] ^= 1
	println("PQC32:begin", id, "sealbox_psk", "reject")
	got, err = readWireStream(open, bad, wireAAD)
	if !errors.Is(err, pqc.ErrOpenFailed) || !bytes.Equal(got, first) {
		t.Fatalf("corrupt sealbox psk final frame: returned %d bytes, error %v", len(got), err)
	}
	println("PQC32:end")
}
