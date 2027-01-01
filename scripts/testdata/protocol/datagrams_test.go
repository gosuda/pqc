// Compiled into suites_test only by the datagram correspondence overlay.
package suites_test

import (
	"bytes"
	"errors"
	"fmt"
	"testing"
	"testing/cryptotest"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
)

const cvHeaderWindow = 5

var cvHeaderData = []byte("datagram trace payload")

func TestCVHeaderTrace(t *testing.T) {
	r := wireRegistry(t)
	for _, f := range decodeWireFixture[[]wireCascadeFixture](t, wireCascadeFile) {
		id := f.Spec.ID
		if id != 0x21 && id != 0x22 && id != 0x26 {
			continue
		}
		t.Run(fmt.Sprintf("%02x", id), func(t *testing.T) {
			s, ok := r.LookupCascade(id)
			if !ok {
				t.Fatal("missing Cascade suite")
			}
			f.Spec = wireSpec(t, f.Spec, id)
			a := wireKey(t, f.wireFixture, pqc.KeyKindCascadeStaticSK, s.ParseIdentity)
			b := wireOK(s.ImportIdentitySeed(bytes.Repeat([]byte{0xb2}, len(f.Keys[pqc.KeyKindCascadeStaticSK])-2))).must(t)
			t.Cleanup(b.Destroy)
			cryptotest.SetGlobalRandom(t, uint64(id)<<32)
			dg := cascade.DatagramConfig{HeaderMask: true, ReplayWindow: cvHeaderWindow}
			ctx := []byte("archive channel\x00")
			cli := wireOK(cascade.NewClient(cascade.ClientConfig{Identity: a, Peer: cascade.AnyPeer(), Context: ctx, Datagram: dg})).must(t)
			t.Cleanup(cli.Destroy)
			srv := wireOK(cascade.NewServer(cascade.ServerConfig{Identity: b, Peer: cascade.AnyPeer(), Context: ctx, Datagram: dg})).must(t)
			t.Cleanup(srv.Destroy)
			run := wireHandshake{t: t, peers: cascadePeers{suite: s, alice: a, bob: b}}
			println("PQC33H:begin", id, "both", "setup")
			h := wireHistory{Flights: run.flights(cli, srv, &f.XX)}
			i, responder := run.finish(&h, cli, srv)
			println("PQC33H:end")
			cvHeaderExercise(t, id, i, responder)
		})
	}
}

type cvHeaderFlow struct {
	t          *testing.T
	id         pqc.SuiteID
	dir        string
	send, recv *cascade.Session
}

func (f cvHeaderFlow) begin(name string) {
	println("PQC33H:begin", f.id, f.dir, name)
}

func (f cvHeaderFlow) seal(name string) []byte {
	f.t.Helper()
	f.begin(name)
	packet := wireOK(f.send.Seal(cvHeaderData, wireAAD)).must(f.t)
	println("PQC33H:end")
	return packet
}

func (f cvHeaderFlow) open(name string, packet []byte, epoch uint32, seq uint64) {
	f.t.Helper()
	f.begin(name)
	f.checkOpen(packet, epoch, seq)
	println("PQC33H:end")
}

func (f cvHeaderFlow) checkOpen(packet []byte, epoch uint32, seq uint64) {
	f.t.Helper()
	ev, got, err := f.recv.Open(packet, wireAAD)
	if err != nil || ev.Kind != cascade.EventData || ev.Epoch != epoch || ev.Seq != seq || !bytes.Equal(got, cvHeaderData) {
		f.t.Fatal("unexpected authenticated datagram outcome")
	}
}

func (f cvHeaderFlow) reject(name string, packet, aad []byte) {
	f.t.Helper()
	f.begin(name)
	ev, got, err := f.recv.Open(packet, aad)
	if !errors.Is(err, pqc.ErrOpenFailed) || ev.Kind != 0 || len(ev.RatchetInit) != 0 || len(got) != 0 {
		f.t.Fatal("rejected datagram published an event or payload, or returned the wrong error")
	}
	println("PQC33H:end")
}

func (f cvHeaderFlow) expirePrevious() {
	f.t.Helper()
	f.begin("grace")
	for seq := uint64(1); seq <= 2*cvHeaderWindow; seq++ {
		packet := wireOK(f.send.Seal(cvHeaderData, wireAAD)).must(f.t)
		f.checkOpen(packet, 1, seq)
	}
	println("PQC33H:end")
}

func cvHeaderExercise(t *testing.T, id pqc.SuiteID, initiator, responder *cascade.Session) {
	i := cvHeaderFlow{t: t, id: id, dir: "i2r", send: initiator, recv: responder}
	r := cvHeaderFlow{t: t, id: id, dir: "r2i", send: responder, recv: initiator}
	flows := [...]cvHeaderFlow{i, r}
	var initial, delayed, expired [2][]byte
	for n, f := range flows {
		initial[n] = f.seal("seal0")
		f.open("open0", initial[n], 0, 0)
		f.reject("duplicate0", initial[n], wireAAD)
		delayed[n] = f.seal("hold0")
		expired[n] = f.seal("hold_expired0")
	}

	i.begin("ratchet_init")
	init := wireOK(initiator.AppendKEMRatchetInit(nil, wireAAD)).must(t)
	ev, _, err := responder.Open(init, wireAAD)
	if err != nil || ev.Kind != cascade.EventKEMRatchetInit || ev.Epoch != 0 || ev.Seq != 3 || len(ev.RatchetInit) == 0 {
		t.Fatal("ratchet init was not authenticated at epoch zero")
	}
	println("PQC33H:end")
	r.begin("ratchet_resp")
	resp := wireOK(responder.AppendKEMRatchetResp(nil, ev.RatchetInit, wireAAD)).must(t)
	ev, _, err = initiator.Open(resp, wireAAD)
	if err != nil || ev.Kind != cascade.EventKEMRatchetComplete || ev.Epoch != 0 || ev.Seq != 3 {
		t.Fatal("ratchet response was not authenticated at epoch zero")
	}
	println("PQC33H:end")

	badAAD := append(bytes.Clone(wireAAD), 0)
	for n, f := range flows {
		packet := f.seal("seal1")
		f.reject("bad_aad1", packet, badAAD)
		if n == 0 {
			// Rejection at the ratchet responder must not advance its send epoch.
			probe := r.seal("still_seal0")
			r.open("still_open0", probe, 0, 4)
		}
		f.open("open1", packet, 1, 0)
		f.reject("duplicate1", packet, wireAAD)
	}

	for n, f := range flows {
		f.reject("replay_old0", initial[n], wireAAD)
		f.open("delayed0", delayed[n], 0, 1)
		f.reject("duplicate_delayed0", delayed[n], wireAAD)
		f.expirePrevious()
		f.reject("expired0", expired[n], wireAAD)
	}
}
