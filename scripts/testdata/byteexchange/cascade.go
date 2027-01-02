package main

import (
	"bytes"
	"fmt"
	"io"
	"slices"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
	"gosuda.org/pqc/registry"
)

var cascadeContext = []byte("archive channel\x00")

type cascadeFixture struct {
	wireFixture
	XX, IK struct{ Flights [][]byte }
}

type peers struct {
	alice, bob *cascade.Identity
	alicePK    *cascade.StaticPublicKey
	spec       pqc.SuiteSpec
}

func (p *probe) cascadeCorpus(r *registry.Registry) {
	fixtures := readCompressed[[]cascadeFixture](p, archive{
		"suites/testdata/wire-v3-cascade.json.gz",
		"06fd7cb105bca4c74dd82536fe4f224b443f8dabc768859701b80fbe3358adde",
	})
	p.require(len(fixtures) == 6, "expected six Cascade suites")
	for i, f := range fixtures {
		id := pqc.SuiteID(0x21 + i)
		p.scope = fmt.Sprintf("Wire v3/Cascade/%02x", id)
		s, ok := r.LookupCascade(id)
		p.require(ok && f.Spec.ID == id, "missing Cascade suite %02x", id)
		p.cascadeSuite(s, f)
	}
}

func (p *probe) cascadeSuite(s cascade.Suite, f cascadeFixture) {
	alice := wireKey(p, f.wireFixture, pqc.KeyKindCascadeStaticSK, s.ParseIdentity)
	defer alice.Destroy()
	alicePK := wireKey(p, f.wireFixture, pqc.KeyKindCascadeStaticPK, s.ParseStaticPublicKey)
	p.equal("derived Cascade public key", checked(alice.PublicKey().MarshalBinary()).get(p), f.Keys[pqc.KeyKindCascadeStaticPK])
	// The responder's public test seed is defined by the Wire v3 archive.
	bob := checked(s.ImportIdentitySeed(bytes.Repeat([]byte{0xb2}, len(f.Keys[pqc.KeyKindCascadeStaticSK])-2))).get(p)
	defer bob.Destroy()
	pair := peers{alice, bob, alicePK, f.Spec}
	p.require(len(f.XX.Flights) == 4 && len(f.IK.Flights) == 2, "unexpected archived flight counts")
	p.archivedStart(pair, f.XX.Flights[0], pqc.ModeXX)
	p.archivedStart(pair, f.IK.Flights[0], pqc.ModeIK)
	p.freshCascade(pair)
}

func (p *probe) archivedStart(pair peers, flight []byte, mode pqc.Mode) {
	// The later archived flights and traffic require the original ephemeral
	// handshake state. The production probe only replays the initiator bytes
	// a new responder can read without that state.
	policy := cascade.AnyPeer()
	if mode == pqc.ModeIK {
		policy = cascade.PinnedPeer(pair.alicePK)
	}
	srv := checked(cascade.NewServer(cascade.ServerConfig{
		Identity: pair.bob, Peer: policy, Context: cascadeContext,
	})).get(p)
	defer srv.Destroy()
	p.packetHeader(flight, pair.spec, mode)
	got := checked(srv.ReadFlight(flight)).get(p)
	p.require(len(got) == 0, "unexpected application data in archived initiator flight")
	p.record(fmt.Sprintf("accepted archived first flight mode %d", mode), flight)
}

func (p *probe) freshCascade(pair peers) {
	dg := cascade.DatagramConfig{HeaderMask: true}
	client := cascade.ClientConfig{Identity: pair.alice, Peer: cascade.AnyPeer(), Context: cascadeContext, Datagram: dg}
	server := cascade.ServerConfig{Identity: pair.bob, Peer: cascade.AnyPeer(), Context: cascadeContext, Datagram: dg}
	xx := p.exchangeCascade(pair, client, server, pqc.ModeXX)
	defer xx.destroy()
	_, _, err := xx.r.NextPSK()
	p.reject(err, cascade.ErrNotConfirmed)
	p.datagram(xx.i, xx.r, []byte{0xde, 0xad, 0}, true)
	p.datagram(xx.r, xx.i, []byte{0xde, 0xad, 1}, false)
	iSeed, iHint, err := xx.i.NextPSK()
	p.check(err)
	rSeed, rHint, err := xx.r.NextPSK()
	p.check(err)
	p.equal("resumption hint", iHint[:], rHint[:])
	iPSK := checked(cascade.ImportPSK(iSeed[:])).get(p)
	defer iPSK.Destroy()
	rPSK := checked(cascade.ImportPSK(rSeed[:])).get(p)
	defer rPSK.Destroy()
	client.Peer, server.Peer = cascade.PinnedPeer(pair.bob.PublicKey()), cascade.PinnedPeer(pair.alicePK)
	client.Auth, server.Auth = cascade.ResumeWith(iPSK, iHint[:]), cascade.SharedPSK(rPSK)
	ik := p.exchangeCascade(pair, client, server, pqc.ModeIK)
	defer ik.destroy()
	ops := streams{
		open: func(r io.Reader) streamReader { return checked(ik.r.NewReader(r, wireAAD)).get(p) },
		seal: func(w io.Writer) streamWriter { return checked(ik.i.NewWriter(w, wireAAD)).get(p) },
	}
	p.exact("resumed IK stream payload", readStream(p, ops, writeStream(p, ops, msg)), slices.Concat(msg, wirePlain))
	p.require(ik.r.PeerConfirmed(), "resumed responder was not confirmed by stream input")
}

type sessions struct{ i, r *cascade.Session }

func (s sessions) destroy() {
	s.i.Destroy()
	s.r.Destroy()
}

func (p *probe) exchangeCascade(pair peers, client cascade.ClientConfig, server cascade.ServerConfig, mode pqc.Mode) sessions {
	cli := checked(cascade.NewClient(client)).get(p)
	defer cli.Destroy()
	srv := checked(cascade.NewServer(server)).get(p)
	defer srv.Destroy()
	payloads, pattern := []string{"", "", "xx client payload", ""}, cascade.PatternXX
	if mode == pqc.ModeIK {
		payloads, pattern = []string{"", "ik server payload"}, cascade.PatternIK
	}
	from, to := cli, srv
	for i, plain := range payloads {
		flight := checked(from.WriteFlight(nil, []byte(plain))).get(p)
		if i == 0 {
			p.packetHeader(flight, pair.spec, mode)
		}
		got := checked(to.ReadFlight(flight)).get(p)
		p.exact(fmt.Sprintf("fresh mode %d flight %d payload", mode, i+1), got, []byte(plain))
		from, to = to, from
	}
	return p.finishCascade(pair, cli, srv, pattern)
}

func (p *probe) finishCascade(pair peers, cli, srv *cascade.Handshake, pattern cascade.Pattern) sessions {
	i, iInfo, err := cli.Finish()
	p.check(err)
	r, rInfo, err := srv.Finish()
	p.check(err)
	p.require(iInfo.Pattern == pattern && rInfo.Pattern == pattern, "wrong negotiated pattern")
	p.require(iInfo.UsedPSK == (pattern == cascade.PatternIK) && rInfo.UsedPSK == iInfo.UsedPSK, "wrong negotiated PSK mode")
	p.require(iInfo.PeerStatic.Equal(pair.bob.PublicKey()) && rInfo.PeerStatic.Equal(pair.alicePK), "wrong authenticated peer key")
	p.equal("live transcript hashes", iInfo.TranscriptHash[:], rInfo.TranscriptHash[:])
	p.require(i.PeerConfirmed() && !r.PeerConfirmed(), "wrong confirmation state at Finish")
	return sessions{i, r}
}

func (p *probe) datagram(send, recv *cascade.Session, plain []byte, confirm bool) {
	packet := checked(send.Seal(plain, wireAAD)).get(p)
	_, got, err := recv.Open(packet, nil)
	p.reject(err, pqc.ErrOpenFailed)
	p.require(len(got) == 0 && recv.PeerConfirmed() != confirm, "bad AAD released output or changed confirmation")
	event, got, err := recv.Open(packet, wireAAD)
	p.check(err)
	p.require(event.Kind == cascade.EventData && event.PeerJustConfirmed == confirm && recv.PeerConfirmed(), "wrong datagram event")
	p.exact("fresh XX datagram payload", got, plain)
}
