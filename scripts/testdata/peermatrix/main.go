// peermatrix runs one Cascade peer. Its JSON-lines protocol returns wire bytes
// and public observations, never application bytes or private key material.
package main

import (
	"bufio"
	"bytes"
	"context"
	"crypto/rand"
	"encoding/json"
	"errors"
	"io"
	"os"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/scripts/testdata/internal/consumerinfo"
	"gosuda.org/pqc/suites"
)

type command struct {
	Op, Policy, Auth, Context, Kind, Mode       string
	ID, Window, Hint, Size, Count, Limit, Chunk int
	Mask, App, WrongAAD                         bool
	Wire, Public                                []byte
}

type observation map[string]any

type peer struct {
	initiator   bool
	registry    *registry.Registry
	fixture     [32]byte
	identity    *cascade.Identity
	suite       cascade.Suite
	expected    *cascade.StaticPublicKey
	handshake   *cascade.Handshake
	session     *cascade.Session
	key, ticket *cascade.PSK
	password    *cascade.Password
	calls       int
	callbackOK  bool
	cancelRead  context.CancelFunc
	writer      *cascade.StreamWriter
	reader      *cascade.StreamReader
	in          segmentedReader
	out         segmentedWriter
	ratchet     []byte
}

var (
	errLookup = errors.New("fixture resolver unavailable")
	errPeer   = errors.New("fixture peer not authorized")
	errWrite  = errors.New("fixture transport write failed")
)

func status(err error) string {
	if err == nil {
		return "ok"
	}
	for _, entry := range []struct {
		err   error
		label string
	}{
		{pqc.ErrInvalidInput, "invalid-input"},
		{pqc.ErrInvalidKey, "invalid-key"},
		{pqc.ErrOpenFailed, "open-failed"},
		{pqc.ErrKeyDestroyed, "key-destroyed"},
		{pqc.ErrContextTooLong, "context-too-long"},
		{pqc.ErrMessageTooLarge, "too-large"},
		{pqc.ErrPolicyViolation, "policy"},
		{pqc.ErrSuiteMismatch, "suite-mismatch"},
		{pqc.ErrTruncatedStream, "truncated"},
		{pqc.ErrClosed, "closed"},
		{pqc.ErrStreamIncomplete, "incomplete"},
		{cascade.ErrNotConfirmed, "not-confirmed"},
		{context.Canceled, "canceled"},
		{io.EOF, "eof"},
		{io.ErrShortWrite, "short-write"},
		{errLookup, "lookup-error"},
		{errWrite, "write-error"},
	} {
		if errors.Is(err, entry.err) {
			return entry.label
		}
	}
	return "unexpected-error"
}

func (p *peer) reset() {
	p.handshake.Destroy()
	p.session.Destroy()
	p.key.Destroy()
	p.password.Destroy()
	p.handshake, p.session, p.key, p.password = nil, nil, nil, nil
	p.writer, p.reader, p.ratchet = nil, nil, nil
	p.in, p.out = segmentedReader{}, segmentedWriter{}
	p.calls, p.callbackOK = 0, true
}

func (p *peer) selectIdentity(id pqc.SuiteID) ([]byte, error) {
	p.reset()
	p.ticket.Destroy()
	p.ticket = nil
	p.identity.Destroy()
	e, ok := p.registry.Lookup(id)
	if !ok {
		return nil, pqc.ErrUnsupportedSuite
	}
	p.suite = e.Cascade
	original, err := p.suite.GenerateIdentity()
	if err != nil {
		return nil, err
	}
	defer original.Destroy()
	raw, err := original.ExportBinary()
	if err != nil {
		return nil, err
	}
	p.identity, err = p.suite.ParseIdentity(raw)
	clear(raw)
	if err != nil {
		return nil, err
	}
	if !original.PublicKey().Equal(p.identity.PublicKey()) {
		return nil, pqc.ErrInvalidKey
	}
	return p.identity.PublicKey().MarshalBinary()
}

type probeContextKey struct{}

type resolver struct {
	p    *peer
	kind string
	hint int
}

func (r resolver) check(ctx context.Context, key *cascade.StaticPublicKey, hint []byte) {
	r.p.calls++
	r.p.callbackOK = r.p.callbackOK && ctx.Value(probeContextKey{}) == true &&
		key.Equal(r.p.expected) && len(hint) == r.hint && bytes.Count(hint, []byte{'h'}) == len(hint)
}

func (r resolver) ResolvePSK(ctx context.Context, key *cascade.StaticPublicKey, hint []byte) (*cascade.PSK, error) {
	r.check(ctx, key, hint)
	switch r.kind {
	case "required", "optional", "destroyed":
		return r.p.key, nil
	case "unusable":
		return new(cascade.PSK), nil
	case "cancel":
		r.p.cancelRead()
		return r.p.key, nil
	case "ticket":
		return r.p.ticket, nil
	case "required-empty", "optional-empty":
		return nil, nil
	case "missing":
		return nil, cascade.ErrPSKNotFound
	case "lookup-error":
		return nil, errLookup
	default:
		return nil, pqc.ErrInvalidInput
	}
}

func (r resolver) ResolvePSKInto(ctx context.Context, key *cascade.StaticPublicKey, hint, dst []byte) error {
	r.check(ctx, key, hint)
	switch r.kind {
	case "required-into", "optional-into":
		if len(dst) != len(r.p.fixture) {
			return pqc.ErrInvalidInput
		}
		copy(dst, r.p.fixture[:])
		return nil
	case "missing-into":
		return cascade.ErrPSKNotFound
	case "error-into":
		return errLookup
	default:
		return pqc.ErrInvalidInput
	}
}

func (p *peer) start(c command) error {
	p.reset()
	pk, err := p.suite.ParseStaticPublicKey(c.Public)
	if err != nil {
		return err
	}
	p.expected = pk
	var policy cascade.PeerPolicy
	switch c.Policy {
	case "any":
		policy = cascade.AnyPeer()
	case "pin":
		policy = cascade.PinnedPeer(pk)
	case "wrong-pin":
		policy = cascade.PinnedPeer(p.identity.PublicKey())
	case "verify", "reject", "cancel":
		policy = cascade.VerifyPeer(func(ctx context.Context, candidate *cascade.StaticPublicKey) error {
			p.calls++
			p.callbackOK = p.callbackOK && ctx.Value(probeContextKey{}) == true && candidate.Equal(pk) && !p.handshake.Done()
			if c.Policy == "cancel" {
				p.cancelRead()
			}
			if c.Policy == "reject" || !p.callbackOK {
				return errPeer
			}
			return nil
		})
	case "unset":
	default:
		return pqc.ErrInvalidInput
	}
	var client cascade.ClientAuth
	var server cascade.ServerAuth
	switch c.Auth {
	case "":
	case "psk", "wrong-psk", "resume", "required", "optional", "destroyed", "cancel":
		raw := p.fixture
		if c.Auth == "wrong-psk" {
			raw[0] ^= 1
		}
		p.key, err = cascade.ImportPSK(raw[:])
		clear(raw[:])
		if err != nil {
			return err
		}
		client, server = cascade.SharedPSK(p.key), cascade.SharedPSK(p.key)
		if c.Auth == "resume" {
			client = cascade.ResumeWith(p.key, bytes.Repeat([]byte{'h'}, c.Hint))
		}
		if c.Auth == "destroyed" {
			p.key.Destroy()
		}
	case "password", "wrong-password":
		raw := []byte("peer matrix synthetic password")
		if c.Auth == "wrong-password" {
			raw[0] ^= 1
		}
		p.password, err = cascade.NewPassword(raw)
		clear(raw)
		if err != nil {
			return err
		}
		client, server = cascade.PasswordAuth(p.password), cascade.PasswordAuth(p.password)
	case "ticket", "required-empty", "optional-empty", "missing", "unusable", "lookup-error", "required-into", "optional-into", "missing-into", "error-into":
		if c.Auth == "ticket" && p.initiator {
			client = cascade.ResumeWith(p.ticket, bytes.Repeat([]byte{'h'}, c.Hint))
		}
	default:
		return pqc.ErrInvalidInput
	}
	r := resolver{p, c.Auth, c.Hint}
	switch c.Auth {
	case "required", "ticket", "required-empty", "lookup-error", "cancel":
		server = cascade.RequireResolvedPSK(r)
	case "optional", "optional-empty", "missing", "unusable", "destroyed":
		server = cascade.OptionalResolvedPSK(r)
	case "required-into", "error-into":
		server = cascade.RequireResolvedPSKInto(r)
	case "optional-into", "missing-into":
		server = cascade.OptionalResolvedPSKInto(r)
	}
	d := cascade.DatagramConfig{HeaderMask: c.Mask, ReplayWindow: c.Window}
	if p.initiator {
		p.handshake, err = cascade.NewClient(cascade.ClientConfig{Identity: p.identity, Peer: policy, Auth: client, Context: []byte(c.Context), Datagram: d})
	} else {
		p.handshake, err = cascade.NewServer(cascade.ServerConfig{Identity: p.identity, Peer: policy, Auth: server, Context: []byte(c.Context), Datagram: d})
	}
	return err
}

var flightPayload = []byte("peer-matrix-flight")

func (p *peer) execute(c command) (observation, error) {
	switch c.Op {
	case "build":
		return consumerinfo.Current(), nil
	case "identity":
		pk, err := p.selectIdentity(pqc.SuiteID(c.ID))
		return observation{"public": pk, "identity_roundtrip": err == nil}, err
	case "start":
		err := p.start(c)
		return observation{"handshake": p.handshake != nil}, err
	case "write-flight":
		var app []byte
		if c.App {
			app = flightPayload
		}
		wire, err := p.handshake.WriteFlight(nil, app)
		return observation{"wire": wire, "size": len(wire)}, err
	case "read-flight":
		ctx, cancel := context.WithCancel(context.WithValue(context.Background(), probeContextKey{}, true))
		p.cancelRead = cancel
		app, err := p.handshake.ReadFlightContext(ctx, c.Wire)
		cancel()
		p.cancelRead = nil
		defer clear(app)
		return observation{"size": len(app), "app": bytes.Equal(app, flightPayload), "calls": p.calls, "callback_ok": p.callbackOK}, err
	case "finish":
		done := p.handshake.Done()
		session, info, err := p.handshake.Finish()
		o := observation{"done": done, "session": session != nil, "info": info != nil}
		if err != nil {
			return o, err
		}
		p.session = session
		pattern := "unexpected"
		if info.Pattern == cascade.PatternXX {
			pattern = "XX"
		}
		if info.Pattern == cascade.PatternIK {
			pattern = "IK"
		}
		o["pattern"], o["used_psk"], o["peer_match"] = pattern, info.UsedPSK, info.PeerStatic.Equal(p.expected)
		o["suite"], o["transcript"] = int(info.Suite.ID()), info.TranscriptHash[:]
		return o, nil
	case "confirm", "remember":
		raw, id, err := p.session.NextPSK()
		defer clear(raw[:])
		if err == nil && c.Op == "remember" {
			p.ticket.Destroy()
			p.ticket, err = cascade.ImportPSK(raw[:])
		}
		return observation{"confirmed": p.session.PeerConfirmed(), "zero_on_error": err == nil || (raw == [32]byte{} && id == [8]byte{})}, err
	case "destroy":
		p.session.Destroy()
		return nil, nil
	default:
		return p.transport(c)
	}
}

func provision(path string) error {
	var fixture [32]byte
	defer clear(fixture[:])
	if _, err := rand.Read(fixture[:]); err != nil {
		return err
	}
	f, err := os.OpenFile(path, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0o600)
	if err != nil {
		return err
	}
	_, err = f.Write(fixture[:])
	return errors.Join(err, f.Close())
}

func run() error {
	if len(os.Args) == 3 && os.Args[1] == "provision" {
		return provision(os.Args[2])
	}
	if len(os.Args) != 3 || (os.Args[1] != "initiator" && os.Args[1] != "responder") {
		return pqc.ErrInvalidInput
	}
	b := registry.NewBuilder()
	if err := b.AddBaseline(); err != nil {
		return err
	}
	if err := b.Add(registry.FromCascade(suites.CascadeAlternative()), registry.FromCascade(suites.CascadeConservative()),
		registry.FromCascade(suites.CascadeConservativeAlt()), registry.FromCascade(suites.CascadeHybridAES())); err != nil {
		return err
	}
	p := peer{initiator: os.Args[1] == "initiator", registry: b.Build()}
	defer func() { p.reset(); p.identity.Destroy(); p.ticket.Destroy(); clear(p.fixture[:]) }()
	f, err := os.Open(os.Args[2])
	if err != nil {
		return err
	}
	_, err = io.ReadFull(f, p.fixture[:])
	if err = errors.Join(err, f.Close()); err != nil {
		return err
	}
	dec, enc := json.NewDecoder(bufio.NewReader(os.Stdin)), json.NewEncoder(os.Stdout)
	for {
		var c command
		if err := dec.Decode(&c); err != nil {
			if errors.Is(err, io.EOF) {
				return nil
			}
			return err
		}
		o, err := p.execute(c)
		if o == nil {
			o = make(observation)
		}
		o["status"] = status(err)
		if err := enc.Encode(o); err != nil {
			return err
		}
	}
}

func main() {
	if err := run(); err != nil {
		_, _ = os.Stderr.WriteString("peer command failed: " + status(err) + "\n")
		os.Exit(1)
	}
}
