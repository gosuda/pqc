package cascade_test

import (
	"bytes"
	"context"
	"encoding"
	"errors"
	"reflect"
	"testing"
	"time"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
)

func assertConstructorError(t *testing.T, h *cascade.Handshake, got, want error) {
	t.Helper()
	if h != nil || !errors.Is(got, want) {
		h.Destroy()
		t.Fatalf("constructor = (handshake %t, %v), want (nil, %v)", h != nil, got, want)
	}
}

func mustClient(t *testing.T, cfg cascade.ClientConfig) *cascade.Handshake {
	t.Helper()
	h, err := cascade.NewClient(cfg)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(h.Destroy)
	return h
}

func mustServer(t *testing.T, cfg cascade.ServerConfig) *cascade.Handshake {
	t.Helper()
	h, err := cascade.NewServer(cfg)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(h.Destroy)
	return h
}

func resolverTestFlight(t *testing.T, cfg cascade.ClientConfig) []byte {
	t.Helper()
	return mustFlight(t, mustClient(t, cfg), nil)
}

func assertHandshakeRejected(t *testing.T, h *cascade.Handshake) {
	t.Helper()
	if h.Done() {
		t.Fatal("rejected handshake is done")
	}
	if flight, err := h.WriteFlight(nil, []byte("must not send")); len(flight) != 0 || err == nil {
		t.Fatalf("WriteFlight after rejection = (%d bytes, %v)", len(flight), err)
	}
	if s, info, err := h.Finish(); s != nil || info != nil || err == nil {
		t.Fatalf("Finish after rejection returned session=%t info=%t err=%v", s != nil, info != nil, err)
	}
}

func TestCascadeSecretIdentityDoesNotMarshalAutomatically(t *testing.T) {
	id := mustIdentity(t, cascade.Default())
	for _, typ := range []reflect.Type{reflect.TypeFor[cascade.Identity](), reflect.TypeFor[*cascade.Identity]()} {
		if typ.Implements(reflect.TypeFor[encoding.BinaryMarshaler]()) || typ.Implements(reflect.TypeFor[encoding.BinaryAppender]()) {
			t.Fatalf("%v exposes an automatic binary encoder", typ)
		}
	}
	key := id.PublicKey()
	dst := []byte("prefix")
	appended, err := key.AppendBinary(bytes.Clone(dst))
	if err != nil {
		t.Fatal(err)
	}
	bin, err := key.MarshalBinary()
	if err != nil || !bytes.Equal(appended, append(dst, bin...)) {
		t.Fatalf("AppendBinary differs from MarshalBinary: %v", err)
	}
}

func TestCascadeRequiresExplicitPeerPolicy(t *testing.T) {
	s := cascade.Default()
	id := mustIdentity(t, s)
	otherSuite := mustIdentity(t, cascade.NIST())
	for _, tc := range []struct {
		name string
		peer cascade.PeerPolicy
		want error
	}{
		{"missing", cascade.PeerPolicy{}, pqc.ErrInvalidInput},
		{"nil-verifier", cascade.VerifyPeer(nil), pqc.ErrInvalidInput},
		{"nil-pin", cascade.PinnedPeer(nil), pqc.ErrInvalidKey},
		{"other-suite", cascade.PinnedPeer(otherSuite.PublicKey()), pqc.ErrSuiteMismatch},
	} {
		t.Run(tc.name, func(t *testing.T) {
			h, err := cascade.NewClient(cascade.ClientConfig{Identity: id, Peer: tc.peer})
			assertConstructorError(t, h, err, tc.want)
			h, err = cascade.NewServer(cascade.ServerConfig{Identity: id, Peer: tc.peer})
			assertConstructorError(t, h, err, tc.want)
		})
	}
}

func TestCascadeRejectsTypedNilResolver(t *testing.T) {
	id := mustIdentity(t, cascade.Default())
	var borrowed resolverFunc
	var into resolverIntoFunc
	for _, auth := range []cascade.ServerAuth{
		cascade.OptionalResolvedPSK(borrowed), cascade.RequireResolvedPSK(borrowed),
		cascade.OptionalResolvedPSKInto(into), cascade.RequireResolvedPSKInto(into),
	} {
		h, err := cascade.NewServer(cascade.ServerConfig{Identity: id, Peer: cascade.AnyPeer(), Auth: auth})
		assertConstructorError(t, h, err, pqc.ErrInvalidInput)
	}
}

func TestCascadeConfigBoundaries(t *testing.T) {
	s := cascade.Default()
	alice, bob := mustIdentity(t, s), mustIdentity(t, s)
	psk := mustPSK(t, make([]byte, 32))
	base := cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())}
	for _, tc := range []struct {
		name string
		edit func(*cascade.ClientConfig)
		want error
	}{
		{"context", func(c *cascade.ClientConfig) { c.Context = make([]byte, 256) }, pqc.ErrContextTooLong},
		{"hint", func(c *cascade.ClientConfig) { c.Auth = cascade.ResumeWith(psk, make([]byte, 1025)) }, pqc.ErrInvalidInput},
		{"resume-xx", func(c *cascade.ClientConfig) { c.Peer, c.Auth = cascade.AnyPeer(), cascade.ResumeWith(psk, nil) }, pqc.ErrInvalidInput},
		{"negative-window", func(c *cascade.ClientConfig) { c.Datagram.ReplayWindow = -1 }, pqc.ErrInvalidInput},
		{"oversized-window", func(c *cascade.ClientConfig) { c.Datagram.ReplayWindow = cascade.MaxReplayWindow + 1 }, pqc.ErrInvalidInput},
	} {
		t.Run(tc.name, func(t *testing.T) {
			cfg := base
			tc.edit(&cfg)
			h, err := cascade.NewClient(cfg)
			assertConstructorError(t, h, err, tc.want)
		})
	}
}

func TestCascadeVerifierGatesXXFlights(t *testing.T) {
	s := cascade.Default()
	alice, bob := mustIdentity(t, s), mustIdentity(t, s)
	t.Run("client-rejects", func(t *testing.T) {
		cli := mustClient(t, cascade.ClientConfig{Identity: alice, Peer: cascade.VerifyPeer(rejectPeer)})
		srv := mustServer(t, cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()})
		mustRead(t, srv, mustFlight(t, cli, nil), "")
		rejectFlight(t, cli, mustFlight(t, srv, nil))
	})
	t.Run("server-rejects", func(t *testing.T) {
		cli := mustClient(t, cascade.ClientConfig{Identity: alice, Peer: cascade.AnyPeer()})
		srv := mustServer(t, cascade.ServerConfig{Identity: bob, Peer: cascade.VerifyPeer(rejectPeer)})
		mustRead(t, srv, mustFlight(t, cli, nil), "")
		mustRead(t, cli, mustFlight(t, srv, nil), "")
		rejectFlight(t, srv, mustFlight(t, cli, nil))
	})
	t.Run("legacy-payload-requires-any-peer", func(t *testing.T) {
		cli := mustClient(t, cascade.ClientConfig{Identity: alice, Peer: cascade.AnyPeer()})
		srv := mustServer(t, cascade.ServerConfig{Identity: bob, Peer: cascade.PinnedPeer(alice.PublicKey())})
		mustRead(t, srv, mustFlight(t, cli, nil), "")
		mustRead(t, cli, mustFlight(t, srv, nil), "")
		rejectFlight(t, srv, mustFlight(t, cli, []byte("legacy data")))
	})
}

func rejectPeer(context.Context, *cascade.StaticPublicKey) error { return errors.New("untrusted peer") }

func rejectFlight(t *testing.T, h *cascade.Handshake, flight []byte) {
	t.Helper()
	if data, err := h.ReadFlight(flight); len(data) != 0 || !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("untrusted ReadFlight = (%d bytes, %v)", len(data), err)
	}
	assertHandshakeRejected(t, h)
}

func TestCascadeVerifierRunsWithoutHandshakeLock(t *testing.T) {
	s := cascade.Default()
	alice, bob := mustIdentity(t, s), mustIdentity(t, s)
	var cli *cascade.Handshake
	verify := cascade.VerifyPeer(func(_ context.Context, peer *cascade.StaticPublicKey) error {
		if cli.Done() || !peer.Equal(bob.PublicKey()) {
			return errors.New("wrong candidate or early handshake completion")
		}
		if b, err := cli.WriteFlight(nil, nil); len(b) != 0 || !errors.Is(err, pqc.ErrInvalidInput) {
			return errors.New("handshake advanced before approval")
		}
		return nil
	})
	cli = mustClient(t, cascade.ClientConfig{Identity: alice, Peer: verify})
	srv := mustServer(t, cascade.ServerConfig{Identity: bob, Peer: cascade.PinnedPeer(alice.PublicKey())})
	mustRead(t, srv, mustFlight(t, cli, nil), "")
	mustRead(t, cli, mustFlight(t, srv, nil), "")
	if b, err := cli.WriteFlight(nil, []byte("legacy")); len(b) != 0 || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("XX F3 WriteFlight = (%d bytes, %v)", len(b), err)
	}
	mustRead(t, srv, mustFlight(t, cli, nil), "")
	mustRead(t, cli, mustFlight(t, srv, nil), "")
	sp := finishPair(t, cli, srv)
	verifyInitialConfirmationState(t, sp)
}

func TestCascadeServerIKPolicyBeforeResponse(t *testing.T) {
	s := cascade.Default()
	alice, bob := mustIdentity(t, s), mustIdentity(t, s)
	f1 := resolverTestFlight(t, cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())})
	for _, policy := range []cascade.PeerPolicy{cascade.PinnedPeer(bob.PublicKey()), cascade.VerifyPeer(rejectPeer)} {
		srv := mustServer(t, cascade.ServerConfig{Identity: bob, Peer: policy})
		rejectFlight(t, srv, f1)
	}
}

type resolverIntoFunc func(context.Context, *cascade.StaticPublicKey, []byte, []byte) error

func (f resolverIntoFunc) ResolvePSKInto(ctx context.Context, peer *cascade.StaticPublicKey, hint, dst []byte) error {
	return f(ctx, peer, hint, dst)
}

func TestCascadeResolverIntoCopiesConfig(t *testing.T) {
	s := cascade.Default()
	alice, bob := mustIdentity(t, s), mustIdentity(t, s)
	secret := bytes.Repeat([]byte{0x15}, 32)
	hint := bytes.Repeat([]byte{0x27}, 1024)
	wantHint := bytes.Clone(hint)
	channel := bytes.Repeat([]byte{0x43}, 255)
	cli := mustClient(t, cascade.ClientConfig{
		Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey()), Context: channel,
		Auth: cascade.ResumeWith(mustPSK(t, secret), hint),
	})
	auth := cascade.RequireResolvedPSKInto(resolverIntoFunc(func(_ context.Context, peer *cascade.StaticPublicKey, got, dst []byte) error {
		if len(dst) != 32 || !bytes.Equal(got, wantHint) || !peer.Equal(alice.PublicKey()) {
			return errors.New("invalid resolver request")
		}
		copy(dst, secret)
		clear(got)
		return nil
	}))
	srv := mustServer(t, cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer(), Context: channel, Auth: auth})
	clear(hint)
	clear(channel)
	mustRead(t, srv, mustFlight(t, cli, nil), "")
	mustRead(t, cli, mustFlight(t, srv, []byte("approved")), "approved")
	sp := finishPair(t, cli, srv)
	if !sp.iInfo.UsedPSK || !sp.rInfo.UsedPSK {
		t.Fatal("resolved PSK was not used")
	}
}

func TestCascadeResolverContextCancellation(t *testing.T) {
	s := cascade.Default()
	alice, bob := mustIdentity(t, s), mustIdentity(t, s)
	f1 := resolverTestFlight(t, cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())})
	ctx, cancel := context.WithTimeout(context.Background(), time.Second)
	defer cancel()
	auth := cascade.OptionalResolvedPSKInto(resolverIntoFunc(func(callbackCtx context.Context, _ *cascade.StaticPublicKey, _, dst []byte) error {
		if deadline, ok := callbackCtx.Deadline(); !ok || deadline.IsZero() {
			return errors.New("missing resolver deadline")
		}
		copy(dst, bytes.Repeat([]byte{0x51}, len(dst)))
		cancel()
		return cascade.ErrPSKNotFound
	}))
	srv := mustServer(t, cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer(), Auth: auth})
	if got, err := srv.ReadFlightContext(ctx, f1); len(got) != 0 || !errors.Is(err, context.Canceled) {
		t.Fatalf("canceled lookup = (%d bytes, %v)", len(got), err)
	}
	assertHandshakeRejected(t, srv)
}

func TestCascadeResolverDestroyedBorrowedKey(t *testing.T) {
	s := cascade.Default()
	alice, bob := mustIdentity(t, s), mustIdentity(t, s)
	key := mustPSK(t, make([]byte, 32))
	auth := cascade.OptionalResolvedPSK(resolverFunc(func(context.Context, *cascade.StaticPublicKey, []byte) (*cascade.PSK, error) {
		key.Destroy()
		return key, nil
	}))
	srv := mustServer(t, cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer(), Auth: auth})
	f1 := resolverTestFlight(t, cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())})
	if got, err := srv.ReadFlight(f1); len(got) != 0 || !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed resolver key = (%d bytes, %v)", len(got), err)
	}
	assertHandshakeRejected(t, srv)
}
