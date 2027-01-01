package cascade_test

import (
	"context"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
)

func TestVerifierCancellationAndLifetime(t *testing.T) {
	for _, role := range []string{"ik-server", "xx-client", "xx-server"} {
		for _, action := range []string{"reject", "cancel", "destroy", "panic"} {
			t.Run(role+"/"+action, func(t *testing.T) { checkVerifierTerminal(t, role, action) })
		}
	}
}

func pendingFlight(t *testing.T, role string, verify cascade.PeerPolicy) (*cascade.Handshake, []byte, *cascade.StaticPublicKey) {
	t.Helper()
	s := cascade.Default()
	a, b := mustIdentity(t, s), mustIdentity(t, s)
	client := cascade.ClientConfig{Identity: a, Peer: cascade.AnyPeer()}
	server := cascade.ServerConfig{Identity: b, Peer: verify}
	if role == "ik-server" {
		client.Peer = cascade.PinnedPeer(b.PublicKey())
		return mustServer(t, server), resolverTestFlight(t, client), a.PublicKey()
	}
	if role == "xx-client" {
		client.Peer = verify
		server.Peer = cascade.AnyPeer()
	}
	cli, srv := mustClient(t, client), mustServer(t, server)
	mustRead(t, srv, mustFlight(t, cli, nil), "")
	reply := mustFlight(t, srv, nil)
	if role == "xx-client" {
		return cli, reply, b.PublicKey()
	}
	mustRead(t, cli, reply, "")
	return srv, mustFlight(t, cli, nil), a.PublicKey()
}

func assertPending(t *testing.T, h *cascade.Handshake) {
	t.Helper()
	if session, info, err := h.Finish(); session != nil || info != nil || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("pending Finish: %v", err)
	}
	if data, err := h.WriteFlight(nil, nil); data != nil || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("pending write: %v", err)
	}
	if data, err := h.ReadFlight(nil); data != nil || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("pending read: %v", err)
	}
}

func checkVerifierTerminal(t *testing.T, role, action string) {
	t.Helper()
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()
	declined := errors.New("peer declined")
	var h *cascade.Handshake
	var want *cascade.StaticPublicKey
	verify := cascade.VerifyPeer(func(callback context.Context, peer *cascade.StaticPublicKey) error {
		assertPending(t, h)
		if !peer.Equal(want) {
			t.Fatal("unexpected public key")
		}
		switch action {
		case "panic":
			panic(declined)
		case "cancel":
			cancel()
			<-callback.Done()
		case "destroy":
			h.Destroy()
			return nil
		}
		return declined
	})
	var flight []byte
	h, flight, want = pendingFlight(t, role, verify)
	if action == "panic" {
		defer func() {
			if err, ok := recover().(error); !ok || !errors.Is(err, declined) {
				t.Error("wrong panic")
			}
			assertHandshakeRejected(t, h)
		}()
	}
	out, err := h.ReadFlightContext(ctx, flight)
	if len(out) != 0 {
		t.Fatal("unapproved payload")
	}
	checkVerifierError(t, err, action, declined)
	assertHandshakeRejected(t, h)
}

func checkVerifierError(t *testing.T, err error, action string, cause error) {
	t.Helper()
	switch action {
	case "cancel":
		if !errors.Is(err, context.Canceled) {
			t.Fatal(err)
		}
	case "destroy":
		if !errors.Is(err, pqc.ErrKeyDestroyed) {
			t.Fatal(err)
		}
	default:
		if !errors.Is(err, cause) || !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatal(err)
		}
	}
}

func TestHandshakeAuthSnapshot(t *testing.T) {
	s := cascade.Default()
	a, b := mustIdentity(t, s), mustIdentity(t, s)
	key := mustPSK(t, make([]byte, 32))
	cfg := cascade.ClientConfig{Identity: a, Peer: cascade.PinnedPeer(b.PublicKey()), Auth: cascade.ResumeWith(key, []byte("hint"))}
	server := cascade.ServerConfig{Identity: b, Peer: cascade.AnyPeer(), Auth: cascade.SharedPSK(key)}
	cli, srv := mustClient(t, cfg), mustServer(t, server)
	key.Destroy()
	h, err := cascade.NewClient(cfg)
	assertConstructorError(t, h, err, pqc.ErrKeyDestroyed)
	h, err = cascade.NewServer(server)
	assertConstructorError(t, h, err, pqc.ErrKeyDestroyed)
	password, err := cascade.NewPassword(make([]byte, 32))
	if err != nil {
		t.Fatal(err)
	}
	password.Destroy()
	cfg.Auth = cascade.PasswordAuth(password)
	h, err = cascade.NewClient(cfg)
	assertConstructorError(t, h, err, pqc.ErrKeyDestroyed)
	mustRead(t, srv, mustFlight(t, cli, nil), "")
	mustRead(t, cli, mustFlight(t, srv, []byte("snapshot")), "snapshot")
	finishPair(t, cli, srv)
}

func TestVerifierRejectsEarlyXXData(t *testing.T) {
	s := cascade.Default()
	cli := mustClient(t, cascade.ClientConfig{Identity: mustIdentity(t, s), Peer: cascade.AnyPeer()})
	verifier := cascade.VerifyPeer(func(context.Context, *cascade.StaticPublicKey) error {
		t.Fatal("called verifier for a forbidden flight payload")
		return nil
	})
	srv := mustServer(t, cascade.ServerConfig{Identity: mustIdentity(t, s), Peer: verifier})
	mustRead(t, srv, mustFlight(t, cli, nil), "")
	mustRead(t, cli, mustFlight(t, srv, nil), "")
	rejectFlight(t, srv, mustFlight(t, cli, []byte("unapproved")))
}
