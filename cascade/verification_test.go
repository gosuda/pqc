package cascade_test

import (
	"context"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
)

func TestVerifierCancellationAndLifetime(t *testing.T) {
	for _, action := range []string{"reject", "cancel", "destroy", "panic"} {
		t.Run(action, func(t *testing.T) { checkVerifierTerminal(t, action) })
	}
}

func checkVerifierTerminal(t *testing.T, action string) {
	t.Helper()
	s := cascade.Default()
	a, b := mustIdentity(t, s), mustIdentity(t, s)
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()
	declined := errors.New("peer declined")
	var srv *cascade.Handshake
	verify := cascade.VerifyPeer(func(callback context.Context, peer *cascade.StaticPublicKey) error {
		if session, info, err := srv.Finish(); session != nil || info != nil || !errors.Is(err, pqc.ErrInvalidInput) {
			t.Fatalf("pending Finish: %v", err)
		}
		if !peer.Equal(a.PublicKey()) {
			t.Fatal("unexpected public key")
		}
		switch action {
		case "panic":
			panic(declined)
		case "cancel":
			cancel()
			<-callback.Done()
		case "destroy":
			srv.Destroy()
			return nil
		}
		return declined
	})
	srv = mustServer(t, cascade.ServerConfig{Identity: b, Peer: verify})
	flight := resolverTestFlight(t, cascade.ClientConfig{Identity: a, Peer: cascade.PinnedPeer(b.PublicKey())})
	if action == "panic" {
		defer func() {
			if err, ok := recover().(error); !ok || !errors.Is(err, declined) {
				t.Error("wrong panic")
			}
			assertHandshakeRejected(t, srv)
		}()
	}
	out, err := srv.ReadFlightContext(ctx, flight)
	if len(out) != 0 {
		t.Fatal("unapproved payload")
	}
	checkVerifierError(t, err, action, declined)
	assertHandshakeRejected(t, srv)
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
