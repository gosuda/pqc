package cascade_test

import (
	"bytes"
	"context"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
)

func TestResolverTerminalCallbacks(t *testing.T) {
	for _, kind := range []string{"borrow", "into"} {
		for _, action := range []string{"panic", "destroy", "reject"} {
			t.Run(kind+"/"+action, func(t *testing.T) { checkResolverLifetime(t, kind, action) })
		}
	}
}

func checkResolverLifetime(t *testing.T, kind, action string) {
	t.Helper()
	s := cascade.Default()
	a, b := mustIdentity(t, s), mustIdentity(t, s)
	var server *cascade.Handshake
	var dst []byte
	called := false
	lookup := func() {
		called = true
		assertPending(t, server)
		if action == "panic" {
			panic("resolver stopped")
		}
		server.Destroy()
	}
	borrowed := mustPSK(t, bytes.Repeat([]byte{1}, 32))
	auth := cascade.RequireResolvedPSK(resolverFunc(func(context.Context, *cascade.StaticPublicKey, []byte) (*cascade.PSK, error) {
		lookup()
		return borrowed, nil
	}))
	if kind == "into" {
		auth = cascade.RequireResolvedPSKInto(resolverIntoFunc(func(_ context.Context, _ *cascade.StaticPublicKey, _, buf []byte) error {
			// Retain only in this test to check wiping after the callback ends.
			dst = buf
			copy(buf, bytes.Repeat([]byte{1}, len(buf)))
			lookup()
			return nil
		}))
	}
	peer := cascade.AnyPeer()
	if action == "reject" {
		peer = cascade.VerifyPeer(rejectPeer)
	}
	server = mustServer(t, cascade.ServerConfig{Identity: b, Peer: peer, Auth: auth})
	flight := resolverTestFlight(t, cascade.ClientConfig{Identity: a, Peer: cascade.PinnedPeer(b.PublicKey())})
	checkLookupResult(t, server, flight, action)
	if called != (action != "reject") {
		t.Fatal("resolver ran outside the authorized lookup phase")
	}
	if kind == "into" && called {
		checkClearedInto(t, dst)
	}
	assertHandshakeRejected(t, server)
}

func checkLookupResult(t *testing.T, h *cascade.Handshake, flight []byte, action string) {
	t.Helper()
	if action == "panic" {
		defer func() {
			if recover() != "resolver stopped" {
				t.Error("wrong resolver panic")
			}
		}()
	}
	want := pqc.ErrKeyDestroyed
	if action == "reject" {
		want = pqc.ErrOpenFailed
	}
	if out, err := h.ReadFlight(flight); out != nil || !errors.Is(err, want) {
		t.Fatalf("resolver returned bytes=%d, err=%v", len(out), err)
	}
}

func checkClearedInto(t *testing.T, buf []byte) {
	t.Helper()
	if len(buf) != 32 || !bytes.Equal(buf, make([]byte, 32)) {
		t.Fatal("lost or uncleared one-shot PSK buffer")
	}
}

func TestPasswordMismatchDoesNotReleasePayload(t *testing.T) {
	s := cascade.Default()
	a, b := mustIdentity(t, s), mustIdentity(t, s)
	h, err := cascade.NewClient(cascade.ClientConfig{Identity: a, Peer: cascade.AnyPeer(), Auth: cascade.PasswordAuth(nil)})
	assertConstructorError(t, h, err, pqc.ErrInvalidKey)
	password := func(value byte) *cascade.Password {
		p, err := cascade.NewPassword(bytes.Repeat([]byte{value}, 32))
		if err != nil {
			t.Fatal(err)
		}
		t.Cleanup(p.Destroy)
		return p
	}
	cli := mustClient(t, cascade.ClientConfig{Identity: a, Peer: cascade.AnyPeer(), Auth: cascade.PasswordAuth(password(1))})
	srv := mustServer(t, cascade.ServerConfig{Identity: b, Peer: cascade.AnyPeer(), Auth: cascade.PasswordAuth(password(2))})
	mustRead(t, srv, mustFlight(t, cli, nil), "")
	rejectFlight(t, cli, mustFlight(t, srv, nil))
}
