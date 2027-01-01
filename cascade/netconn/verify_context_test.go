package netconn_test

import (
	"context"
	"errors"
	"sync"
	"testing"
	"time"

	"gosuda.org/pqc/cascade"
)

func TestNetconnCancelsPeerVerifier(t *testing.T) {
	for _, mode := range []string{"close", "cancel"} {
		t.Run(mode, func(t *testing.T) { cancelPeerVerification(t, mode) })
	}
}

func cancelPeerVerification(t *testing.T, mode string) {
	t.Helper()
	ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
	defer cancel()
	s := cascade.Default()
	a, b := mustIdentity(t, s), mustIdentity(t, s)
	entered := make(chan struct{})
	verifier := cascade.VerifyPeer(func(ctx context.Context, _ *cascade.StaticPublicKey) error {
		close(entered)
		<-ctx.Done()
		return ctx.Err()
	})
	cli, srv := dialPipePair(t, cascade.ClientConfig{Identity: a, Peer: cascade.PinnedPeer(b.PublicKey())}, cascade.ServerConfig{Identity: b, Peer: verifier})
	var workers sync.WaitGroup
	defer workers.Wait()
	defer cli.Close()
	defer srv.Close()
	workers.Go(func() { _ = cli.HandshakeContext(ctx) })
	result := make(chan error, 1)
	workers.Go(func() { result <- srv.HandshakeContext(ctx) })
	select {
	case <-entered:
	case <-ctx.Done():
		t.Fatal("peer verification not reached")
	}
	if mode == "close" {
		_ = srv.Close()
	} else {
		cancel()
	}
	if err := <-result; !errors.Is(err, context.Canceled) {
		t.Fatalf("verification after %s: %v", mode, err)
	}
	if srv.SessionInfo() != nil {
		t.Fatal("session before peer approval")
	}
	if n, err := srv.Write([]byte("not authorized")); n != 0 || err == nil {
		t.Fatalf("write after %s: %d, %v", mode, n, err)
	}
}
