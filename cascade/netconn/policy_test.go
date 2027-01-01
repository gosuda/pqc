package netconn_test

import (
	"context"
	"errors"
	"io"
	"net"
	"sync"
	"testing"
	"time"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
	"gosuda.org/pqc/cascade/netconn"
)

func TestDialAndAcceptContextWithPinnedPeers(t *testing.T) {
	s := cascade.Default()
	alice, bob := mustIdentity(t, s), mustIdentity(t, s)
	listener, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = listener.Close() })
	ctx, cancel := context.WithTimeout(context.Background(), time.Second)
	defer cancel()
	type accepted struct {
		conn *netconn.Conn
		err  error
	}
	result := make(chan accepted, 1)
	var workers sync.WaitGroup
	workers.Go(func() {
		raw, err := listener.Accept()
		if err != nil {
			result <- accepted{err: err}
			return
		}
		conn, err := netconn.AcceptContext(ctx, raw, cascade.ServerConfig{Identity: bob, Peer: cascade.PinnedPeer(alice.PublicKey())})
		result <- accepted{conn, err}
	})
	client, err := netconn.DialContext(ctx, "tcp", listener.Addr().String(), cascade.ClientConfig{
		Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey()),
	})
	if err != nil {
		t.Fatal(err)
	}
	srv := <-result
	if srv.err != nil {
		_ = client.Close()
		t.Fatal(srv.err)
	}
	t.Cleanup(func() { closePairConcurrently(client, srv.conn) })
	verifyEagerConnection(t, client, srv.conn)
}

func verifyEagerConnection(t *testing.T, client, server *netconn.Conn) {
	t.Helper()
	if client.SessionInfo().Pattern != cascade.PatternIK || server.SessionInfo().Pattern != cascade.PatternIK {
		t.Fatal("pinned connection did not finish IK")
	}
	verifyInitialConfirmation(t, client, server)
	verifyFullDuplexEcho(t, client, server)
	if !server.PeerConfirmed() {
		t.Fatal("server did not confirm the client after reading application data")
	}
}

func TestNetconnLazyWriteDoesNotSendBeforeTrust(t *testing.T) {
	s := cascade.Default()
	alice, bob := mustIdentity(t, s), mustIdentity(t, s)
	reject := cascade.VerifyPeer(func(context.Context, *cascade.StaticPublicKey) error { return errors.New("client policy rejects key") })
	cli, srv := dialPipePair(t,
		cascade.ClientConfig{Identity: alice, Peer: reject},
		cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()},
	)
	readResult := make(chan error, 1)
	var workers sync.WaitGroup
	workers.Go(func() {
		var data [32]byte
		n, err := srv.Read(data[:])
		if n != 0 {
			readResult <- errors.New("server read application data before client policy passed")
			return
		}
		readResult <- err
	})
	if n, err := cli.Write([]byte("not authorized")); n != 0 || !errors.Is(err, pqc.ErrOpenFailed) {
		_ = cli.Close()
		t.Fatalf("first Write = (%d, %v), want (0, ErrOpenFailed)", n, err)
	}
	_ = cli.Close()
	if err := <-readResult; !errors.Is(err, pqc.ErrTruncatedStream) {
		t.Fatalf("server Read after policy rejection = %v", err)
	}
	if cli.SessionInfo() != nil || srv.SessionInfo() != nil {
		t.Fatal("XX rejection left a live session")
	}
}

func TestAcceptContextClosesRejectedConnection(t *testing.T) {
	raw, remote := net.Pipe()
	defer remote.Close()
	id := mustIdentity(t, cascade.Default())
	conn, err := netconn.AcceptContext(context.Background(), raw, cascade.ServerConfig{Identity: id})
	if conn != nil || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("AcceptContext = (%v, %v)", conn, err)
	}
	_ = remote.SetReadDeadline(time.Now().Add(time.Second))
	if n, err := remote.Read(make([]byte, 1)); n != 0 || !errors.Is(err, io.EOF) {
		t.Fatalf("rejected connection not closed: (%d, %v)", n, err)
	}
}

func TestAcceptContextCancelsResolver(t *testing.T) {
	s := cascade.Default()
	alice, bob := mustIdentity(t, s), mustIdentity(t, s)
	ctx, cancel := context.WithTimeout(context.Background(), time.Second)
	defer cancel()
	captured := netResolver(func(resCtx context.Context, _ *cascade.StaticPublicKey, _ []byte) (*cascade.PSK, error) {
		if want, _ := ctx.Deadline(); !hasDeadline(resCtx, want) {
			return nil, errors.New("wrong resolver deadline")
		}
		cancel()
		<-resCtx.Done()
		return nil, cascade.ErrPSKNotFound
	})
	raw, peer := net.Pipe()
	client, err := netconn.Client(peer, cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())})
	if err != nil {
		_ = raw.Close()
		_ = peer.Close()
		t.Fatal(err)
	}
	defer client.Close()
	clientResult := make(chan error, 1)
	var workers sync.WaitGroup
	workers.Go(func() { clientResult <- client.HandshakeContext(context.Background()) })
	server, err := netconn.AcceptContext(ctx, raw, cascade.ServerConfig{
		Identity: bob, Peer: cascade.AnyPeer(), Auth: cascade.OptionalResolvedPSK(captured),
	})
	if server != nil || !errors.Is(err, context.Canceled) {
		t.Fatalf("accept with canceled lookup = (%v, %v)", server, err)
	}
	if err := <-clientResult; !errors.Is(err, pqc.ErrTruncatedStream) {
		t.Fatalf("client did not observe accept closing the transport: %v", err)
	}
}

func TestNetconnCloseCancelsLazyResolver(t *testing.T) {
	s := cascade.Default()
	alice, bob := mustIdentity(t, s), mustIdentity(t, s)
	entered := make(chan struct{})
	lookup := netResolver(func(ctx context.Context, _ *cascade.StaticPublicKey, _ []byte) (*cascade.PSK, error) {
		close(entered)
		<-ctx.Done()
		return nil, ctx.Err()
	})
	cli, srv := dialPipePair(t,
		cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())},
		cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer(), Auth: cascade.OptionalResolvedPSK(lookup)},
	)
	clientResult, serverResult := make(chan error, 1), make(chan error, 1)
	var workers sync.WaitGroup
	workers.Go(func() { clientResult <- cli.HandshakeContext(context.Background()) })
	workers.Go(func() {
		n, err := srv.Write([]byte("not authorized"))
		if n != 0 {
			err = errors.New("Write reported output before resolver completion")
		}
		serverResult <- err
	})
	select {
	case <-entered:
	case <-time.After(time.Second):
		t.Fatal("resolver did not start")
	}
	if err := srv.Close(); err != nil {
		t.Fatal(err)
	}
	if err := <-serverResult; !errors.Is(err, context.Canceled) {
		t.Fatalf("server after Close = %v, want cancellation", err)
	}
	if err := <-clientResult; !errors.Is(err, pqc.ErrTruncatedStream) {
		t.Fatalf("client after peer Close = %v, want truncation", err)
	}
}

func hasDeadline(ctx context.Context, want time.Time) bool {
	got, ok := ctx.Deadline()
	return ok && got.Equal(want)
}
