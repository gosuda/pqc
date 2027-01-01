package netconn_test

import (
	"bytes"
	"context"
	"encoding/binary"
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

func mustIdentity(t *testing.T, s cascade.Suite) *cascade.Identity {
	t.Helper()
	id, err := s.GenerateIdentity()
	if err != nil {
		t.Fatalf("GenerateIdentity(%s): %v", s.Name(), err)
	}
	t.Cleanup(id.Destroy)
	return id
}

type netResolver func(context.Context, *cascade.StaticPublicKey, []byte) (*cascade.PSK, error)

func (f netResolver) ResolvePSK(ctx context.Context, peer *cascade.StaticPublicKey, hint []byte) (*cascade.PSK, error) {
	return f(ctx, peer, hint)
}

func mustPSK(t *testing.T, raw []byte) *cascade.PSK {
	t.Helper()
	psk, err := cascade.ImportPSK(raw)
	if err != nil {
		t.Fatalf("ImportPSK: %v", err)
	}
	t.Cleanup(psk.Destroy)
	return psk
}

func closePairConcurrently(a, b *netconn.Conn) {
	var wg sync.WaitGroup
	wg.Go(func() { _ = a.Close() })
	wg.Go(func() { _ = b.Close() })
	wg.Wait()
}

func dialPipePair(t *testing.T, cliCfg cascade.ClientConfig, srvCfg cascade.ServerConfig) (*netconn.Conn, *netconn.Conn) {
	t.Helper()
	c1, c2 := net.Pipe()
	cli, err := netconn.Client(c1, cliCfg)
	if err != nil {
		_ = c1.Close()
		_ = c2.Close()
		t.Fatalf("netconn.Client: %v", err)
	}
	srv, err := netconn.Server(c2, srvCfg)
	if err != nil {
		_ = cli.Close()
		_ = c2.Close()
		t.Fatalf("netconn.Server: %v", err)
	}
	t.Cleanup(func() { closePairConcurrently(cli, srv) })
	return cli, srv
}

func runHandshakes(t *testing.T, ctx context.Context, cli, srv *netconn.Conn) {
	t.Helper()
	var cliErr, srvErr error
	var wg sync.WaitGroup
	wg.Go(func() { cliErr = cli.HandshakeContext(ctx) })
	wg.Go(func() { srvErr = srv.HandshakeContext(ctx) })
	wg.Wait()
	if cliErr != nil {
		t.Fatalf("client HandshakeContext: %v", cliErr)
	}
	if srvErr != nil {
		t.Fatalf("server HandshakeContext: %v", srvErr)
	}
}

func verifyFullDuplexEcho(t *testing.T, cli, srv *netconn.Conn) {
	t.Helper()
	cliMsg := bytes.Repeat([]byte("client-stream-payload-"), 150)
	srvMsg := bytes.Repeat([]byte("server-stream-payload-"), 150)

	var cliRead, srvRead []byte
	var cliWriteErr, srvWriteErr, cliReadErr, srvReadErr error
	var wg sync.WaitGroup
	wg.Go(func() { _, cliWriteErr = cli.Write(cliMsg) })
	wg.Go(func() { _, srvWriteErr = srv.Write(srvMsg) })
	wg.Go(func() {
		cliRead = make([]byte, len(srvMsg))
		_, cliReadErr = io.ReadFull(cli, cliRead)
	})
	wg.Go(func() {
		srvRead = make([]byte, len(cliMsg))
		_, srvReadErr = io.ReadFull(srv, srvRead)
	})
	wg.Wait()

	if cliWriteErr != nil || srvWriteErr != nil || cliReadErr != nil || srvReadErr != nil {
		t.Fatalf("full-duplex errors: cw=%v sw=%v cr=%v sr=%v", cliWriteErr, srvWriteErr, cliReadErr, srvReadErr)
	}
	if !bytes.Equal(srvRead, cliMsg) || !bytes.Equal(cliRead, srvMsg) {
		t.Fatal("full-duplex payload mismatch")
	}
}

func verifyGracefulCloseEOF(t *testing.T, sender, receiver *netconn.Conn) {
	t.Helper()
	var closeErr error
	var got []byte
	var readErr error
	var wg sync.WaitGroup
	wg.Go(func() { closeErr = sender.Close() })
	wg.Go(func() { got, readErr = io.ReadAll(receiver) })
	wg.Wait()
	if closeErr != nil {
		t.Fatalf("sender.Close: %v", closeErr)
	}
	if readErr != nil || len(got) != 0 {
		t.Fatalf("receiver io.ReadAll after FrameClose = (%dB, %v), want (0, nil/EOF)", len(got), readErr)
	}
}

func verifyXXToIKResumption(t *testing.T, alice, bob *cascade.Identity) {
	t.Helper()
	cliXX, srvXX := dialPipePair(t,
		cascade.ClientConfig{Identity: alice, Peer: cascade.AnyPeer(), Context: []byte("netconn-xx")},
		cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer(), Context: []byte("netconn-xx")},
	)
	runHandshakes(t, context.Background(), cliXX, srvXX)

	verifyPostXXInfo(t, xxPair{cli: cliXX, srv: srvXX, alice: alice, bob: bob})
	verifyInitialConfirmation(t, cliXX, srvXX)
	verifyFullDuplexEcho(t, cliXX, srvXX)

	if !srvXX.PeerConfirmed() {
		t.Fatal("server PeerConfirmed must flip true after first authenticated stream read")
	}
	pskI, idI, err := cliXX.NextPSK()
	if err != nil {
		t.Fatalf("cliXX.NextPSK: %v", err)
	}
	pskR, idR, err := srvXX.NextPSK()
	if err != nil || pskI != pskR || idI != idR {
		t.Fatalf("NextPSK mismatch: err=%v eqPSK=%v eqID=%v", err, pskI == pskR, idI == idR)
	}
	verifyGracefulCloseEOF(t, cliXX, srvXX)

	resPSK := mustPSK(t, pskI[:])
	var gotHint []byte
	cliIK, srvIK := dialPipePair(t,
		cascade.ClientConfig{
			Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey()),
			Auth: cascade.ResumeWith(resPSK, idI[:]), Context: []byte("netconn-ik"),
		},
		cascade.ServerConfig{
			Identity: bob, Peer: cascade.PinnedPeer(alice.PublicKey()), Context: []byte("netconn-ik"),
			Auth: cascade.RequireResolvedPSK(netResolver(func(_ context.Context, remote *cascade.StaticPublicKey, hint []byte) (*cascade.PSK, error) {
				if !remote.Equal(alice.PublicKey()) {
					return nil, cascade.ErrPSKNotFound
				}
				gotHint = append([]byte(nil), hint...)
				return resPSK, nil
			})),
		},
	)
	verifyIKLazyFullDuplex(t, ikPairCheck{
		cli:      cliIK,
		srv:      srvIK,
		wantHint: idI[:],
		gotHint:  &gotHint,
	})
}

type xxPair struct {
	cli   *netconn.Conn
	srv   *netconn.Conn
	alice *cascade.Identity
	bob   *cascade.Identity
}

type ikPairCheck struct {
	cli      *netconn.Conn
	srv      *netconn.Conn
	wantHint []byte
	gotHint  *[]byte
}

func verifyPostXXInfo(t *testing.T, p xxPair) {
	t.Helper()
	ci, si := p.cli.SessionInfo(), p.srv.SessionInfo()
	if ci == nil || si == nil || ci.Pattern != cascade.PatternXX || si.Pattern != cascade.PatternXX {
		t.Fatalf("XX SessionInfo = (%+v, %+v)", ci, si)
	}
	if !ci.PeerStatic.Equal(p.bob.PublicKey()) || !si.PeerStatic.Equal(p.alice.PublicKey()) {
		t.Fatal("peer static mismatch after XX handshake")
	}
	if ci.TranscriptHash != si.TranscriptHash {
		t.Fatal("transcript hash mismatch")
	}
}

func verifyInitialConfirmation(t *testing.T, cli, srv *netconn.Conn) {
	t.Helper()
	if !cli.PeerConfirmed() || srv.PeerConfirmed() {
		t.Fatalf("initial PeerConfirmed cli=%v srv=%v, want true/false", cli.PeerConfirmed(), srv.PeerConfirmed())
	}
	if _, _, err := srv.NextPSK(); !errors.Is(err, cascade.ErrNotConfirmed) {
		t.Fatalf("server NextPSK before read = %v, want ErrNotConfirmed", err)
	}
}

func verifyIKLazyFullDuplex(t *testing.T, ck ikPairCheck) {
	t.Helper()
	// Exercise lazy handshake triggered directly by concurrent Read + Write.
	verifyFullDuplexEcho(t, ck.cli, ck.srv)

	ci, si := ck.cli.SessionInfo(), ck.srv.SessionInfo()
	if ci == nil || si == nil || ci.Pattern != cascade.PatternIK || !ci.UsedPSK || !si.UsedPSK {
		t.Fatalf("IK SessionInfo = (%+v, %+v)", ci, si)
	}
	if !bytes.Equal(*ck.gotHint, ck.wantHint) {
		t.Fatalf("IK resolver hint mismatch: got %x want %x", *ck.gotHint, ck.wantHint)
	}
	verifyGracefulCloseEOF(t, ck.srv, ck.cli)
}

func TestNetConnDefaultAndFIPSFullDuplexXXAndIK(t *testing.T) {
	for _, s := range []cascade.Suite{cascade.Default(), cascade.NIST()} {
		t.Run(s.Name(), func(t *testing.T) {
			alice := mustIdentity(t, s)
			bob := mustIdentity(t, s)
			verifyXXToIKResumption(t, alice, bob)
		})
	}
}

func TestNetConnHandshakeContextCancellation(t *testing.T) {
	s := cascade.Default()
	alice := mustIdentity(t, s)

	c1, c2 := net.Pipe()
	t.Cleanup(func() {
		_ = c1.Close()
		_ = c2.Close()
	})
	cli, err := netconn.Client(c1, cascade.ClientConfig{Identity: alice, Peer: cascade.AnyPeer()})
	if err != nil {
		t.Fatalf("Client: %v", err)
	}
	t.Cleanup(func() { _ = cli.Close() })

	// Drain client's Flight 1 on c2 so client blocks waiting for Flight 2.
	var drainWG sync.WaitGroup
	drainWG.Go(func() {
		var hdr [4]byte
		if _, rErr := io.ReadFull(c2, hdr[:]); rErr != nil {
			return
		}
		n := binary.BigEndian.Uint32(hdr[:])
		_, _ = io.CopyN(io.Discard, c2, int64(n))
	})

	ctx, cancel := context.WithTimeout(context.Background(), 40*time.Millisecond)
	defer cancel()
	err = cli.HandshakeContext(ctx)
	if !errors.Is(err, context.DeadlineExceeded) {
		t.Fatalf("HandshakeContext timeout err = %v, want DeadlineExceeded", err)
	}
	drainWG.Wait()

	// Subsequent handshake attempt must stay permanently failed.
	if err2 := cli.HandshakeContext(context.Background()); !errors.Is(err2, context.DeadlineExceeded) {
		t.Fatalf("second HandshakeContext err = %v, want DeadlineExceeded", err2)
	}
}

func TestNetConnHandshakeContextPreCanceled(t *testing.T) {
	s := cascade.Default()
	bob := mustIdentity(t, s)
	c1, c2 := net.Pipe()
	t.Cleanup(func() {
		_ = c1.Close()
		_ = c2.Close()
	})
	srv, err := netconn.Server(c2, cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()})
	if err != nil {
		t.Fatalf("Server: %v", err)
	}
	t.Cleanup(func() { _ = srv.Close() })

	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	if err := srv.HandshakeContext(ctx); !errors.Is(err, context.Canceled) {
		t.Fatalf("pre-canceled HandshakeContext err = %v, want Canceled", err)
	}
}

func TestNetConnOversizedAndZeroFlightRejection(t *testing.T) {
	s := cascade.Default()
	bob := mustIdentity(t, s)

	cases := []struct {
		name   string
		prefix uint32
		want   error
	}{
		{"zero-length", 0, pqc.ErrOpenFailed},
		{"over-64kib", 65537, pqc.ErrMessageTooLarge},
		{"max-uint32", 0xFFFFFFFF, pqc.ErrMessageTooLarge},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			c1, c2 := net.Pipe()
			srv, err := netconn.Server(c2, cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()})
			if err != nil {
				_ = c1.Close()
				_ = c2.Close()
				t.Fatalf("Server: %v", err)
			}
			t.Cleanup(func() {
				_ = c1.Close()
				_ = srv.Close()
			})
			var wg sync.WaitGroup
			wg.Go(func() {
				var hdr [4]byte
				binary.BigEndian.PutUint32(hdr[:], tc.prefix)
				_, _ = c1.Write(hdr[:])
			})
			err = srv.HandshakeContext(context.Background())
			_ = c1.Close()
			wg.Wait()
			if !errors.Is(err, tc.want) {
				t.Fatalf("HandshakeContext(%s) = %v, want %v", tc.name, err, tc.want)
			}
		})
	}
}

func TestNetConnNilZeroIdempotentCloseAndNetConnMethods(t *testing.T) {
	if _, err := netconn.Client(nil, cascade.ClientConfig{}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Client(nil) = %v, want ErrInvalidInput", err)
	}
	if _, err := netconn.Server(nil, cascade.ServerConfig{}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Server(nil) = %v, want ErrInvalidInput", err)
	}
	var nilConn *netconn.Conn
	if nilConn.SessionInfo() != nil || nilConn.PeerConfirmed() || nilConn.LocalAddr() != nil || nilConn.RemoteAddr() != nil {
		t.Fatal("nil Conn accessors must return zero values")
	}
	if err := nilConn.Close(); err != nil {
		t.Fatalf("nil Conn.Close = %v", err)
	}
	if _, err := nilConn.Read(make([]byte, 4)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nil Conn.Read = %v, want ErrInvalidKey", err)
	}

	verifyAddrDeadlinesAndConcurrentClose(t)
}

func verifyAddrDeadlinesAndConcurrentClose(t *testing.T) {
	t.Helper()
	s := cascade.Default()
	alice := mustIdentity(t, s)
	bob := mustIdentity(t, s)
	cli, srv := dialPipePair(t,
		cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())},
		cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()},
	)
	verifyPreHandshakeMethods(t, cli)
	verifyConcurrentClose(t, cli, srv)
}

func verifyPreHandshakeMethods(t *testing.T, cli *netconn.Conn) {
	t.Helper()
	if cli.LocalAddr() == nil || cli.RemoteAddr() == nil {
		t.Fatal("expected non-nil net.Pipe addresses")
	}
	if cli.SessionInfo() != nil || cli.PeerConfirmed() {
		t.Fatal("pre-handshake SessionInfo/PeerConfirmed should be nil/false")
	}
	if _, _, err := cli.NextPSK(); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("pre-handshake NextPSK = %v, want ErrInvalidInput", err)
	}
	if err := cli.SetDeadline(time.Time{}); err != nil {
		t.Fatalf("SetDeadline: %v", err)
	}
	if err := cli.SetReadDeadline(time.Time{}); err != nil {
		t.Fatalf("SetReadDeadline: %v", err)
	}
	if err := cli.SetWriteDeadline(time.Time{}); err != nil {
		t.Fatalf("SetWriteDeadline: %v", err)
	}
}

func verifyConcurrentClose(t *testing.T, cli, srv *netconn.Conn) {
	t.Helper()
	var wg sync.WaitGroup
	wg.Go(func() { _ = cli.Close() })
	wg.Go(func() { _ = cli.Close() })
	wg.Go(func() { _ = srv.Close() })
	wg.Go(func() { _ = srv.Close() })
	wg.Wait()

	if _, _, err := cli.NextPSK(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("post-Close NextPSK = %v, want ErrKeyDestroyed", err)
	}
	if _, err := cli.Read(make([]byte, 4)); !errors.Is(err, net.ErrClosed) {
		t.Fatalf("post-Close Read = %v, want net.ErrClosed", err)
	}
	if _, err := cli.Write([]byte("x")); !errors.Is(err, net.ErrClosed) {
		t.Fatalf("post-Close Write = %v, want net.ErrClosed", err)
	}
}

type deadlineSpyConn struct {
	net.Conn
	mu sync.Mutex
	// +checklocks:mu
	deadlineLog []time.Time
	// +checklocks:mu
	lastDeadline time.Time
}

func (d *deadlineSpyConn) SetDeadline(t time.Time) error {
	d.mu.Lock()
	d.deadlineLog = append(d.deadlineLog, t)
	d.lastDeadline = t
	d.mu.Unlock()
	return d.Conn.SetDeadline(t)
}

func (d *deadlineSpyConn) snapshot() (count int, last time.Time) {
	d.mu.Lock()
	defer d.mu.Unlock()
	return len(d.deadlineLog), d.lastDeadline
}

func TestNetConnHandshakeContextPreservesPreExistingDeadline(t *testing.T) {
	s := cascade.Default()
	alice := mustIdentity(t, s)
	bob := mustIdentity(t, s)

	c1, c2 := net.Pipe()
	spy := &deadlineSpyConn{Conn: c1}
	cli, err := netconn.Client(spy, cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())})
	if err != nil {
		_ = c1.Close()
		_ = c2.Close()
		t.Fatalf("Client: %v", err)
	}
	srv, err := netconn.Server(c2, cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()})
	if err != nil {
		_ = cli.Close()
		_ = c2.Close()
		t.Fatalf("Server: %v", err)
	}
	t.Cleanup(func() { closePairConcurrently(cli, srv) })

	userDL := time.Now().Add(30 * time.Second)
	if err := cli.SetDeadline(userDL); err != nil {
		t.Fatalf("SetDeadline: %v", err)
	}
	beforeCount, _ := spy.snapshot()

	runHandshakes(t, t.Context(), cli, srv)

	afterCount, lastDL := spy.snapshot()
	if afterCount != beforeCount {
		t.Fatalf("HandshakeContext with non-deadline cancel ctx called SetDeadline %d times, want 0 (last=%v)", afterCount-beforeCount, lastDL)
	}
	if !lastDL.Equal(userDL) {
		t.Fatalf("pre-existing deadline modified: got %v, want %v", lastDL, userDL)
	}
}
