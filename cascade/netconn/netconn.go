// Package netconn adapts a CascadePQS v3 Handshake and OAE2 Session stream
// onto a standard net.Conn transport.
//
// Handshake flights are framed with a 4-byte big-endian length prefix capped at
// 64 KiB per flight (rejecting zero-length and oversized frames before
// allocation). Once the handshake finishes, the connection switches into
// full-duplex CascadePQS v3 OAE2 stream mode where concurrent Read and Write
// calls proceed independently, Close emits a best-effort FrameClose sentinel
// and wipes all handshake and session secrets, and inbound FrameClose maps to
// io.EOF.
package netconn

import (
	"context"
	"encoding/binary"
	"errors"
	"io"
	"net"
	"sync"
	"sync/atomic"
	"time"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
	"gosuda.org/pqc/internal/subtleext"
)

const (
	flightLenPrefixSize    = 4
	maxHandshakeFlightSize = 64 * 1024
	closeWriteTimeout      = 2 * time.Second
)

var _ net.Conn = (*Conn)(nil)

// Conn wraps an underlying net.Conn with a CascadePQS v3 handshake and
// full-duplex OAE2 encrypted byte stream.
type Conn struct {
	raw      net.Conn
	isClient bool

	closeMu      sync.Mutex
	hsDoneAtomic atomic.Bool
	closedAtomic atomic.Bool
	writeState   atomic.Int32

	hsMu sync.Mutex
	// +checklocks:hsMu
	hsErr error
	// +checklocks:hsMu
	hsWait chan struct{}
	// +checklocks:hsMu
	hsCancel context.CancelFunc

	stateMu sync.RWMutex
	// +checklocks:stateMu
	closed bool
	// +checklocks:stateMu
	hs *cascade.Handshake
	// +checklocks:stateMu
	sess *cascade.Session
	// +checklocks:stateMu
	info *cascade.SessionInfo // zeroize:public
	// +checklocks:stateMu
	sw *cascade.StreamWriter
	// +checklocks:stateMu
	sr *cascade.StreamReader
}

type establishedSession struct {
	sess *cascade.Session
	info *cascade.SessionInfo
	sw   *cascade.StreamWriter
	sr   *cascade.StreamReader
}

// Client wraps conn as a CascadePQS v3 client connection configured by cfg.
// A pinned peer selects IK; other peer policies select XX.
func Client(conn net.Conn, cfg cascade.ClientConfig) (*Conn, error) {
	if conn == nil {
		return nil, pqc.ErrInvalidInput
	}
	hs, err := cascade.NewClient(cfg)
	if err != nil {
		return nil, err
	}
	return newConn(conn, true, hs), nil
}

// Server wraps conn as a CascadePQS v3 server connection configured by cfg.
// The server auto-dispatches PatternXX vs PatternIK from Flight 1.
func Server(conn net.Conn, cfg cascade.ServerConfig) (*Conn, error) {
	if conn == nil {
		return nil, pqc.ErrInvalidInput
	}
	hs, err := cascade.NewServer(cfg)
	if err != nil {
		return nil, err
	}
	return newConn(conn, false, hs), nil
}

// DialContext dials a transport and returns it only after the Cascade handshake
// and peer policy succeed. It closes the transport on failure.
func DialContext(ctx context.Context, network, address string, cfg cascade.ClientConfig) (*Conn, error) {
	if ctx == nil {
		return nil, pqc.ErrInvalidInput
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	hs, err := cascade.NewClient(cfg)
	if err != nil {
		return nil, err
	}
	var dialer net.Dialer
	raw, err := dialer.DialContext(ctx, network, address)
	if err != nil {
		hs.Destroy()
		return nil, err
	}
	return establish(ctx, newConn(raw, true, hs))
}

// AcceptContext takes ownership of raw and returns it only after the Cascade
// handshake and peer policy succeed. It closes raw on failure.
func AcceptContext(ctx context.Context, raw net.Conn, cfg cascade.ServerConfig) (*Conn, error) {
	if raw == nil {
		return nil, pqc.ErrInvalidInput
	}
	if ctx == nil {
		_ = raw.Close()
		return nil, pqc.ErrInvalidInput
	}
	if err := ctx.Err(); err != nil {
		_ = raw.Close()
		return nil, err
	}
	c, err := Server(raw, cfg)
	if err != nil {
		_ = raw.Close()
		return nil, err
	}
	return establish(ctx, c)
}

func establish(ctx context.Context, c *Conn) (*Conn, error) {
	ok := false
	defer func() {
		if !ok {
			_ = c.Close()
		}
	}()
	if err := c.HandshakeContext(ctx); err != nil {
		return nil, err
	}
	ok = true
	return c, nil
}

func newConn(conn net.Conn, isClient bool, hs *cascade.Handshake) *Conn {
	return &Conn{
		raw:      conn,
		isClient: isClient,
		hs:       hs,
	}
}

// HandshakeContext runs the CascadePQS v3 handshake if it has not yet completed,
// passing ctx to peer lookups and interrupting transport I/O on cancellation.
// If cancellation interrupted I/O, the connection's deadline is cleared.
// A failed handshake destroys the handshake secrets and cannot be retried.
func (c *Conn) HandshakeContext(ctx context.Context) error {
	if err := c.checkHandshakeArgs(ctx); err != nil {
		return err
	}
	return c.ensureHandshake(ctx)
}

func (c *Conn) ensureHandshake(ctx context.Context) error {
	if c.hsDoneAtomic.Load() {
		return nil
	}
	for {
		wait, runCtx, err := c.claimHandshake(ctx)
		if err != nil {
			return err
		}
		if runCtx != nil {
			return c.runHandshake(runCtx)
		}
		if wait == nil {
			return nil
		}
		select {
		case <-ctx.Done():
			return ctx.Err()
		case <-wait:
		}
	}
}

func (c *Conn) checkHandshakeArgs(ctx context.Context) error {
	if c == nil || c.raw == nil {
		return pqc.ErrInvalidKey
	}
	if ctx == nil {
		return pqc.ErrInvalidInput
	}
	if c.closedAtomic.Load() {
		return net.ErrClosed
	}
	return nil
}

func (c *Conn) claimHandshake(ctx context.Context) (wait <-chan struct{}, runCtx context.Context, err error) {
	c.hsMu.Lock()
	defer c.hsMu.Unlock()
	if c.hsErr != nil {
		return nil, nil, c.hsErr
	}
	if c.closedAtomic.Load() {
		return nil, nil, net.ErrClosed
	}
	if c.hsDoneAtomic.Load() {
		return nil, nil, nil
	}
	if c.hsWait != nil {
		return c.hsWait, nil, nil
	}
	c.hsWait = make(chan struct{})
	runCtx, c.hsCancel = context.WithCancel(ctx)
	return nil, runCtx, nil
}

func (c *Conn) runHandshake(ctx context.Context) (err error) {
	completed := false
	defer func() {
		c.hsMu.Lock()
		defer c.hsMu.Unlock()
		c.cancelHandshakeLocked()
		if !completed {
			err = pqc.ErrKeyDestroyed
		}
		c.hsErr = err
		close(c.hsWait)
		c.hsWait = nil
	}()
	err = c.executeHandshake(ctx)
	completed = true
	return err
}

// +checklocks:c.hsMu
func (c *Conn) cancelHandshakeLocked() {
	if c.hsCancel != nil {
		c.hsCancel()
		c.hsCancel = nil
	}
}

func (c *Conn) executeHandshake(ctx context.Context) error {
	c.stateMu.RLock()
	closed := c.closed
	hs := c.hs
	c.stateMu.RUnlock()
	if closed || hs == nil {
		return net.ErrClosed
	}
	defer c.abortHandshake(hs)
	if err := ctx.Err(); err != nil {
		return err
	}
	if err := c.exchangeFlights(ctx, hs); err != nil {
		return preferContextErr(ctx, err)
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	return c.commitHandshake(hs)
}

func (c *Conn) exchangeFlights(ctx context.Context, hs *cascade.Handshake) error {
	cleanup := c.bindContextDeadline(ctx)
	defer cleanup()
	return c.runFlightLoop(ctx, hs)
}

func preferContextErr(ctx context.Context, err error) error {
	if ctxErr := ctx.Err(); ctxErr != nil {
		return ctxErr
	}
	return err
}

func (c *Conn) bindContextDeadline(ctx context.Context) func() {
	cancelDone := make(chan struct{})
	stop := context.AfterFunc(ctx, func() {
		defer close(cancelDone)
		_ = c.raw.SetDeadline(time.Unix(1, 0))
	})
	return func() {
		if !stop() {
			<-cancelDone
			_ = c.raw.SetDeadline(time.Time{})
		}
	}
}

func (c *Conn) runFlightLoop(ctx context.Context, hs *cascade.Handshake) error {
	sendTurn := c.isClient
	for !hs.Done() {
		if err := ctx.Err(); err != nil {
			return err
		}
		var err error
		if sendTurn {
			err = sendFlight(c.raw, hs)
		} else {
			err = recvFlight(ctx, c.raw, hs)
		}
		if err != nil {
			return err
		}
		sendTurn = !sendTurn
	}
	return nil
}

func (c *Conn) commitHandshake(hs *cascade.Handshake) error {
	sess, info, err := hs.Finish()
	if err != nil {
		return err
	}
	sw, err := sess.NewWriter(c.raw, nil)
	if err != nil {
		sess.Destroy()
		return err
	}
	sr, err := sess.NewReader(c.raw, nil)
	if err != nil {
		_ = sw.Abort()
		sess.Destroy()
		return err
	}
	return c.installSession(establishedSession{
		sess: sess,
		info: info,
		sw:   sw,
		sr:   sr,
	})
}

func (c *Conn) installSession(est establishedSession) error {
	c.stateMu.Lock()
	if c.closed {
		c.stateMu.Unlock()
		_ = est.sw.Abort()
		_ = est.sr.Abort()
		est.sess.Destroy()
		return net.ErrClosed
	}
	c.hs = nil
	c.sess = est.sess
	c.info = est.info
	c.sw = est.sw
	c.sr = est.sr
	c.hsDoneAtomic.Store(true)
	c.stateMu.Unlock()
	return nil
}

func (c *Conn) abortHandshake(hs *cascade.Handshake) {
	c.stateMu.Lock()
	if c.hs == hs {
		c.hs = nil
	}
	c.stateMu.Unlock()
	hs.Destroy()
}

// SessionInfo returns a copy of the completed handshake metadata, or nil before
// the handshake finishes.
func (c *Conn) SessionInfo() *cascade.SessionInfo {
	if c == nil {
		return nil
	}
	c.stateMu.RLock()
	info := c.info
	c.stateMu.RUnlock()
	if info == nil {
		return nil
	}
	cp := *info
	return &cp
}

// PeerConfirmed reports whether the peer's static identity has been
// cryptographically confirmed by the underlying CascadePQS v3 session.
func (c *Conn) PeerConfirmed() bool {
	if c == nil {
		return false
	}
	c.stateMu.RLock()
	sess := c.sess
	c.stateMu.RUnlock()
	if sess == nil {
		return false
	}
	return sess.PeerConfirmed()
}

// NextPSK exports the 32-byte resumption PSK and 8-byte identifier bound to the
// completed session. On a server connection, NextPSK returns
// cascade.ErrNotConfirmed until PeerConfirmed reports true.
func (c *Conn) NextPSK() (psk [32]byte, id [8]byte, err error) {
	if c == nil || c.raw == nil {
		return psk, id, pqc.ErrInvalidKey
	}
	c.stateMu.RLock()
	closed := c.closed
	sess := c.sess
	c.stateMu.RUnlock()
	if closed {
		return psk, id, pqc.ErrKeyDestroyed
	}
	if sess == nil {
		return psk, id, pqc.ErrInvalidInput
	}
	return sess.NextPSK()
}

// Read decrypts application data from the CascadePQS v3 stream into b, running
// the handshake lazily if not yet complete. Inbound FrameClose maps to io.EOF.
func (c *Conn) Read(b []byte) (int, error) {
	if c == nil || c.raw == nil {
		return 0, pqc.ErrInvalidKey
	}
	if !c.hsDoneAtomic.Load() {
		if err := c.HandshakeContext(context.Background()); err != nil {
			return 0, err
		}
	}
	c.stateMu.RLock()
	closed := c.closed
	sr := c.sr
	c.stateMu.RUnlock()
	if closed || sr == nil {
		return 0, net.ErrClosed
	}
	return sr.Read(b)
}

// Write encrypts and transmits b over the CascadePQS v3 stream, running the
// handshake lazily if not yet complete.
func (c *Conn) Write(b []byte) (int, error) {
	if c == nil || c.raw == nil {
		return 0, pqc.ErrInvalidKey
	}
	if !c.hsDoneAtomic.Load() {
		if err := c.HandshakeContext(context.Background()); err != nil {
			return 0, err
		}
	}
	if !c.enterWrite() {
		return 0, net.ErrClosed
	}
	defer c.leaveWrite()

	c.stateMu.RLock()
	closed := c.closed
	sw := c.sw
	c.stateMu.RUnlock()
	if closed || sw == nil {
		return 0, net.ErrClosed
	}
	return sw.Write(b)
}

// Close emits an authenticated FrameClose sentinel on a best-effort basis if
// the handshake completed and no concurrent Write is active, closes the
// underlying net.Conn, and wipes all handshake and session secret material.
// Repeated calls are idempotent and safe for concurrent use.
//
//go:noinline
func (c *Conn) Close() error {
	if c == nil || c.raw == nil {
		return nil
	}
	c.closeMu.Lock()
	defer c.closeMu.Unlock()

	inFlightWrites, won := c.markClosing()
	if !won {
		return nil
	}

	c.stateMu.Lock()
	c.closed = true
	c.closedAtomic.Store(true)
	hs := c.hs
	sess := c.sess
	sw := c.sw
	sr := c.sr
	c.hs = nil
	c.sess = nil
	c.sw = nil
	c.sr = nil
	c.stateMu.Unlock()

	c.hsMu.Lock()
	c.cancelHandshakeLocked()
	c.hsMu.Unlock()

	if sw != nil && inFlightWrites == 0 {
		_ = c.raw.SetWriteDeadline(time.Now().Add(closeWriteTimeout))
		_ = sw.Close()
		_ = c.raw.SetWriteDeadline(time.Time{})
	}
	rawErr := c.raw.Close()
	if sw != nil {
		_ = sw.Abort()
	}
	if sr != nil {
		_ = sr.Abort()
	}
	sess.Destroy()
	hs.Destroy()
	return rawErr
}

// LocalAddr returns the local network address of the underlying net.Conn.
func (c *Conn) LocalAddr() net.Addr {
	if c == nil || c.raw == nil {
		return nil
	}
	return c.raw.LocalAddr()
}

// RemoteAddr returns the remote network address of the underlying net.Conn.
func (c *Conn) RemoteAddr() net.Addr {
	if c == nil || c.raw == nil {
		return nil
	}
	return c.raw.RemoteAddr()
}

// SetDeadline sets the read and write deadlines on the underlying net.Conn.
func (c *Conn) SetDeadline(t time.Time) error {
	if c == nil || c.raw == nil {
		return pqc.ErrInvalidKey
	}
	return c.raw.SetDeadline(t)
}

// SetReadDeadline sets the read deadline on the underlying net.Conn.
func (c *Conn) SetReadDeadline(t time.Time) error {
	if c == nil || c.raw == nil {
		return pqc.ErrInvalidKey
	}
	return c.raw.SetReadDeadline(t)
}

// SetWriteDeadline sets the write deadline on the underlying net.Conn.
func (c *Conn) SetWriteDeadline(t time.Time) error {
	if c == nil || c.raw == nil {
		return pqc.ErrInvalidKey
	}
	return c.raw.SetWriteDeadline(t)
}

func (c *Conn) enterWrite() bool {
	for {
		x := c.writeState.Load()
		if x&1 != 0 {
			return false
		}
		if c.writeState.CompareAndSwap(x, x+2) {
			return true
		}
	}
}

func (c *Conn) leaveWrite() {
	c.writeState.Add(-2)
}

func (c *Conn) markClosing() (inFlightWrites int32, won bool) {
	for {
		x := c.writeState.Load()
		if x&1 != 0 {
			return 0, false
		}
		if c.writeState.CompareAndSwap(x, x|1) {
			return x >> 1, true
		}
	}
}

func sendFlight(w io.Writer, hs *cascade.Handshake) error {
	flight, err := hs.WriteFlight(nil, nil)
	if err != nil {
		return err
	}
	if len(flight) == 0 || len(flight) > maxHandshakeFlightSize {
		return pqc.ErrMessageTooLarge
	}
	frame := make([]byte, flightLenPrefixSize+len(flight))
	binary.BigEndian.PutUint32(frame[:flightLenPrefixSize], uint32(len(flight))) //nolint:gosec // bounded by maxHandshakeFlightSize
	copy(frame[flightLenPrefixSize:], flight)
	return writeFull(w, frame)
}

func recvFlight(ctx context.Context, r io.Reader, hs *cascade.Handshake) error {
	var hdr [flightLenPrefixSize]byte
	if err := readFullHandshake(r, hdr[:]); err != nil {
		return err
	}
	n := binary.BigEndian.Uint32(hdr[:])
	if n == 0 {
		return pqc.ErrOpenFailed
	}
	if n > maxHandshakeFlightSize {
		return pqc.ErrMessageTooLarge
	}
	buf := make([]byte, n)
	if err := readFullHandshake(r, buf); err != nil {
		return err
	}
	appPayload, err := hs.ReadFlightContext(ctx, buf)
	if err != nil {
		return err
	}
	if len(appPayload) != 0 {
		subtleext.ClearBytes(appPayload)
		return pqc.ErrOpenFailed
	}
	return nil
}

func readFullHandshake(r io.Reader, buf []byte) error {
	if _, err := io.ReadFull(r, buf); err != nil {
		if errors.Is(err, io.EOF) || errors.Is(err, io.ErrUnexpectedEOF) {
			return pqc.ErrTruncatedStream
		}
		return err
	}
	return nil
}

func writeFull(w io.Writer, b []byte) error {
	for len(b) > 0 {
		n, err := w.Write(b)
		if n > 0 {
			b = b[n:]
		}
		if err != nil {
			return err
		}
		if n == 0 {
			return io.ErrShortWrite
		}
	}
	return nil
}
