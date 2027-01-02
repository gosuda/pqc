package netconn_test

import (
	"bytes"
	"context"
	"encoding/binary"
	"io"
	"net"
	"testing"
	"time"

	"gosuda.org/pqc/cascade"
	"gosuda.org/pqc/cascade/netconn"
)

type bytesAddr struct{}

func (bytesAddr) Network() string { return "fuzz" }
func (bytesAddr) String() string  { return "fuzz" }

type bytesConn struct {
	r *bytes.Reader
}

func (b *bytesConn) Read(p []byte) (int, error)         { return b.r.Read(p) }
func (b *bytesConn) Write(p []byte) (int, error)        { return io.Discard.Write(p) }
func (b *bytesConn) Close() error                       { return nil }
func (b *bytesConn) LocalAddr() net.Addr                { return bytesAddr{} }
func (b *bytesConn) RemoteAddr() net.Addr               { return bytesAddr{} }
func (b *bytesConn) SetDeadline(_ time.Time) error      { return nil }
func (b *bytesConn) SetReadDeadline(_ time.Time) error  { return nil }
func (b *bytesConn) SetWriteDeadline(_ time.Time) error { return nil }

func buildFuzzIdentity(f *testing.F, s cascade.Suite, salt byte) *cascade.Identity {
	f.Helper()
	var seed [32]byte
	for i := range seed {
		seed[i] = byte(i) ^ salt
	}
	id, err := s.ImportIdentitySeed(seed[:])
	if err != nil {
		f.Fatalf("ImportIdentitySeed: %v", err)
	}
	return id
}

func frameFlight(flight []byte) []byte {
	out := make([]byte, 4+len(flight))
	binary.BigEndian.PutUint32(out[:4], uint32(len(flight)))
	copy(out[4:], flight)
	return out
}

func FuzzNetConnHandshake(f *testing.F) {
	s := cascade.Default()
	alice := buildFuzzIdentity(f, s, 0x31)
	bob := buildFuzzIdentity(f, s, 0x42)
	defer alice.Destroy()
	defer bob.Destroy()

	cliXX, _ := cascade.NewClient(cascade.ClientConfig{Identity: alice, Peer: cascade.AnyPeer()})
	xxF1, _ := cliXX.WriteFlight(nil, nil)
	cliXX.Destroy()

	cliIK, _ := cascade.NewClient(cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())})
	srvIK, _ := cascade.NewServer(cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()})
	ikF1, _ := cliIK.WriteFlight(nil, nil)
	_, _ = srvIK.ReadFlight(ikF1)
	ikF2, _ := srvIK.WriteFlight(nil, nil)
	cliIK.Destroy()
	srvIK.Destroy()

	f.Add([]byte(nil))
	f.Add([]byte{0, 0, 0, 0})
	f.Add([]byte{0, 1, 0, 1})
	f.Add([]byte{0xFF, 0xFF, 0xFF, 0xFF})
	f.Add([]byte{0, 0, 0, 10, 0x30, 0x21})
	f.Add(frameFlight(xxF1))
	f.Add(frameFlight(ikF1))
	f.Add(frameFlight(ikF2))

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > 70000 {
			return
		}
		if srv, err := netconn.Server(&bytesConn{r: bytes.NewReader(data)}, cascade.ServerConfig{
			Identity: bob, Peer: cascade.AnyPeer(),
		}); err == nil {
			_ = srv.HandshakeContext(context.Background())
			_ = srv.Close()
		}
		cliCfg := cascade.ClientConfig{Identity: alice, Peer: cascade.AnyPeer()}
		if len(data) > 0 && data[0]&1 != 0 {
			cliCfg.Peer = cascade.PinnedPeer(bob.PublicKey())
		}
		if cli, err := netconn.Client(&bytesConn{r: bytes.NewReader(data)}, cliCfg); err == nil {
			_ = cli.HandshakeContext(context.Background())
			_ = cli.Close()
		}
	})
}
