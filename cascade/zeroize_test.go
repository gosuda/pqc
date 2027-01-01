package cascade

import (
	"bytes"
	"testing"
)

func assertAllZero(t *testing.T, label string, b []byte) {
	t.Helper()
	for i, v := range b {
		if v != 0 {
			t.Fatalf("%s[%d] = %#x after Destroy", label, i, v)
		}
	}
}

func assertHandshakeZeroed(t *testing.T, h *Handshake) {
	t.Helper()
	h.mu.Lock()
	defer h.mu.Unlock()
	assertAllZero(t, "cli.kPake", h.kPake[:])
	assertAllZero(t, "cli.kSym", h.kSym[:])
	assertAllZero(t, "cli.st.ck", h.st.ck[:])
}

func assertSessionZeroed(t *testing.T, s *Session) {
	t.Helper()
	s.recvMu.Lock()
	s.sendMu.Lock()
	s.metaMu.RLock()
	defer s.metaMu.RUnlock()
	defer s.sendMu.Unlock()
	defer s.recvMu.Unlock()
	assertAllZero(t, "sess.nextPSK", s.nextPSK[:])
	assertAllZero(t, "sess.send.chain", s.send.chain[:])
	assertAllZero(t, "sess.send.hpKey", s.send.hpKey[:])
	assertAllZero(t, "sess.recv.rRoot", s.recv.rRoot[:])
	assertAllZero(t, "sess.recv.curSlot.chain", s.recv.curSlot.chain[:])
}

func TestDestroyZeroesIdentityAndPSK(t *testing.T) {
	id, err := GenerateIdentity()
	if err != nil {
		t.Fatalf("GenerateIdentity: %v", err)
	}
	id.Destroy()
	id.mu.RLock()
	assertAllZero(t, "id.masterSeed", id.masterSeed[:])
	if !id.destroyed || id.decafSK != nil || id.p521SK != nil || id.stageSKs != nil {
		t.Fatal("Identity fields not cleared")
	}
	id.mu.RUnlock()

	psk, err := GeneratePSK()
	if err != nil {
		t.Fatalf("GeneratePSK: %v", err)
	}
	psk.mu.RLock()
	backing := psk.raw
	psk.mu.RUnlock()
	psk.Destroy()
	assertAllZero(t, "psk.raw", backing)
}

func TestDestroyZeroesHandshakeAndSession(t *testing.T) {
	s := Default()
	alice, _ := s.GenerateIdentity()
	bob, _ := s.GenerateIdentity()
	defer alice.Destroy()
	defer bob.Destroy()

	cli, _ := NewClient(ClientConfig{Identity: alice, Peer: PinnedPeer(bob.PublicKey()), Datagram: DatagramConfig{HeaderMask: true}})
	srv, _ := NewServer(ServerConfig{Identity: bob, Peer: AnyPeer(), Datagram: DatagramConfig{HeaderMask: true}})
	f1, _ := cli.WriteFlight(nil, nil)
	_, _ = srv.ReadFlight(f1)
	f2, _ := srv.WriteFlight(nil, nil)
	_, _ = cli.ReadFlight(f2)

	iSess, _, _ := cli.Finish()
	rSess, _, _ := srv.Finish()

	assertHandshakeZeroed(t, cli)

	iSess.Destroy()
	assertSessionZeroed(t, iSess)

	var buf bytes.Buffer
	sw, _ := rSess.NewWriter(&buf, nil)
	sw.Abort()
	rSess.sendMu.Lock()
	assertAllZero(t, "rSess.send.chain", rSess.send.chain[:])
	rSess.sendMu.Unlock()

	sr, _ := rSess.NewReader(&buf, nil)
	sr.Abort()
	rSess.recvMu.Lock()
	assertAllZero(t, "rSess.recv.curSlot.chain", rSess.recv.curSlot.chain[:])
	rSess.recvMu.Unlock()
}
