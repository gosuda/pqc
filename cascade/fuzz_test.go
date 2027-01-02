package cascade

import (
	"bytes"
	"testing"
)

const maxFuzzInput = 65536

func buildFuzzSeedIdentity(f *testing.F, s Suite, salt byte) *Identity {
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

func FuzzCascadeParsers(f *testing.F) {
	s := Default()
	alice := buildFuzzSeedIdentity(f, s, 0x11)
	bob := buildFuzzSeedIdentity(f, s, 0x22)
	defer alice.Destroy()
	defer bob.Destroy()

	cliXX, _ := NewClient(ClientConfig{Identity: alice, Peer: AnyPeer()})
	xxF1, _ := cliXX.WriteFlight(nil, nil)
	cliXX.Destroy()

	cliIK, _ := NewClient(ClientConfig{Identity: alice, Peer: PinnedPeer(bob.PublicKey()), Datagram: DatagramConfig{HeaderMask: true}})
	srvIK, _ := NewServer(ServerConfig{Identity: bob, Peer: AnyPeer(), Datagram: DatagramConfig{HeaderMask: true}})
	ikF1, _ := cliIK.WriteFlight(nil, nil)
	_, _ = srvIK.ReadFlight(ikF1)
	ikF2, _ := srvIK.WriteFlight(nil, nil)
	_, _ = cliIK.ReadFlight(ikF2)
	iSess, _, _ := cliIK.Finish()
	rSess, _, _ := srvIK.Finish()
	validPkt, _ := iSess.Seal([]byte("fuzz-seed"), []byte("aad"))
	iSess.Destroy()
	rSess.Destroy()

	f.Add([]byte(nil))
	f.Add([]byte{0x30, 0x21})
	f.Add([]byte{0x31, 0x21})
	if idBin, err := bob.ExportBinary(); err == nil {
		f.Add(idBin)
	}
	if pkBin, err := bob.PublicKey().MarshalBinary(); err == nil {
		f.Add(pkBin)
	}
	f.Add(xxF1)
	f.Add(ikF1)
	f.Add(validPkt)

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		_, _ = s.ParseStaticPublicKey(data)
		if id, err := s.ParseIdentity(data); err == nil {
			id.Destroy()
		}
		if srv, err := NewServer(ServerConfig{Identity: bob, Peer: AnyPeer()}); err == nil {
			_, _ = srv.ReadFlight(data)
			srv.Destroy()
		}
		fuzzDatagramAndStream(s, alice, bob, data)
	})
}

func fuzzDatagramAndStream(s Suite, alice, bob *Identity, data []byte) {
	var sk splitKeys
	for i := range sk.cI2R {
		sk.cI2R[i] = byte(i + 1)
		sk.cR2I[i] = byte(i + 65)
	}
	sessDG, err := newSession(sessionInitParams{
		suite: s, initiator: false, headerMask: true, replayWindow: DefaultReplayWindow,
		localStaticRaw: bob.PublicKey().raw, peerStaticRaw: alice.PublicKey().raw,
		keys: &sk, core: pqsSessionCoreState{Mode: modeCoreUnbound},
	})
	if err == nil {
		_, _, _ = sessDG.Open(data, []byte("aad"))
		sessDG.Destroy()
	}
	sessSt, err := newSession(sessionInitParams{
		suite: s, initiator: false, replayWindow: DefaultReplayWindow,
		localStaticRaw: bob.PublicKey().raw, peerStaticRaw: alice.PublicKey().raw,
		keys: &sk, core: pqsSessionCoreState{Mode: modeCoreUnbound},
	})
	if err == nil {
		if sr, err := sessSt.NewReader(bytes.NewReader(data), []byte("aad")); err == nil {
			var out [64]byte
			_, _ = sr.Read(out[:])
			sr.Abort()
		}
		sessSt.Destroy()
	}
}
