package cascade_test

import (
	"context"
	"crypto/fips140"
	"errors"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
	"gosuda.org/pqc/kem/hqc"
	"gosuda.org/pqc/kem/mlkem"
)

func testThreeStageSuite(t *testing.T) cascade.Suite {
	t.Helper()
	s, err := cascade.NewSuite(
		pqc.SuiteCascadeDecaf448MLKEM1024HQC5AES256GCM,
		mlkem.MLKEM1024(),
		hqc.HQC5(),
	)
	if err != nil {
		t.Fatalf("NewSuite 0x24: %v", err)
	}
	return s
}

type mislabeledKEM struct{ pqc.KEM }

func (mislabeledKEM) Name() string { return "other" }

func TestCascadeRequiresRegisteredStages(t *testing.T) {
	for _, stages := range [][]pqc.KEM{
		{hqc.HQC5(), mlkem.MLKEM1024()},
		{mislabeledKEM{mlkem.MLKEM1024()}, hqc.HQC5()},
		{mlkem.MLKEM1024(), nil},
	} {
		if _, err := cascade.NewSuite(pqc.SuiteCascadeDecaf448MLKEM1024HQC5AES256GCM, stages...); !errors.Is(err, pqc.ErrInvalidInput) {
			t.Fatalf("unregistered KEM sequence: %v", err)
		}
	}
}

func mustIdentity(t *testing.T, s cascade.Suite) *cascade.Identity {
	t.Helper()
	id, err := s.GenerateIdentity()
	if err != nil {
		t.Fatalf("GenerateIdentity(%s): %v", s.Name(), err)
	}
	t.Cleanup(id.Destroy)
	return id
}

func mustPSK(t *testing.T, secret []byte) *cascade.PSK {
	t.Helper()
	psk, err := cascade.ImportPSK(secret)
	if err != nil {
		t.Fatalf("ImportPSK: %v", err)
	}
	t.Cleanup(psk.Destroy)
	return psk
}

type resolverFunc func(context.Context, *cascade.StaticPublicKey, []byte) (*cascade.PSK, error)

func (f resolverFunc) ResolvePSK(ctx context.Context, peer *cascade.StaticPublicKey, hint []byte) (*cascade.PSK, error) {
	return f(ctx, peer, hint)
}

func mustFlight(t *testing.T, hs *cascade.Handshake, payload []byte) []byte {
	t.Helper()
	f, err := hs.WriteFlight(nil, payload)
	if err != nil {
		t.Fatalf("WriteFlight: %v", err)
	}
	return f
}

func mustRead(t *testing.T, hs *cascade.Handshake, flight []byte, want string) {
	t.Helper()
	got, err := hs.ReadFlight(flight)
	if err != nil || string(got) != want {
		t.Fatalf("ReadFlight = (%q, %v), want %q", got, err, want)
	}
}

type sessionPair struct {
	iSess *cascade.Session
	rSess *cascade.Session
	iInfo *cascade.SessionInfo
	rInfo *cascade.SessionInfo
}

func finishPair(t *testing.T, cli, srv *cascade.Handshake) sessionPair {
	t.Helper()
	if !cli.Done() || !srv.Done() {
		t.Fatal("handshakes did not finish")
	}
	iSess, iInfo, err := cli.Finish()
	if err != nil {
		t.Fatalf("cli.Finish: %v", err)
	}
	t.Cleanup(iSess.Destroy)
	rSess, rInfo, err := srv.Finish()
	if err != nil {
		t.Fatalf("srv.Finish: %v", err)
	}
	t.Cleanup(rSess.Destroy)
	if iInfo.TranscriptHash != rInfo.TranscriptHash {
		t.Fatal("transcript hash mismatch")
	}
	return sessionPair{iSess: iSess, rSess: rSess, iInfo: iInfo, rInfo: rInfo}
}

func runXXHandshake(t *testing.T, cliCfg cascade.ClientConfig, srvCfg cascade.ServerConfig) sessionPair {
	t.Helper()
	cli, err := cascade.NewClient(cliCfg)
	if err != nil {
		t.Fatalf("NewClient XX: %v", err)
	}
	defer cli.Destroy()
	srv, err := cascade.NewServer(srvCfg)
	if err != nil {
		t.Fatalf("NewServer XX: %v", err)
	}
	defer srv.Destroy()

	mustRead(t, srv, mustFlight(t, cli, nil), "")
	mustRead(t, cli, mustFlight(t, srv, nil), "")
	mustRead(t, srv, mustFlight(t, cli, []byte("xx-15rtt")), "xx-15rtt")
	mustRead(t, cli, mustFlight(t, srv, nil), "")
	return finishPair(t, cli, srv)
}

func runIKHandshake(t *testing.T, cliCfg cascade.ClientConfig, srvCfg cascade.ServerConfig) sessionPair {
	t.Helper()
	cli, err := cascade.NewClient(cliCfg)
	if err != nil {
		t.Fatalf("NewClient IK: %v", err)
	}
	defer cli.Destroy()
	srv, err := cascade.NewServer(srvCfg)
	if err != nil {
		t.Fatalf("NewServer IK: %v", err)
	}
	defer srv.Destroy()

	mustRead(t, srv, mustFlight(t, cli, nil), "")
	mustRead(t, cli, mustFlight(t, srv, []byte("ik-1rtt")), "ik-1rtt")
	return finishPair(t, cli, srv)
}

func verifyIdentityBinaryRoundTrip(t *testing.T, s cascade.Suite, id *cascade.Identity) {
	t.Helper()
	bin, err := id.ExportBinary()
	if err != nil || len(bin) != 34 {
		t.Fatalf("Identity.ExportBinary len=%d err=%v", len(bin), err)
	}
	parsed, err := s.ParseIdentity(bin)
	if err != nil {
		t.Fatalf("ParseIdentity: %v", err)
	}
	defer parsed.Destroy()
	if !parsed.PublicKey().Equal(id.PublicKey()) {
		t.Fatal("ParseIdentity public key mismatch")
	}
}

func verifyIdentitySeedAndPKRoundTrip(t *testing.T, s cascade.Suite, id *cascade.Identity) {
	t.Helper()
	seed, err := id.ExportSeed()
	if err != nil || len(seed) != 32 {
		t.Fatalf("Seed len=%d err=%v", len(seed), err)
	}
	fromSeed, err := s.ImportIdentitySeed(seed)
	if err != nil || !fromSeed.PublicKey().Equal(id.PublicKey()) {
		t.Fatalf("ImportIdentitySeed mismatch: %v", err)
	}
	fromSeed.Destroy()

	pkBin, err := id.PublicKey().MarshalBinary()
	if err != nil {
		t.Fatalf("StaticPublicKey.MarshalBinary: %v", err)
	}
	pkParsed, err := s.ParseStaticPublicKey(pkBin)
	if err != nil || !pkParsed.Equal(id.PublicKey()) {
		t.Fatalf("ParseStaticPublicKey mismatch: %v", err)
	}
}

func TestCascadeAllSuitesXXAndIK(t *testing.T) {
	suites := []cascade.Suite{
		cascade.Default(),
		cascade.NIST(),
		testThreeStageSuite(t),
	}
	for _, s := range suites {
		t.Run(s.Name(), func(t *testing.T) {
			alice := mustIdentity(t, s)
			bob := mustIdentity(t, s)
			verifyIdentityBinaryRoundTrip(t, s, bob)
			verifyIdentitySeedAndPKRoundTrip(t, s, bob)

			spXX := runXXHandshake(t,
				cascade.ClientConfig{Identity: alice, Peer: cascade.AnyPeer(), Datagram: cascade.DatagramConfig{HeaderMask: true}, Context: []byte("ctx-xx")},
				cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer(), Datagram: cascade.DatagramConfig{HeaderMask: true}, Context: []byte("ctx-xx")},
			)
			if spXX.iInfo.Pattern != cascade.PatternXX || spXX.rInfo.Pattern != cascade.PatternXX {
				t.Fatalf("unexpected patterns: %v / %v", spXX.iInfo.Pattern, spXX.rInfo.Pattern)
			}
			if spXX.iSess.Security().Has(pqc.AttrPAKE) {
				t.Fatal("NoPSK session must drop AttrPAKE")
			}
			verifyDatagramAndConfirmation(t, spXX, true)

			nextPSKBytes, nextPSKID, _ := spXX.iSess.NextPSK()
			resPSK := mustPSK(t, nextPSKBytes[:])
			spIK := runIKHandshake(t,
				cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey()), Auth: cascade.ResumeWith(resPSK, nextPSKID[:])},
				cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer(), Auth: cascade.SharedPSK(resPSK)},
			)
			if spIK.iInfo.Pattern != cascade.PatternIK || !spIK.iInfo.UsedPSK || !spIK.rInfo.UsedPSK {
				t.Fatalf("IK resumption info unexpected: %+v / %+v", spIK.iInfo, spIK.rInfo)
			}
			verifyDatagramAndConfirmation(t, spIK, false)
			runSingleKEMRatchet(t, spIK.iSess, spIK.rSess, []byte("resumed-session"))
		})
	}
}

func testCPaceAESGCMSuite(t *testing.T) cascade.Suite {
	t.Helper()
	s, err := cascade.NewSuite(pqc.SuiteCascadeDecaf448MLKEM1024AES256GCM, mlkem.MLKEM1024())
	if err != nil {
		t.Fatalf("NewSuite 0x26: %v", err)
	}
	return s
}

func TestCascadePasswordAuth(t *testing.T) {
	if fips140.Enforced() {
		t.Skip("requires fips140=off or fips140=on")
	}
	raw := []byte("short-pw")
	if _, err := cascade.ImportPSK(raw); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("ImportPSK(password) = %v, want ErrInvalidKey", err)
	}
	password, err := cascade.NewPassword(raw)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(password.Destroy)
	auth := cascade.PasswordAuth(password)
	s := cascade.Default()
	sp := runXXHandshake(t,
		cascade.ClientConfig{Identity: mustIdentity(t, s), Peer: cascade.AnyPeer(), Auth: auth},
		cascade.ServerConfig{Identity: mustIdentity(t, s), Peer: cascade.AnyPeer(), Auth: auth},
	)
	if !sp.iSess.Security().Has(pqc.AttrPAKE) {
		t.Fatal("CPace password session must preserve AttrPAKE")
	}
	s = testCPaceAESGCMSuite(t)
	alice, bob := mustIdentity(t, s), mustIdentity(t, s)
	sp = runIKHandshake(t,
		cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey()), Auth: auth},
		cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer(), Auth: auth},
	)
	if !sp.iInfo.UsedPSK || !sp.rInfo.UsedPSK || !sp.iSess.Security().Has(pqc.AttrPAKE) {
		t.Fatal("AES-GCM CPace suite did not use the password")
	}
	verifyP521PasswordRejected(t, password)
}

func verifyP521PasswordRejected(t *testing.T, password *cascade.Password) {
	t.Helper()
	s := cascade.NIST()
	alice, bob := mustIdentity(t, s), mustIdentity(t, s)
	auth := cascade.PasswordAuth(password)
	if _, err := cascade.NewClient(cascade.ClientConfig{Identity: alice, Peer: cascade.AnyPeer(), Auth: auth}); !errors.Is(err, pqc.ErrPolicyViolation) {
		t.Fatalf("P-521 client with password = %v, want ErrPolicyViolation", err)
	}
	if _, err := cascade.NewServer(cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer(), Auth: auth}); !errors.Is(err, pqc.ErrPolicyViolation) {
		t.Fatalf("P-521 server with password = %v, want ErrPolicyViolation", err)
	}
	verifyResolverDummyF2(t, dummyPSKCase{alice: alice, bob: bob, resolvedSize: 31})
}

type dummyPSKCase struct {
	alice        *cascade.Identity
	bob          *cascade.Identity
	requirePSK   bool
	resolvedSize int
	resErr       error
}

func verifyResolverDummyF2(t *testing.T, tc dummyPSKCase) {
	t.Helper()
	// A truncated all-zero PSK above the HKDF floor would derive the same
	// keys as the client's PSK if the server used it instead of a dummy.
	cliPSK := mustPSK(t, make([]byte, 32))
	cli, err := cascade.NewClient(cascade.ClientConfig{
		Identity: tc.alice, Peer: cascade.PinnedPeer(tc.bob.PublicKey()),
		Auth: cascade.ResumeWith(cliPSK, []byte("ticket")),
	})
	if err != nil {
		t.Fatalf("NewClient: %v", err)
	}
	defer cli.Destroy()
	resolver := resolverFunc(func(context.Context, *cascade.StaticPublicKey, []byte) (*cascade.PSK, error) {
		if tc.resolvedSize != 0 {
			if key, err := cascade.ImportPSK(make([]byte, tc.resolvedSize)); key != nil || !errors.Is(err, pqc.ErrInvalidKey) {
				t.Fatalf("ImportPSK short = (%v, %v)", key != nil, err)
			}
			return new(cascade.PSK), nil
		}
		return nil, tc.resErr
	})
	auth := cascade.OptionalResolvedPSK(resolver)
	if tc.requirePSK {
		auth = cascade.RequireResolvedPSK(resolver)
	}
	srv, err := cascade.NewServer(cascade.ServerConfig{Identity: tc.bob, Peer: cascade.AnyPeer(), Auth: auth})
	if err != nil {
		t.Fatalf("NewServer: %v", err)
	}
	defer srv.Destroy()
	mustRead(t, srv, mustFlight(t, cli, nil), "")
	f2 := mustFlight(t, srv, []byte("response payload"))
	if payload, err := cli.ReadFlight(f2); len(payload) != 0 || !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("client F2 under dummy PSK = (%d bytes, %v), want (0, ErrOpenFailed)", len(payload), err)
	}
	assertHandshakeRejected(t, cli)
	sess, info, err := srv.Finish()
	if err != nil {
		t.Fatalf("server Finish: %v", err)
	}
	defer sess.Destroy()
	if !info.UsedPSK {
		t.Fatal("server treated the lookup as a no-PSK handshake")
	}
	if _, _, err := sess.NextPSK(); !errors.Is(err, cascade.ErrNotConfirmed) {
		t.Fatalf("unconfirmed session NextPSK = %v, want ErrNotConfirmed", err)
	}
}

func TestCascadePSKResolverFourCases(t *testing.T) {
	s := cascade.Default()
	alice, bob := mustIdentity(t, s), mustIdentity(t, s)
	client := cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())}
	server := cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()}
	t.Run("borrowed", func(t *testing.T) {
		verifyBorrowedResolver(t, client, server)
	})
	t.Run("optional-empty", func(t *testing.T) {
		server.Auth = cascade.OptionalResolvedPSK(resolverFunc(func(context.Context, *cascade.StaticPublicKey, []byte) (*cascade.PSK, error) {
			return nil, nil
		}))
		if sp := runIKHandshake(t, client, server); sp.rInfo.UsedPSK {
			t.Fatal("optional lookup without key should not use PSK")
		}
	})
	verifyResolverDummyF2(t, dummyPSKCase{alice: alice, bob: bob, requirePSK: true})
	verifyResolverDummyF2(t, dummyPSKCase{alice: alice, bob: bob, resErr: cascade.ErrPSKNotFound})
	t.Run("store-error", func(t *testing.T) {
		sentinel := errors.New("db unavailable")
		server.Auth = cascade.OptionalResolvedPSK(resolverFunc(func(context.Context, *cascade.StaticPublicKey, []byte) (*cascade.PSK, error) {
			return nil, sentinel
		}))
		f1 := resolverTestFlight(t, client)
		srv := mustServer(t, server)
		if got, err := srv.ReadFlight(f1); len(got) != 0 || !errors.Is(err, sentinel) {
			t.Fatalf("lookup failure = (%d bytes, %v), want %v", len(got), err, sentinel)
		}
		assertHandshakeRejected(t, srv)
	})
}

func verifyBorrowedResolver(t *testing.T, client cascade.ClientConfig, server cascade.ServerConfig) {
	t.Helper()
	secret := []byte("resolver-secret-key-0123456789ab")
	client.Auth = cascade.ResumeWith(mustPSK(t, secret), []byte("ticket-1"))
	borrowed := mustPSK(t, secret)
	server.Auth = cascade.RequireResolvedPSK(resolverFunc(func(_ context.Context, peer *cascade.StaticPublicKey, hint []byte) (*cascade.PSK, error) {
		if !peer.Equal(client.Identity.PublicKey()) || string(hint) != "ticket-1" {
			return nil, errors.New("unexpected lookup")
		}
		return borrowed, nil
	}))
	for range 2 {
		if sp := runIKHandshake(t, client, server); !sp.rInfo.UsedPSK {
			t.Fatal("borrowed key was not used")
		}
	}
}

func TestCascadePSKResolverGuardAndXXPolicy(t *testing.T) {
	s := cascade.Default()
	alice := mustIdentity(t, s)
	bob := mustIdentity(t, s)

	cliXX, _ := cascade.NewClient(cascade.ClientConfig{Identity: alice, Peer: cascade.AnyPeer()})
	defer cliXX.Destroy()
	srvReq := mustServer(t, cascade.ServerConfig{
		Identity: bob, Peer: cascade.AnyPeer(),
		Auth: cascade.RequireResolvedPSK(resolverFunc(func(context.Context, *cascade.StaticPublicKey, []byte) (*cascade.PSK, error) {
			return nil, cascade.ErrPSKNotFound
		})),
	})
	defer srvReq.Destroy()
	if _, err := srvReq.ReadFlight(mustFlight(t, cliXX, nil)); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("XX F1 on RequirePSK resolver server = %v, want ErrOpenFailed", err)
	}

	sp := runXXHandshake(t,
		cascade.ClientConfig{Identity: alice, Peer: cascade.AnyPeer()},
		cascade.ServerConfig{
			Identity: bob, Peer: cascade.AnyPeer(),
			Auth: cascade.OptionalResolvedPSK(resolverFunc(func(context.Context, *cascade.StaticPublicKey, []byte) (*cascade.PSK, error) {
				return nil, errors.New("must not be called in XX")
			})),
		},
	)
	if sp.rInfo.UsedPSK {
		t.Fatal("XX on optional resolver server must use NoPSK")
	}

	verifyResolverConcurrentGuard(t, alice, bob)
}

func verifyResolverConcurrentGuard(t *testing.T, alice, bob *cascade.Identity) {
	t.Helper()
	entered := make(chan struct{})
	release := make(chan struct{})
	cliIK, _ := cascade.NewClient(cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())})
	defer cliIK.Destroy()
	f1 := mustFlight(t, cliIK, nil)

	borrowed := mustPSK(t, []byte("borrowed-psk-must-not-be-cleared!"))
	srvBlock := mustServer(t, cascade.ServerConfig{
		Identity: bob, Peer: cascade.AnyPeer(),
		Auth: cascade.RequireResolvedPSK(resolverFunc(func(context.Context, *cascade.StaticPublicKey, []byte) (*cascade.PSK, error) {
			close(entered)
			<-release
			return borrowed, nil
		})),
	})
	var wg sync.WaitGroup
	var readErr error
	wg.Go(func() {
		_, readErr = srvBlock.ReadFlight(f1)
	})
	<-entered
	if _, err := srvBlock.ReadFlight(f1); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("concurrent ReadFlight while resolving = %v, want ErrInvalidInput", err)
	}
	srvBlock.Destroy()
	close(release)
	wg.Wait()
	if !errors.Is(readErr, pqc.ErrKeyDestroyed) {
		t.Fatalf("ReadFlight after mid-callback Destroy = %v, want ErrKeyDestroyed", readErr)
	}
	runIKHandshake(t,
		cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey()), Auth: cascade.SharedPSK(borrowed)},
		cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer(), Auth: cascade.SharedPSK(mustPSK(t, []byte("borrowed-psk-must-not-be-cleared!")))},
	)
}

func TestCascadeFailureAtomicityMatrix(t *testing.T) {
	s := cascade.Default()
	alice := mustIdentity(t, s)
	bob := mustIdentity(t, s)

	cli, _ := cascade.NewClient(cascade.ClientConfig{Identity: alice, Peer: cascade.AnyPeer()})
	defer cli.Destroy()
	srv, _ := cascade.NewServer(cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()})
	defer srv.Destroy()
	f1 := mustFlight(t, cli, nil)
	badF1 := append([]byte(nil), f1...)
	badF1[2+56] = 0xFF
	badF1[2+57] = 0xFF
	if _, err := srv.ReadFlight(badF1); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("malformed XX F1 ek_I = %v, want ErrOpenFailed", err)
	}
	mustRead(t, srv, f1, "")
	f2 := mustFlight(t, srv, nil)

	cliBad, _ := cascade.NewClient(cascade.ClientConfig{Identity: alice, Peer: cascade.AnyPeer()})
	defer cliBad.Destroy()
	_ = mustFlight(t, cliBad, nil)
	badF2 := append([]byte(nil), f2...)
	badF2[len(badF2)-1] ^= 0xFF
	if _, err := cliBad.ReadFlight(badF2); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("tampered XX F2 = %v, want ErrOpenFailed", err)
	}
	if _, err := cliBad.ReadFlight(f2); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("retry after fatal XX F2 = %v, want ErrKeyDestroyed", err)
	}

	mustRead(t, cli, f2, "")
	f3 := mustFlight(t, cli, []byte("ok-after-2-fails"))
	badF3A := append([]byte(nil), f3...)
	badF3A[0] ^= 0xFF
	if _, err := srv.ReadFlight(badF3A); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("Block3A fail 1 = %v, want ErrOpenFailed", err)
	}
	if _, err := srv.ReadFlight(badF3A); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("Block3A fail 2 = %v, want ErrOpenFailed", err)
	}
	mustRead(t, srv, f3, "ok-after-2-fails")
}

func TestCascadeIKAndXXF3BF4FatalFailures(t *testing.T) {
	s := cascade.Default()
	alice := mustIdentity(t, s)
	bob := mustIdentity(t, s)

	cliIK, _ := cascade.NewClient(cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())})
	defer cliIK.Destroy()
	srvIK, _ := cascade.NewServer(cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()})
	defer srvIK.Destroy()
	ikF1 := mustFlight(t, cliIK, nil)
	badIKF1 := append([]byte(nil), ikF1...)
	badIKF1[len(badIKF1)-1] ^= 0xFF
	if _, err := srvIK.ReadFlight(badIKF1); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("tampered IK F1 = %v, want ErrOpenFailed", err)
	}
	mustRead(t, srvIK, ikF1, "")
	ikF2 := mustFlight(t, srvIK, nil)
	badIKF2 := append([]byte(nil), ikF2...)
	badIKF2[len(badIKF2)-1] ^= 0xFF
	if _, err := cliIK.ReadFlight(badIKF2); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("tampered IK F2 = %v, want ErrOpenFailed", err)
	}
	if _, err := cliIK.ReadFlight(ikF2); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("retry after fatal IK F2 = %v, want ErrKeyDestroyed", err)
	}

	cliXX, _ := cascade.NewClient(cascade.ClientConfig{Identity: alice, Peer: cascade.AnyPeer()})
	defer cliXX.Destroy()
	srvXX, _ := cascade.NewServer(cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()})
	defer srvXX.Destroy()
	mustRead(t, srvXX, mustFlight(t, cliXX, nil), "")
	mustRead(t, cliXX, mustFlight(t, srvXX, nil), "")
	xxF3 := mustFlight(t, cliXX, nil)
	badF3B := append([]byte(nil), xxF3...)
	badF3B[len(badF3B)-1] ^= 0xFF
	if _, err := srvXX.ReadFlight(badF3B); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("tampered XX F3B = %v, want ErrOpenFailed", err)
	}
	if _, err := srvXX.ReadFlight(xxF3); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("retry after fatal XX F3B = %v, want ErrKeyDestroyed", err)
	}
}

func TestCascadeXXBlock3AThirdFailIsFatal(t *testing.T) {
	s := cascade.Default()
	alice := mustIdentity(t, s)
	bob := mustIdentity(t, s)
	cli, _ := cascade.NewClient(cascade.ClientConfig{Identity: alice, Peer: cascade.AnyPeer()})
	defer cli.Destroy()
	srv, _ := cascade.NewServer(cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()})
	defer srv.Destroy()
	mustRead(t, srv, mustFlight(t, cli, nil), "")
	mustRead(t, cli, mustFlight(t, srv, nil), "")
	f3 := mustFlight(t, cli, nil)
	badF3A := append([]byte(nil), f3...)
	badF3A[0] ^= 0xFF
	for i := range 3 {
		if _, err := srv.ReadFlight(badF3A); !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("Block3A fail %d = %v, want ErrOpenFailed", i+1, err)
		}
	}
	if _, err := srv.ReadFlight(f3); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("valid F3 after 3 Block3A fails = %v, want ErrKeyDestroyed", err)
	}
}

func TestCascadePSKResolverPanicRecoveryFailsClosed(t *testing.T) {
	s := cascade.Default()
	alice := mustIdentity(t, s)
	bob := mustIdentity(t, s)
	cli, err := cascade.NewClient(cascade.ClientConfig{
		Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey()),
		Auth: cascade.ResumeWith(mustPSK(t, make([]byte, 32)), []byte("panic-hint")),
	})
	if err != nil {
		t.Fatalf("NewClient: %v", err)
	}
	defer cli.Destroy()
	f1 := mustFlight(t, cli, nil)

	srv, err := cascade.NewServer(cascade.ServerConfig{
		Identity: bob, Peer: cascade.AnyPeer(),
		Auth: cascade.OptionalResolvedPSK(resolverFunc(func(context.Context, *cascade.StaticPublicKey, []byte) (*cascade.PSK, error) {
			panic("simulated resolver panic")
		})),
	})
	if err != nil {
		t.Fatalf("NewServer: %v", err)
	}
	defer srv.Destroy()

	var recovered any
	func() {
		defer func() { recovered = recover() }()
		_, _ = srv.ReadFlight(f1)
	}()
	if recovered == nil {
		t.Fatal("expected panic from PSKResolver")
	}
	if srv.Done() {
		t.Fatal("Handshake.Done() must be false after resolver panic")
	}
	if _, err := srv.ReadFlight(f1); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("ReadFlight after resolver panic = %v, want ErrKeyDestroyed (not wedged ErrInvalidInput)", err)
	}
	if _, err := srv.WriteFlight(nil, nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("WriteFlight after resolver panic = %v, want ErrKeyDestroyed", err)
	}
	if _, _, err := srv.Finish(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("Finish after resolver panic = %v, want ErrKeyDestroyed", err)
	}
}

func TestCascadeWriteFlightAliasDoesNotMutateHandshake(t *testing.T) {
	s := cascade.Default()
	alice := mustIdentity(t, s)
	bob := mustIdentity(t, s)

	// XX F3: aliased dst/appPayload must fail before mutating state so retry completes cleanly.
	cliXX, _ := cascade.NewClient(cascade.ClientConfig{Identity: alice, Peer: cascade.AnyPeer()})
	defer cliXX.Destroy()
	srvXX, _ := cascade.NewServer(cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()})
	defer srvXX.Destroy()
	mustRead(t, srvXX, mustFlight(t, cliXX, nil), "")
	mustRead(t, cliXX, mustFlight(t, srvXX, nil), "")

	aliasBuf := make([]byte, 16384)
	copy(aliasBuf, "xx-f3-payload")
	if _, err := cliXX.WriteFlight(aliasBuf[:0], aliasBuf[:13]); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("aliased XX F3 WriteFlight = %v, want ErrInvalidInput", err)
	}
	mustRead(t, srvXX, mustFlight(t, cliXX, []byte("xx-f3-payload")), "xx-f3-payload")
	mustRead(t, cliXX, mustFlight(t, srvXX, nil), "")
	_ = finishPair(t, cliXX, srvXX)

	// IK F2: aliased dst/appPayload must fail before mutating state so retry completes cleanly.
	cliIK, _ := cascade.NewClient(cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())})
	defer cliIK.Destroy()
	srvIK, _ := cascade.NewServer(cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()})
	defer srvIK.Destroy()
	mustRead(t, srvIK, mustFlight(t, cliIK, nil), "")

	copy(aliasBuf, "ik-f2-payload")
	if _, err := srvIK.WriteFlight(aliasBuf[:0], aliasBuf[:13]); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("aliased IK F2 WriteFlight = %v, want ErrInvalidInput", err)
	}
	mustRead(t, cliIK, mustFlight(t, srvIK, []byte("ik-f2-payload")), "ik-f2-payload")
	_ = finishPair(t, cliIK, srvIK)
}
