package cascade_test

import (
	"crypto/fips140"
	"crypto/sha512"
	"errors"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
	"gosuda.org/pqc/kem/mlkem"
)

// paddedStage2KEM is a lightweight test-only pqc.KEM matching HQC-5's public key
// size (7237B) so 3-stage CascadePQS v2 suites (0x31) can be exhaustively tested
// without importing conservative heavy KEM packages into baseline cascade tests.
type paddedStage2KEM struct {
	inner pqc.KEM
}

const testStage2PKSize = 7237

func (k paddedStage2KEM) Name() string           { return "Test-MLKEM1024-Padded7237" }
func (k paddedStage2KEM) Security() pqc.Security { return k.inner.Security() }
func (k paddedStage2KEM) SeedSize() int          { return k.inner.SeedSize() }
func (k paddedStage2KEM) PublicKeySize() int     { return testStage2PKSize }
func (k paddedStage2KEM) CiphertextSize() int    { return k.inner.CiphertextSize() }
func (k paddedStage2KEM) SharedKeySize() int     { return 64 }

func (k paddedStage2KEM) ValidatePublicKey(pk []byte) error {
	if len(pk) != testStage2PKSize {
		return pqc.ErrInvalidKey
	}
	innerLen := k.inner.PublicKeySize()
	for _, b := range pk[innerLen:] {
		if b != 0 {
			return pqc.ErrInvalidKey
		}
	}
	return k.inner.ValidatePublicKey(pk[:innerLen])
}

func (k paddedStage2KEM) GenerateKey() (pqc.KEMDecapsulator, error) {
	dk, err := k.inner.GenerateKey()
	if err != nil {
		return nil, err
	}
	return &paddedStage2DK{inner: dk}, nil
}

func (k paddedStage2KEM) ExpandPrivateKey(seed []byte) (pqc.KEMDecapsulator, error) {
	dk, err := k.inner.ExpandPrivateKey(seed)
	if err != nil {
		return nil, err
	}
	return &paddedStage2DK{inner: dk}, nil
}

func (k paddedStage2KEM) Encapsulate(pk []byte) ([]byte, []byte, error) {
	if err := k.ValidatePublicKey(pk); err != nil {
		return nil, nil, err
	}
	ss, ct, err := k.inner.Encapsulate(pk[:k.inner.PublicKeySize()])
	if err != nil {
		return nil, nil, err
	}
	h := sha512.Sum512(ss)
	return h[:], ct, nil
}

type paddedStage2DK struct {
	inner pqc.KEMDecapsulator
}

func (d *paddedStage2DK) PublicKey() []byte {
	out := make([]byte, testStage2PKSize)
	copy(out, d.inner.PublicKey())
	return out
}

func (d *paddedStage2DK) Decapsulate(ct []byte) ([]byte, error) {
	ss, err := d.inner.Decapsulate(ct)
	if err != nil {
		return nil, err
	}
	h := sha512.Sum512(ss)
	return h[:], nil
}

func (d *paddedStage2DK) Destroy() { d.inner.Destroy() }

func testThreeStageSuite(t *testing.T) cascade.Suite {
	t.Helper()
	s, err := cascade.NewSuite(
		pqc.SuiteCascadeDecaf448MLKEM1024HQC5AEGIS256,
		mlkem.MLKEM1024(),
		paddedStage2KEM{inner: mlkem.MLKEM1024()},
	)
	if err != nil {
		t.Fatalf("NewSuite 0x31: %v", err)
	}
	return s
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
	psk, err := cascade.NewPSK(secret)
	if err != nil {
		t.Fatalf("NewPSK: %v", err)
	}
	t.Cleanup(psk.Destroy)
	return psk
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

func runXXHandshake(t *testing.T, cliCfg, srvCfg *cascade.Config) sessionPair {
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

func runIKHandshake(t *testing.T, cliCfg, srvCfg *cascade.Config) sessionPair {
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
	bin, err := id.MarshalBinary()
	if err != nil || len(bin) != 34 {
		t.Fatalf("Identity.MarshalBinary len=%d err=%v", len(bin), err)
	}
	parsed, err := s.UnmarshalIdentity(bin)
	if err != nil {
		t.Fatalf("UnmarshalIdentity: %v", err)
	}
	defer parsed.Destroy()
	if !parsed.PublicKey().Equal(id.PublicKey()) {
		t.Fatal("UnmarshalIdentity public key mismatch")
	}
}

func verifyIdentitySeedAndPKRoundTrip(t *testing.T, s cascade.Suite, id *cascade.Identity) {
	t.Helper()
	seed, err := id.Seed()
	if err != nil || len(seed) != 32 {
		t.Fatalf("Seed len=%d err=%v", len(seed), err)
	}
	fromSeed, err := s.ParseIdentitySeed(seed)
	if err != nil || !fromSeed.PublicKey().Equal(id.PublicKey()) {
		t.Fatalf("ParseIdentitySeed mismatch: %v", err)
	}
	fromSeed.Destroy()

	pkBin, err := id.PublicKey().MarshalBinary()
	if err != nil {
		t.Fatalf("StaticPublicKey.MarshalBinary: %v", err)
	}
	pkParsed, err := s.UnmarshalStaticPublicKey(pkBin)
	if err != nil || !pkParsed.Equal(id.PublicKey()) {
		t.Fatalf("UnmarshalStaticPublicKey mismatch: %v", err)
	}
}

func TestCascadeAllSuitesXXAndIK(t *testing.T) {
	suites := []cascade.Suite{
		cascade.Default(),
		cascade.FIPS(),
		testThreeStageSuite(t),
	}
	for _, s := range suites {
		t.Run(s.Name(), func(t *testing.T) {
			alice := mustIdentity(t, s)
			bob := mustIdentity(t, s)
			verifyIdentityBinaryRoundTrip(t, s, bob)
			verifyIdentitySeedAndPKRoundTrip(t, s, bob)

			spXX := runXXHandshake(t,
				&cascade.Config{Suite: s, LocalIdentity: alice, HeaderMask: true, Context: []byte("ctx-xx")},
				&cascade.Config{Suite: s, LocalIdentity: bob, HeaderMask: true, Context: []byte("ctx-xx")},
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
				&cascade.Config{Suite: s, LocalIdentity: alice, RemoteStatic: bob.PublicKey(), PSK: resPSK, PSKHint: nextPSKID[:]},
				&cascade.Config{Suite: s, LocalIdentity: bob, PSK: resPSK, RequirePSK: true},
			)
			if spIK.iInfo.Pattern != cascade.PatternIK || !spIK.iInfo.UsedPSK || !spIK.rInfo.UsedPSK {
				t.Fatalf("IK resumption info unexpected: %+v / %+v", spIK.iInfo, spIK.rInfo)
			}
			verifyDatagramAndConfirmation(t, spIK, false)
		})
	}
}

func testCPaceAESGCMSuite(t *testing.T) cascade.Suite {
	t.Helper()
	s, err := cascade.NewSuite(pqc.SuiteCascadeDecaf448MLKEM1024AES256GCM, mlkem.MLKEM1024())
	if err != nil {
		t.Fatalf("NewSuite 0x12: %v", err)
	}
	return s
}

func TestCascadeLowEntropyPSKAndFIPSMinPSK(t *testing.T) {
	if fips140.Enforced() {
		t.Skip("requires fips140=off or fips140=on")
	}
	sDef := cascade.Default()
	alice := mustIdentity(t, sDef)
	bob := mustIdentity(t, sDef)
	shortPSK := mustPSK(t, []byte("short-pw"))
	sp := runXXHandshake(t,
		&cascade.Config{Suite: sDef, LocalIdentity: alice, PSK: shortPSK},
		&cascade.Config{Suite: sDef, LocalIdentity: bob, PSK: shortPSK, RequirePSK: true},
	)
	if !sp.iSess.Security().Has(pqc.AttrPAKE) {
		t.Fatal("CPace PSK session must preserve AttrPAKE")
	}

	sCPaceAES := testCPaceAESGCMSuite(t)
	aesAlice := mustIdentity(t, sCPaceAES)
	aesBob := mustIdentity(t, sCPaceAES)
	sp = runIKHandshake(t,
		&cascade.Config{Suite: sCPaceAES, LocalIdentity: aesAlice, RemoteStatic: aesBob.PublicKey(), PSK: shortPSK},
		&cascade.Config{
			Suite: sCPaceAES, LocalIdentity: aesBob, RequirePSK: true,
			PSKResolver: func(*cascade.StaticPublicKey, []byte) ([]byte, error) {
				return []byte("short-pw"), nil
			},
		},
	)
	if !sp.iInfo.UsedPSK || !sp.rInfo.UsedPSK || !sp.iSess.Security().Has(pqc.AttrPAKE) {
		t.Fatal("AES-GCM CPace suite must accept short PSKs and preserve AttrPAKE")
	}

	sFIPS := cascade.FIPS()
	fAlice := mustIdentity(t, sFIPS)
	fBob := mustIdentity(t, sFIPS)
	if _, err := cascade.NewClient(&cascade.Config{Suite: sFIPS, LocalIdentity: fAlice, PSK: shortPSK}); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("NewClient with FIPS short PSK = %v, want ErrInvalidKey", err)
	}
	if _, err := cascade.NewServer(&cascade.Config{Suite: sFIPS, LocalIdentity: fBob, PSK: shortPSK}); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("NewServer with FIPS short PSK = %v, want ErrInvalidKey", err)
	}
	verifyResolverDummyF2(t, dummyPSKCase{suite: sFIPS, alice: fAlice, bob: fBob, resolvedSize: 31})
}

type dummyPSKCase struct {
	suite        cascade.Suite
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
	cli, err := cascade.NewClient(&cascade.Config{
		Suite: tc.suite, LocalIdentity: tc.alice, RemoteStatic: tc.bob.PublicKey(),
		PSK: cliPSK, PSKHint: []byte("ticket"),
	})
	if err != nil {
		t.Fatalf("NewClient: %v", err)
	}
	defer cli.Destroy()
	srv, err := cascade.NewServer(&cascade.Config{
		Suite: tc.suite, LocalIdentity: tc.bob, RequirePSK: tc.requirePSK,
		PSKResolver: func(*cascade.StaticPublicKey, []byte) ([]byte, error) {
			if tc.resolvedSize != 0 {
				return make([]byte, tc.resolvedSize), nil
			}
			return nil, tc.resErr
		},
	})
	if err != nil {
		t.Fatalf("NewServer: %v", err)
	}
	defer srv.Destroy()
	mustRead(t, srv, mustFlight(t, cli, nil), "")
	f2 := mustFlight(t, srv, nil)
	if _, err := cli.ReadFlight(f2); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("client F2 under dummy PSK = %v, want ErrOpenFailed", err)
	}
	sess, info, err := srv.Finish()
	if err != nil {
		t.Fatalf("server Finish: %v", err)
	}
	defer sess.Destroy()
	if !info.UsedPSK {
		t.Fatal("server treated the lookup as a no-PSK handshake")
	}
}

func TestCascadePSKResolverFourCases(t *testing.T) {
	s := cascade.Default()
	alice := mustIdentity(t, s)
	bob := mustIdentity(t, s)
	pskSecret := []byte("resolver-secret-key-0123456789ab")
	cliPSK := mustPSK(t, pskSecret)

	var gotHint []byte
	sp1 := runIKHandshake(t,
		&cascade.Config{Suite: s, LocalIdentity: alice, RemoteStatic: bob.PublicKey(), PSK: cliPSK, PSKHint: []byte("ticket-1")},
		&cascade.Config{
			Suite: s, LocalIdentity: bob, RequirePSK: true,
			PSKResolver: func(remote *cascade.StaticPublicKey, hint []byte) ([]byte, error) {
				if !remote.Equal(alice.PublicKey()) {
					return nil, errors.New("unexpected peer")
				}
				gotHint = append([]byte(nil), hint...)
				return append([]byte(nil), pskSecret...), nil
			},
		},
	)
	if string(gotHint) != "ticket-1" || !sp1.rInfo.UsedPSK {
		t.Fatalf("resolver case 1 mismatch: hint=%q usedPSK=%v", gotHint, sp1.rInfo.UsedPSK)
	}

	sp2 := runIKHandshake(t,
		&cascade.Config{Suite: s, LocalIdentity: alice, RemoteStatic: bob.PublicKey()},
		&cascade.Config{
			Suite: s, LocalIdentity: bob, RequirePSK: false,
			PSKResolver: func(*cascade.StaticPublicKey, []byte) ([]byte, error) { return nil, nil },
		},
	)
	if sp2.rInfo.UsedPSK {
		t.Fatal("resolver case 2 expected NoPSK")
	}

	verifyResolverDummyF2(t, dummyPSKCase{suite: s, alice: alice, bob: bob, requirePSK: true, resErr: nil})
	verifyResolverDummyF2(t, dummyPSKCase{suite: s, alice: alice, bob: bob, requirePSK: false, resErr: cascade.ErrPSKNotFound})

	sentinel := errors.New("db unavailable")
	cli, _ := cascade.NewClient(&cascade.Config{Suite: s, LocalIdentity: alice, RemoteStatic: bob.PublicKey(), PSK: cliPSK})
	defer cli.Destroy()
	srv, _ := cascade.NewServer(&cascade.Config{
		Suite: s, LocalIdentity: bob,
		PSKResolver: func(*cascade.StaticPublicKey, []byte) ([]byte, error) { return nil, sentinel },
	})
	defer srv.Destroy()
	if _, err := srv.ReadFlight(mustFlight(t, cli, nil)); !errors.Is(err, sentinel) {
		t.Fatalf("resolver custom err = %v, want %v", err, sentinel)
	}
}

func TestCascadePSKResolverGuardAndXXPolicy(t *testing.T) {
	s := cascade.Default()
	alice := mustIdentity(t, s)
	bob := mustIdentity(t, s)

	cliXX, _ := cascade.NewClient(&cascade.Config{Suite: s, LocalIdentity: alice})
	defer cliXX.Destroy()
	srvReq, _ := cascade.NewServer(&cascade.Config{
		Suite: s, LocalIdentity: bob, RequirePSK: true,
		PSKResolver: func(*cascade.StaticPublicKey, []byte) ([]byte, error) { return nil, cascade.ErrPSKNotFound },
	})
	defer srvReq.Destroy()
	if _, err := srvReq.ReadFlight(mustFlight(t, cliXX, nil)); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("XX F1 on RequirePSK resolver server = %v, want ErrOpenFailed", err)
	}

	sp := runXXHandshake(t,
		&cascade.Config{Suite: s, LocalIdentity: alice},
		&cascade.Config{
			Suite: s, LocalIdentity: bob, RequirePSK: false,
			PSKResolver: func(*cascade.StaticPublicKey, []byte) ([]byte, error) {
				return nil, errors.New("must not be called in XX")
			},
		},
	)
	if sp.rInfo.UsedPSK {
		t.Fatal("XX on optional resolver server must use NoPSK")
	}

	verifyResolverConcurrentGuard(t, s, alice, bob)
}

func verifyResolverConcurrentGuard(t *testing.T, s cascade.Suite, alice, bob *cascade.Identity) {
	t.Helper()
	entered := make(chan struct{})
	release := make(chan struct{})
	cliIK, _ := cascade.NewClient(&cascade.Config{Suite: s, LocalIdentity: alice, RemoteStatic: bob.PublicKey()})
	defer cliIK.Destroy()
	f1 := mustFlight(t, cliIK, nil)

	returnedBuf := []byte("sensitive-psk-bytes-must-be-wiped")
	srvBlock, _ := cascade.NewServer(&cascade.Config{
		Suite: s, LocalIdentity: bob,
		PSKResolver: func(*cascade.StaticPublicKey, []byte) ([]byte, error) {
			close(entered)
			<-release
			return returnedBuf, nil
		},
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
	for i, b := range returnedBuf {
		if b != 0 {
			t.Fatalf("returned PSK slice byte %d = %#x not wiped", i, b)
		}
	}
}

func TestCascadeFailureAtomicityMatrix(t *testing.T) {
	s := cascade.Default()
	alice := mustIdentity(t, s)
	bob := mustIdentity(t, s)

	cli, _ := cascade.NewClient(&cascade.Config{Suite: s, LocalIdentity: alice})
	defer cli.Destroy()
	srv, _ := cascade.NewServer(&cascade.Config{Suite: s, LocalIdentity: bob})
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

	cliBad, _ := cascade.NewClient(&cascade.Config{Suite: s, LocalIdentity: alice})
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

	cliIK, _ := cascade.NewClient(&cascade.Config{Suite: s, LocalIdentity: alice, RemoteStatic: bob.PublicKey()})
	defer cliIK.Destroy()
	srvIK, _ := cascade.NewServer(&cascade.Config{Suite: s, LocalIdentity: bob})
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

	cliXX, _ := cascade.NewClient(&cascade.Config{Suite: s, LocalIdentity: alice})
	defer cliXX.Destroy()
	srvXX, _ := cascade.NewServer(&cascade.Config{Suite: s, LocalIdentity: bob})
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
	cli, _ := cascade.NewClient(&cascade.Config{Suite: s, LocalIdentity: alice})
	defer cli.Destroy()
	srv, _ := cascade.NewServer(&cascade.Config{Suite: s, LocalIdentity: bob})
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
	cli, err := cascade.NewClient(&cascade.Config{
		Suite:         s,
		LocalIdentity: alice,
		RemoteStatic:  bob.PublicKey(),
		PSKHint:       []byte("panic-hint"),
	})
	if err != nil {
		t.Fatalf("NewClient: %v", err)
	}
	defer cli.Destroy()
	f1 := mustFlight(t, cli, nil)

	srv, err := cascade.NewServer(&cascade.Config{
		Suite:         s,
		LocalIdentity: bob,
		PSKResolver: func(*cascade.StaticPublicKey, []byte) ([]byte, error) {
			panic("simulated resolver panic")
		},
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
	cliXX, _ := cascade.NewClient(&cascade.Config{Suite: s, LocalIdentity: alice})
	defer cliXX.Destroy()
	srvXX, _ := cascade.NewServer(&cascade.Config{Suite: s, LocalIdentity: bob})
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
	cliIK, _ := cascade.NewClient(&cascade.Config{Suite: s, LocalIdentity: alice, RemoteStatic: bob.PublicKey()})
	defer cliIK.Destroy()
	srvIK, _ := cascade.NewServer(&cascade.Config{Suite: s, LocalIdentity: bob})
	defer srvIK.Destroy()
	mustRead(t, srvIK, mustFlight(t, cliIK, nil), "")

	copy(aliasBuf, "ik-f2-payload")
	if _, err := srvIK.WriteFlight(aliasBuf[:0], aliasBuf[:13]); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("aliased IK F2 WriteFlight = %v, want ErrInvalidInput", err)
	}
	mustRead(t, cliIK, mustFlight(t, srvIK, []byte("ik-f2-payload")), "ik-f2-payload")
	_ = finishPair(t, cliIK, srvIK)
}
