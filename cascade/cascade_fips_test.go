package cascade_test

import (
	"context"
	"crypto/fips140"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
)

func TestFIPS140OnlyContract(t *testing.T) {
	if !fips140.Enforced() {
		t.Skip("requires GODEBUG=fips140=only")
	}
	for _, s := range []cascade.Suite{cascade.NIST(), testCPaceAESGCMSuite(t)} {
		t.Run(s.Name(), func(t *testing.T) {
			verifyFIPSOnlyCascadeRejection(t, s)
		})
	}

	t.Run("default", func(t *testing.T) {
		s := cascade.Default()
		alice, bob := mustIdentity(t, s), mustIdentity(t, s)
		t.Run("header-mask-without-psk", func(t *testing.T) {
			sp := runXXHandshake(t,
				cascade.ClientConfig{Identity: alice, Peer: cascade.AnyPeer(), Datagram: cascade.DatagramConfig{HeaderMask: true}},
				cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer(), Datagram: cascade.DatagramConfig{HeaderMask: true}},
			)
			if sp.iInfo.UsedPSK || sp.rInfo.UsedPSK {
				t.Fatal("unexpected PSK use in the default handshake")
			}
			verifyDatagramAndConfirmation(t, sp, true)
		})
		t.Run("psk-minimum", func(t *testing.T) {
			secret := make([]byte, 32)
			if _, err := cascade.ImportPSK(secret[:31]); !errors.Is(err, pqc.ErrInvalidKey) {
				t.Fatalf("ImportPSK with 31 bytes = %v, want ErrInvalidKey", err)
			}
			psk := mustPSK(t, secret)
			sp := runIKHandshake(t,
				cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey()), Auth: cascade.SharedPSK(psk)},
				cascade.ServerConfig{
					Identity: bob, Peer: cascade.AnyPeer(),
					Auth: cascade.RequireResolvedPSK(resolverFunc(func(context.Context, *cascade.StaticPublicKey, []byte) (*cascade.PSK, error) {
						return psk, nil
					})),
				},
			)
			if !sp.iInfo.UsedPSK || !sp.rInfo.UsedPSK {
				t.Fatal("32-byte PSK was not used by both peers")
			}
		})
		t.Run("password-minimum", func(t *testing.T) {
			verifyFIPSOnlyPassword(t, alice, bob)
		})
		t.Run("unusable-resolver-results", func(t *testing.T) {
			for _, tc := range []struct {
				name string
				size int
				err  error
			}{
				{name: "under-hkdf-minimum", size: 13},
				{name: "under-cascade-minimum", size: 31},
				{name: "not-found", err: cascade.ErrPSKNotFound},
			} {
				t.Run(tc.name, func(t *testing.T) {
					verifyResolverDummyF2(t, dummyPSKCase{
						alice: alice, bob: bob, resolvedSize: tc.size, resErr: tc.err,
					})
				})
			}
		})
	})
}

func verifyFIPSOnlyPassword(t *testing.T, alice, bob *cascade.Identity) {
	t.Helper()
	if p, err := cascade.NewPassword(make([]byte, 31)); p != nil || !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("short strict password = (%t, %v)", p != nil, err)
	}
	p, err := cascade.NewPassword(make([]byte, 32))
	if err != nil {
		t.Fatal(err)
	}
	defer p.Destroy()
	auth := cascade.PasswordAuth(p)
	sp := runXXHandshake(t,
		cascade.ClientConfig{Identity: alice, Peer: cascade.AnyPeer(), Auth: auth},
		cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer(), Auth: auth},
	)
	if !sp.iInfo.UsedPSK || !sp.rInfo.UsedPSK {
		t.Fatal("strict CPace session did not use the 32-byte password")
	}
}

func verifyFIPSOnlyCascadeRejection(t *testing.T, s cascade.Suite) {
	t.Helper()
	id := mustIdentity(t, s)
	psk := mustPSK(t, make([]byte, 32))
	testFIPSOnlyIdentityRejection(t, s, id, psk)
	testFIPSOnlyRoleRejection(t, id, psk)
	if support := s.Support(pqc.OpHandshake); support.Allowed || !errors.Is(support.Reason, pqc.ErrUnsupportedSuite) {
		t.Fatalf("handshake support = %+v", support)
	}
}

func testFIPSOnlyIdentityRejection(t *testing.T, s cascade.Suite, id *cascade.Identity, key *cascade.PSK) {
	t.Helper()
	deadID := mustIdentity(t, s)
	deadID.Destroy()
	deadKey := mustPSK(t, make([]byte, 32))
	deadKey.Destroy()
	for _, tc := range []struct {
		name string
		id   *cascade.Identity
		key  *cascade.PSK
		ctx  []byte
		want error
	}{
		{"valid", id, key, nil, pqc.ErrUnsupportedSuite},
		{"long-context", id, key, make([]byte, 256), pqc.ErrUnsupportedSuite},
		{"destroyed-identity", deadID, key, nil, pqc.ErrKeyDestroyed},
		{"destroyed-psk", id, deadKey, nil, pqc.ErrKeyDestroyed},
		{"invalid-psk", id, new(cascade.PSK), nil, pqc.ErrInvalidKey},
	} {
		t.Run(tc.name, func(t *testing.T) {
			auth := cascade.SharedPSK(tc.key)
			client := cascade.ClientConfig{Identity: tc.id, Peer: cascade.AnyPeer(), Auth: auth, Context: tc.ctx}
			server := cascade.ServerConfig{Identity: tc.id, Peer: cascade.AnyPeer(), Auth: auth, Context: tc.ctx}
			hs, err := cascade.NewClient(client)
			assertConstructorError(t, hs, err, tc.want)
			hs, err = cascade.NewServer(server)
			assertConstructorError(t, hs, err, tc.want)
		})
	}
}

func testFIPSOnlyRoleRejection(t *testing.T, id *cascade.Identity, psk *cascade.PSK) {
	t.Helper()
	hs, err := cascade.NewClient(cascade.ClientConfig{
		Identity: id, Peer: cascade.PinnedPeer(id.PublicKey()), Auth: cascade.ResumeWith(psk, make([]byte, 1025)),
	})
	assertConstructorError(t, hs, err, pqc.ErrUnsupportedSuite)
	hs, err = cascade.NewServer(cascade.ServerConfig{
		Identity: id, Peer: cascade.AnyPeer(), Auth: cascade.RequireResolvedPSK(nil),
	})
	assertConstructorError(t, hs, err, pqc.ErrInvalidInput)
	resolver := resolverFunc(func(context.Context, *cascade.StaticPublicKey, []byte) (*cascade.PSK, error) {
		t.Fatal("constructor invoked the PSK resolver")
		return nil, nil
	})
	hs, err = cascade.NewServer(cascade.ServerConfig{
		Identity: id, Peer: cascade.AnyPeer(), Auth: cascade.RequireResolvedPSK(resolver),
	})
	assertConstructorError(t, hs, err, pqc.ErrUnsupportedSuite)
}
