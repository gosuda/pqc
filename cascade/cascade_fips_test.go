package cascade_test

import (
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
	for _, s := range []cascade.Suite{cascade.FIPS(), testCPaceAESGCMSuite(t)} {
		t.Run(s.Name(), func(t *testing.T) {
			verifyFIPSOnlyCascadeRejection(t, s)
		})
	}

	t.Run("default", func(t *testing.T) {
		s := cascade.Default()
		alice, bob := mustIdentity(t, s), mustIdentity(t, s)
		t.Run("header-mask-without-psk", func(t *testing.T) {
			sp := runXXHandshake(t,
				&cascade.Config{Suite: s, LocalIdentity: alice, HeaderMask: true},
				&cascade.Config{Suite: s, LocalIdentity: bob, HeaderMask: true},
			)
			if sp.iInfo.UsedPSK || sp.rInfo.UsedPSK {
				t.Fatal("unexpected PSK use in the default handshake")
			}
			verifyDatagramAndConfirmation(t, sp, true)
		})
		t.Run("psk-minimum", func(t *testing.T) {
			secret := make([]byte, 32)
			if _, err := cascade.NewPSK(secret[:31]); !errors.Is(err, pqc.ErrInvalidKey) {
				t.Fatalf("NewPSK with 31 bytes = %v, want ErrInvalidKey", err)
			}
			psk := mustPSK(t, secret)
			sp := runIKHandshake(t,
				&cascade.Config{Suite: s, LocalIdentity: alice, RemoteStatic: bob.PublicKey(), PSK: psk},
				&cascade.Config{
					Suite: s, LocalIdentity: bob, RequirePSK: true,
					PSKResolver: func(*cascade.StaticPublicKey, []byte) ([]byte, error) {
						return append([]byte(nil), secret...), nil
					},
				},
			)
			if !sp.iInfo.UsedPSK || !sp.rInfo.UsedPSK {
				t.Fatal("32-byte PSK was not used by both peers")
			}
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
						suite: s, alice: alice, bob: bob, resolvedSize: tc.size, resErr: tc.err,
					})
				})
			}
		})
	})
}

func verifyFIPSOnlyCascadeRejection(t *testing.T, s cascade.Suite) {
	t.Helper()
	id := mustIdentity(t, s)
	deadID := mustIdentity(t, s)
	deadID.Destroy()
	psk := mustPSK(t, make([]byte, 32))
	deadPSK := mustPSK(t, make([]byte, 32))
	deadPSK.Destroy()
	resolver := func(*cascade.StaticPublicKey, []byte) ([]byte, error) {
		t.Fatal("constructor invoked the PSK resolver")
		return nil, nil
	}
	for _, ctor := range []struct {
		name string
		new  func(*cascade.Config) (*cascade.Handshake, error)
	}{
		{"NewClient", cascade.NewClient},
		{"NewServer", cascade.NewServer},
	} {
		t.Run(ctor.name, func(t *testing.T) {
			for _, tc := range []struct {
				name string
				cfg  cascade.Config
				want error
			}{
				{"valid", cascade.Config{LocalIdentity: id, PSK: psk}, pqc.ErrUnsupportedSuite},
				{"long-context", cascade.Config{LocalIdentity: id, Context: make([]byte, 256)}, pqc.ErrUnsupportedSuite},
				{"long-hint", cascade.Config{LocalIdentity: id, PSKHint: make([]byte, 1025)}, pqc.ErrUnsupportedSuite},
				{"destroyed-identity", cascade.Config{LocalIdentity: deadID}, pqc.ErrKeyDestroyed},
				{"destroyed-psk", cascade.Config{LocalIdentity: id, PSK: deadPSK}, pqc.ErrKeyDestroyed},
				{"invalid-psk", cascade.Config{LocalIdentity: id, PSK: new(cascade.PSK)}, pqc.ErrInvalidKey},
				{"psk-conflict", cascade.Config{LocalIdentity: id, PSK: psk, PSKResolver: resolver}, pqc.ErrInvalidInput},
			} {
				t.Run(tc.name, func(t *testing.T) {
					tc.cfg.Suite = s
					hs, err := ctor.new(&tc.cfg)
					if hs != nil || !errors.Is(err, tc.want) {
						if hs != nil {
							hs.Destroy()
						}
						t.Fatalf("%s returned handshake=%t, err=%v, want nil, %v", ctor.name, hs != nil, err, tc.want)
					}
				})
			}
		})
	}
}
