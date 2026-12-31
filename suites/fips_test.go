package suites_test

import (
	"crypto/fips140"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/cascade"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/suites"
)

func TestFIPS140OnlyContract(t *testing.T) {
	if !fips140.Enforced() {
		t.Skip("requires GODEBUG=fips140=only")
	}
	const cascadeID = pqc.SuiteCascadeDecaf448MLKEM1024AES256GCM
	const authboxID = pqc.SuiteAuthBoxMLDSA87Ed448P521MLKEM1024
	var listedCascade cascade.Suite
	var listedAuthBox authbox.Suite
	entries := suites.All()
	for _, entry := range entries {
		if entry.SuiteID == cascadeID {
			listedCascade = entry.Cascade
		} else if entry.SuiteID == authboxID {
			listedAuthBox = entry.AuthBox
		}
	}
	reg := registry.NewDefault()
	if err := reg.Add(entries...); err != nil {
		t.Fatal(err)
	}
	registeredCascade, ok := reg.LookupCascade(cascadeID)
	if !ok {
		t.Fatalf("cascade suite %#04x missing from registry", cascadeID)
	}
	registeredAuthBox, ok := reg.LookupAuthBox(authboxID)
	if !ok {
		t.Fatalf("authbox suite %#04x missing from registry", authboxID)
	}
	for _, tc := range []struct {
		name    string
		cascade cascade.Suite
		authbox authbox.Suite
	}{
		{"presets", suites.CascadeHybridAES(), suites.AuthBoxHybridFIPS()},
		{"All", listedCascade, listedAuthBox},
		{"registry", registeredCascade, registeredAuthBox},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if got := tc.cascade.ID(); got != cascadeID {
				t.Fatalf("cascade suite: got %#04x, want %#04x", got, cascadeID)
			}
			if got := tc.authbox.ID(); got != authboxID {
				t.Fatalf("authbox suite: got %#04x, want %#04x", got, authboxID)
			}

			id := mustCascadeIdentity(t, tc.cascade)
			cfg := &cascade.Config{Suite: tc.cascade, LocalIdentity: id}
			if _, err := cascade.NewClient(cfg); !errors.Is(err, pqc.ErrUnsupportedSuite) {
				t.Fatalf("NewClient: got %v, want ErrUnsupportedSuite", err)
			}
			if _, err := cascade.NewServer(cfg); !errors.Is(err, pqc.ErrUnsupportedSuite) {
				t.Fatalf("NewServer: got %v, want ErrUnsupportedSuite", err)
			}

			sender, err := tc.authbox.GenerateSigningKey()
			if err != nil {
				t.Fatal(err)
			}
			defer sender.Destroy()
			recip, err := tc.authbox.GenerateRecipientKey()
			if err != nil {
				t.Fatal(err)
			}
			defer recip.Destroy()
			if _, err := sender.SealTo(recip.PublicKey(), []byte("plaintext"), nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
				t.Fatalf("SealTo: got %v, want ErrUnsupportedSuite", err)
			}
			if _, err := recip.OpenFrom(sender.VerifyKey(), []byte{0xff, 0xff}, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
				t.Fatalf("OpenFrom: got %v, want ErrUnsupportedSuite", err)
			}
		})
	}
}
