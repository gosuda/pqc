package drbg

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"sync"
	"testing"

	"gosuda.org/pqc"
)

type profileCase struct {
	name     string
	profile  Profile
	strength int
	kind     string
	alg      string
}

func profiles() [12]profileCase {
	return [...]profileCase{
		{"HashSHA256", HashSHA256, 256, "Hash", "SHA-256"},
		{"HashSHA384", HashSHA384, 256, "Hash", "SHA-384"},
		{"HashSHA512", HashSHA512, 256, "Hash", "SHA-512"},
		{"HMACSHA256", HMACSHA256, 256, "HMAC", "SHA-256"},
		{"HMACSHA384", HMACSHA384, 256, "HMAC", "SHA-384"},
		{"HMACSHA512", HMACSHA512, 256, "HMAC", "SHA-512"},
		{"CTRAES128", CTRAES128, 128, "CTR", "AES-128 use df"},
		{"CTRAES192", CTRAES192, 192, "CTR", "AES-192 use df"},
		{"CTRAES256", CTRAES256, 256, "CTR", "AES-256 use df"},
		{"CTRAES128NoDF", CTRAES128NoDF, 128, "CTR", "AES-128 no df"},
		{"CTRAES192NoDF", CTRAES192NoDF, 192, "CTR", "AES-192 no df"},
		{"CTRAES256NoDF", CTRAES256NoDF, 256, "CTR", "AES-256 no df"},
	}
}

func TestGeneratorLimits(t *testing.T) {
	for _, tc := range profiles() {
		t.Run(tc.name, func(t *testing.T) {
			p := tc.profile
			if p.SecurityStrength() != tc.strength || p.MaxRequestSize() != 65536 || p.ReseedInterval() != 1<<48 {
				t.Fatalf("profile limits: strength=%d, max request=%d, reseed interval=%d", p.SecurityStrength(), p.MaxRequestSize(), p.ReseedInterval())
			}
			checkProfileRequests(t, p)
		})
	}
}

func checkProfileRequests(t *testing.T, p Profile) {
	t.Helper()
	g, err := New(p)
	if fips140.Enforced() {
		if !errors.Is(err, pqc.ErrPolicyViolation) || g != nil {
			t.Fatalf("strict policy: got (%p, %v)", g, err)
		}
		return
	}
	if err != nil {
		t.Fatal(err)
	}
	defer g.Destroy()
	checkLiveSupport(t, g)
	checkRequestSize(t, g)
	if err := g.Reseed(); err != nil {
		t.Fatal(err)
	}
	var buf [17]byte
	if err := g.GenerateRandom(buf[:]); err != nil {
		t.Fatal(err)
	}
}

func checkLiveSupport(t *testing.T, g *Generator) {
	t.Helper()
	for _, op := range []pqc.Operation{pqc.OpGenerateRandom, pqc.OpReseed} {
		if got := g.Support(op); !got.Allowed || got.Backend != pqc.BackendMixed || got.Reason != nil {
			t.Fatalf("Support(%d) = %+v", op, got)
		}
	}
}

func checkRequestSize(t *testing.T, g *Generator) {
	t.Helper()
	buf := make([]byte, 65537)
	for _, n := range []int{65535, 65536} {
		if err := g.GenerateRandom(buf[:n]); err != nil {
			t.Fatalf("GenerateRandom at %d bytes: %v", n, err)
		}
	}
	want := bytes.Clone(buf)
	if err := g.GenerateRandom(buf); !errors.Is(err, pqc.ErrMessageTooLarge) || !bytes.Equal(buf, want) {
		t.Fatalf("oversize request: err=%v, changed output=%t", err, !bytes.Equal(buf, want))
	}
}

func TestNewCTRStrictPolicy(t *testing.T) {
	if !fips140.Enforced() {
		t.Skip("strict FIPS policy not enabled")
	}
	for _, bits := range []int{128, 192, 256} {
		g, err := NewCTR(bits)
		if !errors.Is(err, pqc.ErrPolicyViolation) || g != nil {
			t.Errorf("NewCTR(%d) under strict policy: (%p, %v)", bits, g, err)
		}
	}
}

func TestInvalidProfiles(t *testing.T) {
	for _, p := range []Profile{0, 13, 255} {
		if _, err := New(p); !errors.Is(err, pqc.ErrInvalidInput) {
			t.Errorf("New(%d): %v", p, err)
		}
	}
	for _, bits := range []int{0, 16, 127, 129, 191, 193, 255, 257} {
		if _, err := NewCTR(bits); !errors.Is(err, pqc.ErrInvalidInput) {
			t.Errorf("NewCTR(%d): %v", bits, err)
		}
	}
}

func TestDestroy(t *testing.T) {
	if fips140.Enforced() {
		t.Skip("local DRBG is denied by strict FIPS policy")
	}
	for _, tc := range profiles() {
		t.Run(tc.name, func(t *testing.T) {
			g, err := New(tc.profile)
			if err != nil {
				t.Fatal(err)
			}
			other := *g
			g.Destroy()
			other.Destroy()
			checkDestroyed(t, &other)
			if g.state.v != [maxHashSeed]byte{} || g.state.c != [maxHashSeed]byte{} {
				t.Fatal("Destroy returned without erasing secret state")
			}
		})
	}
}

func TestConcurrentDestroy(t *testing.T) {
	if fips140.Enforced() {
		t.Skip("local DRBG is denied by strict FIPS policy")
	}
	for _, tc := range profiles() {
		t.Run(tc.name, func(t *testing.T) {
			g, err := New(tc.profile)
			if err != nil {
				t.Fatal(err)
			}
			start := make(chan struct{})
			var wg sync.WaitGroup
			destroy := func() {
				<-start
				g.Destroy()
				checkDestroyed(t, g)
			}
			use := func() {
				<-start
				var got [17]byte
				if err := g.Reseed(); err != nil && !errors.Is(err, pqc.ErrKeyDestroyed) {
					t.Errorf("racing reseed: %v", err)
				}
				if err := g.GenerateRandom(got[:]); err != nil && !errors.Is(err, pqc.ErrKeyDestroyed) {
					t.Errorf("racing generation: %v", err)
				}
			}
			wg.Go(destroy)
			wg.Go(destroy)
			wg.Go(use)
			wg.Go(use)
			close(start)
			wg.Wait()
		})
	}
}

func checkDestroyed(t *testing.T, g *Generator) {
	t.Helper()
	got := [3]byte{1, 2, 3}
	if err := g.GenerateRandom(got[:]); !errors.Is(err, pqc.ErrKeyDestroyed) || got != [3]byte{1, 2, 3} {
		t.Errorf("generate after destroy: %v, output %x", err, got)
	}
	if err := g.Reseed(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Errorf("reseed after destroy: %v", err)
	}
	for _, op := range []pqc.Operation{pqc.OpGenerateRandom, pqc.OpReseed} {
		if got := g.Support(op); got.Allowed || !errors.Is(got.Reason, pqc.ErrKeyDestroyed) {
			t.Errorf("Support(%d) after destroy: %+v", op, got)
		}
	}
}
