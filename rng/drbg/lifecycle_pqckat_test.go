//go:build pqckat

package drbg

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"sync"
	"testing"

	"gosuda.org/pqc"
)

func TestEntropyFailureAndReseedInterval(t *testing.T) {
	for _, tc := range profiles() {
		t.Run(tc.name, func(t *testing.T) {
			p := tc.profile
			cause := errors.New("entropy device failed")
			var partial []byte
			var fail bool
			read := entropySource{read: func(dst []byte) error {
				if fail {
					dst[0] = 0x39
					partial = dst
					return cause
				}
				for i := range dst {
					dst[i] = byte(i + 1)
				}
				return nil
			}}
			if fips140.Enforced() {
				fail = true
				if g, err := newGenerator(p, read); !errors.Is(err, pqc.ErrPolicyViolation) || g != nil || partial != nil {
					t.Fatalf("strict policy: generator=%p err=%v, entropy requested=%t", g, err, partial != nil)
				}
				return
			}
			checkFail := func(err error) {
				t.Helper()
				if !errors.Is(err, pqc.ErrEntropyUnavailable) || !errors.Is(err, cause) {
					t.Fatalf("entropy error causes missing: %v", err)
				}
				if len(partial) == 0 || !bytes.Equal(partial, make([]byte, len(partial))) {
					t.Fatal("partial entropy not erased")
				}
				partial = nil
			}

			fail = true
			if g, err := newGenerator(p, read); g != nil {
				t.Fatalf("entropy failure produced a generator: %v", err)
			} else {
				checkFail(err)
			}
			fail = false
			g := katNew(t, p, read)
			control := katNew(t, p, read)
			fail = true
			checkFail(g.Reseed())
			if a, b := katOutput(t, g), katOutput(t, control); a != b {
				t.Fatal("failed explicit reseed changed subsequent output")
			}

			g.state.counter = reseedInterval - 1
			control.state.counter = reseedInterval - 1
			for _, generator := range []*Generator{g, control} {
				if err := generator.GenerateRandom(nil); err != nil {
					t.Fatalf("zero-length request before automatic reseed: %v", err)
				}
			}
			if a, b := katOutput(t, g), katOutput(t, control); a != b {
				t.Fatal("last request before automatic reseed diverged")
			}
			var got [19]byte
			for i := range got {
				got[i] = 0xa5
			}
			want := got
			// Oversize validation must not consume entropy, even at the limit.
			if err := g.GenerateRandom(make([]byte, maxRequestSize+1)); !errors.Is(err, pqc.ErrMessageTooLarge) || partial != nil {
				t.Fatalf("oversize request at reseed boundary: %v", err)
			}
			for range 2 {
				checkFail(g.GenerateRandom(got[:]))
				if got != want {
					t.Fatal("failed automatic reseed changed output")
				}
			}
			fail = false
			if err := control.Reseed(); err != nil {
				t.Fatal(err)
			}
			for range 2 {
				if a, b := katOutput(t, g), katOutput(t, control); a != b {
					t.Fatal("automatic reseed recovery diverged from an explicit reseed")
				}
			}
		})
	}
}

func TestConcurrentGenerateSequence(t *testing.T) {
	if fips140.Enforced() {
		t.Skip("local DRBG is denied by strict FIPS policy")
	}
	for _, tc := range profiles() {
		t.Run(tc.name, func(t *testing.T) {
			const calls = 24
			source := entropySource{read: fixedEntropy}
			sequential := katNew(t, tc.profile, source)
			want := make(map[[19]byte]int)
			for range calls {
				want[katOutput(t, sequential)]++
			}

			concurrent := katNew(t, tc.profile, source)
			handle := *concurrent
			start := make(chan struct{})
			var wg sync.WaitGroup
			var got [calls][19]byte
			for i := range got {
				g := concurrent
				if i%2 == 1 {
					g = &handle
				}
				wg.Go(func() {
					<-start
					if err := g.GenerateRandom(got[i][:]); err != nil {
						t.Error(err)
					}
				})
			}
			close(start)
			wg.Wait()
			for _, output := range got {
				if want[output] == 0 {
					t.Fatal("concurrent output sequence cannot be serialized")
				}
				want[output]--
			}
		})
	}
}

func TestDestroyWithInFlightReseed(t *testing.T) {
	if fips140.Enforced() {
		t.Skip("local DRBG is denied by strict FIPS policy")
	}
	for _, tc := range profiles() {
		t.Run(tc.name, func(t *testing.T) {
			entered := make(chan struct{})
			resume := make(chan struct{})
			calls := 0
			g := katNew(t, tc.profile, entropySource{read: func(dst []byte) error {
				calls++
				if calls == 2 {
					close(entered)
					<-resume
				}
				return fixedEntropy(dst)
			}})
			g.state.counter = reseedInterval + 1
			control := katNew(t, tc.profile, entropySource{read: fixedEntropy})
			if err := control.Reseed(); err != nil {
				t.Fatal(err)
			}
			want := katOutput(t, control)

			var wg sync.WaitGroup
			generated := make(chan struct{})
			wg.Go(func() {
				defer close(generated)
				var got [19]byte
				if err := g.GenerateRandom(got[:]); err != nil || got != want {
					t.Errorf("in-flight generation diverged from serial reseed then generate: %v", err)
				}
			})
			select {
			case <-entered:
			case <-generated:
				t.Fatal("generation finished without attempting a reseed")
			}
			done := make(chan struct{}, 2)
			started := make(chan struct{}, 2)
			for range 2 {
				wg.Go(func() {
					started <- struct{}{}
					g.Destroy()
					done <- struct{}{}
					checkDestroyed(t, g)
				})
			}
			<-started
			<-started
			select {
			case <-done:
				t.Error("Destroy returned with an in-flight reseed")
			default:
			}
			close(resume)
			wg.Wait()
		})
	}
}

func fixedEntropy(dst []byte) error {
	for i := range dst {
		dst[i] = byte(i + 1)
	}
	return nil
}

func katNew(t *testing.T, p Profile, source entropySource) *Generator {
	t.Helper()
	g, err := newGenerator(p, source)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(g.Destroy)
	return g
}

func katOutput(t *testing.T, g *Generator) [19]byte {
	t.Helper()
	var dst [19]byte
	if err := g.GenerateRandom(dst[:]); err != nil {
		t.Fatal(err)
	}
	return dst
}
