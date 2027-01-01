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
			checkEntropyFailure(t, tc.profile)
		})
	}
}

type failedEntropy struct {
	cause   error
	fail    bool
	partial []byte
}

func (f *failedEntropy) read(dst []byte) error {
	if f.fail {
		dst[0] = 0x39
		f.partial = dst
		return f.cause
	}
	return fixedEntropy(dst)
}

func (f *failedEntropy) check(t *testing.T, err error) {
	t.Helper()
	if !errors.Is(err, pqc.ErrEntropyUnavailable) || !errors.Is(err, f.cause) {
		t.Fatalf("entropy error causes missing: %v", err)
	}
	if len(f.partial) == 0 || !bytes.Equal(f.partial, make([]byte, len(f.partial))) {
		t.Fatal("partial entropy not erased")
	}
	f.partial = nil
}

func checkEntropyFailure(t *testing.T, p Profile) {
	t.Helper()
	fault := &failedEntropy{cause: errors.New("entropy device failed"), fail: true}
	source := testEntropy{read: fault.read}
	g, err := newGenerator(p, source)
	if fips140.Enforced() {
		if !errors.Is(err, pqc.ErrPolicyViolation) || g != nil || fault.partial != nil {
			t.Fatalf("strict policy: generator=%p err=%v, entropy requested=%t", g, err, fault.partial != nil)
		}
		return
	}
	if g != nil {
		t.Fatalf("entropy failure produced a generator: %v", err)
	}
	fault.check(t, err)

	fault.fail = false
	g = katNew(t, p, source)
	control := katNew(t, p, source)
	fault.fail = true
	fault.check(t, g.Reseed())
	if a, b := katOutput(t, g), katOutput(t, control); a != b {
		t.Fatal("failed explicit reseed changed subsequent output")
	}
	checkReseedBoundary(t, g, control, fault)
}

func checkReseedBoundary(t *testing.T, g, control *Generator, fault *failedEntropy) {
	t.Helper()
	for _, generator := range []*Generator{g, control} {
		generator.state.counter = reseedInterval - 1
		if err := generator.GenerateRandom(nil); err != nil {
			t.Fatalf("zero-length request before automatic reseed: %v", err)
		}
	}
	if a, b := katOutput(t, g), katOutput(t, control); a != b {
		t.Fatal("last request before automatic reseed diverged")
	}
	checkAutoReseedFailure(t, g, fault)
	fault.fail = false
	if err := control.Reseed(); err != nil {
		t.Fatal(err)
	}
	for range 2 {
		if a, b := katOutput(t, g), katOutput(t, control); a != b {
			t.Fatal("automatic reseed recovery diverged from an explicit reseed")
		}
	}
}

func checkAutoReseedFailure(t *testing.T, g *Generator, fault *failedEntropy) {
	t.Helper()
	// Oversize validation must not consume entropy, even at the limit.
	if err := g.GenerateRandom(make([]byte, maxRequestSize+1)); !errors.Is(err, pqc.ErrMessageTooLarge) || fault.partial != nil {
		t.Fatalf("oversize request at reseed boundary: %v", err)
	}
	var got [19]byte
	for i := range got {
		got[i] = 0xa5
	}
	want := got
	for range 2 {
		fault.check(t, g.GenerateRandom(got[:]))
		if got != want {
			t.Fatal("failed automatic reseed changed output")
		}
	}
}

func TestConcurrentGenerateSequence(t *testing.T) {
	if fips140.Enforced() {
		t.Skip("local DRBG is denied by strict FIPS policy")
	}
	for _, tc := range profiles() {
		t.Run(tc.name, func(t *testing.T) {
			const calls = 24
			source := testEntropy{read: fixedEntropy}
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
			generate := func(g *Generator, outputs [][19]byte) {
				<-start
				for i := range outputs {
					if err := g.GenerateRandom(outputs[i][:]); err != nil {
						t.Error(err)
					}
				}
			}
			wg.Go(func() { generate(concurrent, got[:calls/2]) })
			wg.Go(func() { generate(&handle, got[calls/2:]) })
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
			g := katNew(t, tc.profile, testEntropy{read: func(dst []byte) error {
				calls++
				if calls == 2 {
					close(entered)
					<-resume
				}
				return fixedEntropy(dst)
			}})
			g.state.counter = reseedInterval + 1
			control := katNew(t, tc.profile, testEntropy{read: fixedEntropy})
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
			destroy := func() {
				started <- struct{}{}
				g.Destroy()
				done <- struct{}{}
				checkDestroyed(t, g)
			}
			wg.Go(destroy)
			wg.Go(destroy)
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

// testEntropy is compiled only in the tagged test binary.
type testEntropy struct{ read func([]byte) error }

func (e testEntropy) fill(dst []byte) error { return e.read(dst) }
