// Compiled by check_cryptoverif_traces.py into the existing suite replay tests.
package suites_test

import "testing"

func TestCVHandshakeTrace(t *testing.T) {
	r := wireRegistry(t)
	for _, f := range decodeWireFixture[[]wireCascadeFixture](t, wireCascadeFile) {
		switch f.Spec.ID {
		case 0x21, 0x22, 0x26:
			s, ok := r.LookupCascade(f.Spec.ID)
			if !ok {
				t.Fatalf("missing two-stage ML-KEM suite %02x", f.Spec.ID)
			}
			f.Spec = wireSpec(t, f.Spec, f.Spec.ID)
			wireCascadeSessions(t, s, f.wireFixture, &f)
		}
	}
}
