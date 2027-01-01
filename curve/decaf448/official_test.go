package decaf448

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"testing"

	"gosuda.org/pqc"
	internaled448 "gosuda.org/pqc/internal/ed448"
)

func readOfficialDecafVectors[T any](t *testing.T, name string, count int) []T {
	t.Helper()
	raw, err := os.ReadFile("testdata/" + name + ".json")
	if err != nil {
		t.Fatal(err)
	}
	var vectors []T
	if err := json.Unmarshal(raw, &vectors); err != nil {
		t.Fatal(err)
	}
	if len(vectors) != count {
		t.Fatalf("%s has %d cases, want %d", name, len(vectors), count)
	}
	return vectors
}

func TestOfficialRFC9496InvalidEncodings(t *testing.T) {
	type vector struct{ Class, Input string }
	for i, tc := range readOfficialDecafVectors[vector](t, "rfc9496-invalid", 21) {
		t.Run(fmt.Sprintf("%s/%d", tc.Class, i+1), func(t *testing.T) {
			raw := [ElementSize]byte(mustHex(t, tc.Input))
			var point internaled448.ProjPoint
			if decodePoint(&point, &raw, 0) != 0 {
				t.Fatal("RFC 9496 decoder accepted an invalid encoding")
			}
			if _, err := NewBasePoint(raw[:]); !errors.Is(err, pqc.ErrInvalidKey) {
				t.Fatalf("NewBasePoint error = %v, want ErrInvalidKey", err)
			}
			if _, err := NewDynamicPoint(raw[:]); !errors.Is(err, pqc.ErrInvalidKey) {
				t.Fatalf("NewDynamicPoint error = %v, want ErrInvalidKey", err)
			}
		})
	}
	t.Log("RFC 9496 Appendix B.2: 21 cases")
}

func checkUniformElement(t *testing.T, input, output string) {
	t.Helper()
	in := [WideSeedLen]byte(mustHex(t, input))
	var point internaled448.ProjPoint
	var got [ElementSize]byte
	hashToGroup(&point, &in)
	encodePoint(&got, &point)
	if want := [ElementSize]byte(mustHex(t, output)); got != want {
		t.Fatalf("encoded element = %x, want %x", got, want)
	}
}

func TestOfficialRFC9496ElementDerivation(t *testing.T) {
	type vector struct{ Input, Output string }
	for i, tc := range readOfficialDecafVectors[vector](t, "rfc9496-uniform", 7) {
		t.Run(fmt.Sprint(i+1), func(t *testing.T) { checkUniformElement(t, tc.Input, tc.Output) })
	}
	t.Log("RFC 9496 Appendix B.3: 7 cases")
}

type cpaceVector struct {
	Edition, PRS, CI, SID, G, Hash, ScalarA, ScalarB, ShareA, ShareB, K string
}

func cpaceScalar(t *testing.T, hexScalar string) *Scalar {
	t.Helper()
	// Zero-extend the published little-endian scalar before reduction.
	var wide [WideSeedLen]byte
	copy(wide[:], mustHex(t, hexScalar))
	s, err := NewScalarFromUniformBytes(wide[:])
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(s.Destroy)
	return s
}

func checkCPaceShare(t *testing.T, g Generator, scalar *Scalar, want [ElementSize]byte) DynamicPoint {
	t.Helper()
	p, err := g.ScalarMult(scalar)
	if err != nil || p.Bytes() != want {
		t.Fatalf("generator multiplication = (%x, %v), want %x", p.Bytes(), err, want)
	}
	peer, err := NewDynamicPoint(want[:])
	if err != nil || peer.Bytes() != want {
		t.Fatalf("peer decode = (%x, %v), want %x", peer.Bytes(), err, want)
	}
	return peer
}

func checkCPaceSharedPoint(t *testing.T, peer DynamicPoint, scalar *Scalar, want [ElementSize]byte) {
	t.Helper()
	if got, err := peer.ScalarMult(scalar); err != nil || got != want {
		t.Fatalf("shared point = (%x, %v), want %x", got, err, want)
	}
}

func checkOfficialCPaceExchange(t *testing.T, tc cpaceVector) {
	t.Helper()
	checkUniformElement(t, tc.Hash, tc.G)
	g, err := DeriveGenerator(mustHex(t, tc.PRS), mustHex(t, tc.CI), mustHex(t, tc.SID))
	if err != nil {
		t.Fatal(err)
	}
	one := scalarFromSmall(t, 1)
	defer one.Destroy()
	checkCPaceShare(t, g, one, [ElementSize]byte(mustHex(t, tc.G)))
	a, b := cpaceScalar(t, tc.ScalarA), cpaceScalar(t, tc.ScalarB)
	ya := checkCPaceShare(t, g, a, [ElementSize]byte(mustHex(t, tc.ShareA)))
	yb := checkCPaceShare(t, g, b, [ElementSize]byte(mustHex(t, tc.ShareB)))
	want := [ElementSize]byte(mustHex(t, tc.K))
	checkCPaceSharedPoint(t, ya, b, want)
	checkCPaceSharedPoint(t, yb, a, want)
}

// Appendix B.4.10 and B.4.11 are byte-identical in drafts 18 and 21.
func checkOfficialCPaceScalarCases(t *testing.T) {
	t.Helper()
	s := cpaceScalar(t, "dd1bc7015daabb7672129cc35a3ba815486b139deff9bdeca7a4fc6134323d34658761e90ff079972a7ca8aa5606498f4f4f0ebc0933a819")
	point, err := NewDynamicPoint(mustHex(t, "601431d5e51f43d422a92d3fb2373bde28217aab42524c341aa404eaba5aa5541f7042dbb3253ce4c90f772b038a413dcb3a0f6bf3ae9e21"))
	if err != nil {
		t.Fatal(err)
	}
	checkCPaceSharedPoint(t, point, s, [ElementSize]byte(mustHex(t, "388b35c60eb41b66085a2118316218681d78979d667702de105fdc1f21ffe884a577d795f45691781390a229a3bd7b527e831380f2f585a4")))
	// The API aborts at peer decoding rather than returning an identity sentinel.
	for i, input := range [...]string{
		"5f1431d5e51f43d422a92d3fb2373bde28217aab42524c341aa404eaba5aa5541f7042dbb3253ce4c90f772b038a413dcb3a0f6bf3ae9e21",
		rfc9496B1Multiples[0],
	} {
		if _, err := NewDynamicPoint(mustHex(t, input)); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("invalid CPace point %d: got %v, want ErrInvalidKey", i+1, err)
		}
	}
}

func TestOfficialCPaceDecaf448(t *testing.T) {
	for i, tc := range readOfficialDecafVectors[cpaceVector](t, "cpace-decaf448", 2) {
		if want := [...]string{"18", "21"}[i]; tc.Edition != want {
			t.Fatalf("fixture %d is edition %q, want %q", i, tc.Edition, want)
		}
		t.Run("draft-"+tc.Edition, func(t *testing.T) { checkOfficialCPaceExchange(t, tc) })
	}
	t.Run("common-scalar-cases", checkOfficialCPaceScalarCases)
	t.Log("CPace Appendix B.4: 2 exchanges and 3 shared scalar multiplication cases")
}
