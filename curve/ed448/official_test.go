package ed448_test

import (
	"encoding/json"
	"os"
	"testing"
)

func checkRFC8032LongerMessages(t *testing.T) {
	t.Helper()
	raw, err := os.ReadFile("testdata/rfc8032-ed448.json")
	if err != nil {
		t.Fatal(err)
	}
	// RFC 8032 Section 7.4, cases 4 through 9 in publication order.
	var vectors []struct {
		Name, Seed, Pub, Msg, Sig string
	}
	if err := json.Unmarshal(raw, &vectors); err != nil {
		t.Fatal(err)
	}
	if len(vectors) != 6 {
		t.Fatalf("got %d longer Ed448 vectors, want 6", len(vectors))
	}
	for i, size := range [...]int{11, 12, 13, 64, 256, 1023} {
		v := vectors[i]
		t.Run(v.Name, func(t *testing.T) {
			if len(v.Msg) != 2*size {
				t.Fatalf("hex message has length %d, want %d", len(v.Msg), 2*size)
			}
			verifyRFC8032Vector(t, rfc8032Vec{name: v.Name, seed: v.Seed, pub: v.Pub, msg: v.Msg, sig: v.Sig})
		})
	}
}
