//go:build pqckat

package drbg

import (
	"bufio"
	"bytes"
	"encoding/hex"
	"fmt"
	"os"
	"strconv"
	"strings"
	"testing"
)

func TestOfficialDRBG(t *testing.T) {
	fixture, err := os.Open("testdata/cavs-14.3.txt")
	if err != nil {
		t.Fatal(err)
	}
	defer fixture.Close()

	cases := profiles()
	modes := [...]string{"no_reseed", "pr_false", "pr_true"}
	var seen [len(modes)][len(cases)][15]bool
	scanner := bufio.NewScanner(fixture)
	for scanner.Scan() {
		line := scanner.Text()
		if strings.HasPrefix(line, "#") {
			continue
		}
		fields := strings.Split(line, "|")
		if len(fields) != 9 {
			t.Fatalf("malformed vector: %s", line)
		}
		mode, profile := -1, -1
		for i, name := range modes {
			if fields[0] == name {
				mode = i
				break
			}
		}
		for i, tc := range cases {
			if fields[1] == tc.kind && fields[2] == tc.alg {
				profile = i
				break
			}
		}
		count, err := strconv.Atoi(fields[3])
		if err != nil || mode < 0 || profile < 0 || count < 0 || count >= 15 || seen[mode][profile][count] {
			t.Fatalf("invalid or repeated vector identifier: %q", fields[:4])
		}
		seen[mode][profile][count] = true
		tc := cases[profile]
		t.Run(fmt.Sprintf("%s/%s/%02d", modes[mode], tc.name, count), func(t *testing.T) {
			entropy := unhex(t, fields[4])
			nonce := unhex(t, fields[5])
			seed := append(entropy, nonce...)
			reseed1 := unhex(t, fields[6])
			reseed2 := unhex(t, fields[7])
			want := unhex(t, fields[8])
			if (len(reseed1) != 0) != (mode != 0) || (len(reseed2) != 0) != (mode == 2) || len(want) == 0 {
				t.Fatal("wrong seed/output fields for mode")
			}
			inputs := [][]byte{seed}
			if mode != 0 {
				inputs = append(inputs, reseed1)
			}
			if mode == 2 {
				inputs = append(inputs, reseed2)
			}
			check := func(newWithSource func(entropySource) (*Generator, error)) {
				t.Helper()
				source := scriptedEntropy(t, inputs...)
				g, err := newWithSource(source)
				if err != nil {
					t.Fatal(err)
				}
				defer g.Destroy()
				out := make([]byte, len(want))
				// PR=True's requested fresh entropy is an explicit reseed before
				// each Generate; the public API has no prediction-resistance flag.
				for call := range 2 {
					if mode == 2 || (mode == 1 && call == 0) {
						if err := g.Reseed(); err != nil {
							t.Fatal(err)
						}
					}
					if err := g.GenerateRandom(out); err != nil {
						t.Fatal(err)
					}
				}
				if !bytes.Equal(out, want) {
					t.Fatalf("second Generate = %x; want %x", out, want)
				}
			}
			check(func(source entropySource) (*Generator, error) { return newGenerator(tc.profile, source) })
			if tc.profile >= CTRAES128 && tc.profile <= CTRAES256 {
				check(func(source entropySource) (*Generator, error) { return newCTR(tc.strength, source) })
			}
		})
	}
	if err := scanner.Err(); err != nil {
		t.Fatal(err)
	}
	for i, mode := range modes {
		for j, tc := range cases {
			for count, ok := range seen[i][j] {
				if !ok {
					t.Errorf("missing %s/%s/%02d", mode, tc.name, count)
				}
			}
		}
	}
}

func unhex(t *testing.T, s string) []byte {
	t.Helper()
	b, err := hex.DecodeString(s)
	if err != nil {
		t.Fatal(err)
	}
	return b
}

func scriptedEntropy(t *testing.T, inputs ...[]byte) entropySource {
	used := 0
	t.Cleanup(func() {
		if used != len(inputs) {
			t.Errorf("used %d of %d entropy inputs", used, len(inputs))
		}
	})
	return entropySource{read: func(dst []byte) error {
		if used == len(inputs) {
			return fmt.Errorf("unexpected entropy request for %d bytes", len(dst))
		}
		input := inputs[used]
		used++
		if len(dst) != len(input) {
			return fmt.Errorf("entropy request for %d bytes; vector has %d", len(dst), len(input))
		}
		copy(dst, input)
		return nil
	}}
}
