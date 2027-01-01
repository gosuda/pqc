//go:build pqckat

package drbg

import (
	"bufio"
	"bytes"
	"encoding/hex"
	"fmt"
	"os"
	"slices"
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

	cases, modes := profiles(), vectorModes()
	var seen [len(modes)][len(cases)]uint16
	scanner := bufio.NewScanner(fixture)
	for scanner.Scan() {
		line := scanner.Text()
		if strings.HasPrefix(line, "#") {
			continue
		}
		v := parseOfficialVector(t, line)
		mask := uint16(1) << v.count
		if seen[v.mode][v.profile]&mask != 0 {
			t.Fatalf("repeated vector: %s", line)
		}
		seen[v.mode][v.profile] |= mask
		tc := cases[v.profile]
		t.Run(fmt.Sprintf("%s/%s/%02d", modes[v.mode], tc.name, v.count), func(t *testing.T) {
			checkOfficialOutput(t, v, func(source entropySource) (*Generator, error) { return newGenerator(tc.profile, source) })
			if tc.profile >= CTRAES128 && tc.profile <= CTRAES256 {
				checkOfficialOutput(t, v, func(source entropySource) (*Generator, error) { return newCTR(tc.strength, source) })
			}
		})
	}
	if err := scanner.Err(); err != nil {
		t.Fatal(err)
	}
	for i, mode := range modes {
		for j, tc := range cases {
			if seen[i][j] != (1<<15)-1 {
				t.Errorf("%s/%s: incomplete COUNT coverage: %015b", mode, tc.name, seen[i][j])
			}
		}
	}
}

type officialVector struct {
	mode, profile int
	count         uint64
	inputs        [][]byte
	want          []byte
}

func vectorModes() [3]string {
	return [...]string{"no_reseed", "pr_false", "pr_true"}
}

func parseOfficialVector(t *testing.T, line string) officialVector {
	t.Helper()
	fields := strings.Split(line, "|")
	if len(fields) != 9 {
		t.Fatalf("malformed vector: %s", line)
	}
	modes := vectorModes()
	mode := slices.Index(modes[:], fields[0])
	profile := vectorProfile(fields[1], fields[2])
	count, err := strconv.ParseUint(fields[3], 10, 4)
	if err != nil || mode < 0 || profile < 0 || count >= 15 {
		t.Fatalf("invalid vector identifier: %q", fields[:4])
	}
	v := officialVector{mode: mode, profile: profile, count: count}
	seed := unhex(t, fields[4])
	seed = append(seed, unhex(t, fields[5])...)
	v.inputs = append(v.inputs, seed)
	for _, field := range fields[6:8] {
		if field != "" {
			v.inputs = append(v.inputs, unhex(t, field))
		}
	}
	v.want = unhex(t, fields[8])
	if !v.hasRequiredInputs(fields[6], fields[7]) {
		t.Fatal("wrong seed/output fields for mode")
	}
	return v
}

func vectorProfile(kind, algorithm string) int {
	for i, tc := range profiles() {
		if tc.kind == kind && tc.alg == algorithm {
			return i
		}
	}
	return -1
}

func (v officialVector) hasRequiredInputs(reseed1, reseed2 string) bool {
	return (reseed1 != "") == (v.mode != 0) && (reseed2 != "") == (v.mode == 2) && len(v.want) != 0
}

func checkOfficialOutput(t *testing.T, v officialVector, newWithSource func(entropySource) (*Generator, error)) {
	t.Helper()
	g, err := newWithSource(scriptedEntropy(t, v.inputs...))
	if err != nil {
		t.Fatal(err)
	}
	defer g.Destroy()
	out := make([]byte, len(v.want))
	// PR=True's requested fresh entropy is an explicit reseed before
	// each Generate; the public API has no prediction-resistance flag.
	for call := range 2 {
		if v.mode == 2 || (v.mode == 1 && call == 0) {
			if err := g.Reseed(); err != nil {
				t.Fatal(err)
			}
		}
		if err := g.GenerateRandom(out); err != nil {
			t.Fatal(err)
		}
	}
	if !bytes.Equal(out, v.want) {
		t.Fatalf("second Generate = %x; want %x", out, v.want)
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
