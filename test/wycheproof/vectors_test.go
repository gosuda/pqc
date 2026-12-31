package wycheproof

import (
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io/fs"
	"strconv"
	"testing"

	"github.com/c2sp/wycheproof"
)

type hexBytes []byte

func (b *hexBytes) UnmarshalJSON(raw []byte) error {
	if len(raw) < 2 || raw[0] != '"' || raw[len(raw)-1] != '"' {
		return fmt.Errorf("expected a hex string")
	}
	var err error
	*b, err = hex.AppendDecode((*b)[:0], raw[1:len(raw)-1])
	return err
}

type testCase struct {
	TcID    int `json:"tcId"`
	Result  string
	Flags   []string
	Comment string
}

func (tc *testCase) metadata() *testCase { return tc }

func allowedFlag(file, flag string) bool {
	switch file {
	case "hpke_mlkem512_decrypt_test.json", "hpke_mlkem768_decrypt_test.json", "hpke_mlkem1024_decrypt_test.json":
		return flag == "LongInfo"
	case "x448_test.json", "x448_asn_test.json", "x448_pem_test.json":
		switch flag {
		case "ZeroSharedSecret", "LowOrderPublic", "SmallPublicKey", "Twist", "NonCanonicalPublic", "SpecialPublicKey", "EdgeCaseMultiplication", "EdgeCaseShared":
			return true
		}
	}
	return false
}

func (tc *testCase) validate(t *testing.T, file string) {
	t.Helper()
	switch tc.Result {
	case "valid", "invalid":
		return
	case "acceptable":
		if len(tc.Flags) == 0 {
			t.Fatal("acceptable case has no flags")
		}
		for _, flag := range tc.Flags {
			if !allowedFlag(file, flag) {
				t.Fatalf("no acceptable policy for %q", flag)
			}
		}
	default:
		t.Fatalf("unknown result %q", tc.Result)
	}
}

type vectorFile struct {
	name  string
	count int
}

// runVectors reports whether the test filter selected every case in the file.
func runVectors[G, T any, P interface {
	*T
	metadata() *testCase
}](t *testing.T, vectors vectorFile, cases func(*G) []T, check func(*testing.T, *G, *T)) bool {
	t.Helper()
	file, count := vectors.name, vectors.count
	raw, err := fs.ReadFile(wycheproof.TestVectors, file)
	if err != nil {
		t.Fatal(err)
	}
	var suite struct {
		NumberOfTests int
		TestGroups    []G
	}
	if err := json.Unmarshal(raw, &suite); err != nil {
		t.Fatalf("%s: %v", file, err)
	}
	seen := make(map[int]bool, count)
	executed := 0
	for i := range suite.TestGroups {
		group := &suite.TestGroups[i]
		tests := cases(group)
		for j := range tests {
			tc := &tests[j]
			meta := P(tc).metadata()
			if meta.TcID <= 0 || seen[meta.TcID] {
				t.Fatalf("%s: invalid or duplicate tcId %d", file, meta.TcID)
			}
			seen[meta.TcID] = true
			t.Run(file+"/"+strconv.Itoa(meta.TcID), func(t *testing.T) {
				meta.validate(t, file)
				check(t, group, tc)
				executed++
			})
		}
	}
	if len(seen) != count || suite.NumberOfTests != count {
		t.Fatalf("%s: read %d cases, header declares %d, want %d", file, len(seen), suite.NumberOfTests, count)
	}
	return executed == count
}
