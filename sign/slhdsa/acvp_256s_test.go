package slhdsa_test

import (
	"bytes"
	"encoding/json"
	"errors"
	"os"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/slhdsa"
)

// Keep a small external-interface corpus available without downloads or pqckat.
// All six records use pure SLH-DSA with a nonempty context.
type acvp256sCase struct {
	ParameterSet                        string
	TCID                                int `json:"tcId"`
	PK, SK, Context, Message, Signature string
	TestPassed                          *bool
}

func TestSLHDSA256sPublishedSignatures(t *testing.T) {
	raw, err := os.ReadFile("testdata/acvp_256s.json")
	if err != nil {
		t.Fatal(err)
	}
	var cases []acvp256sCase
	if err := json.Unmarshal(raw, &cases); err != nil {
		t.Fatal(err)
	}
	want := map[int]string{195: "SHA2", 252: "SHAKE", 309: "SHA2", 310: "SHA2", 394: "SHAKE", 398: "SHAKE"}
	for _, tc := range cases {
		if tc.ParameterSet != "SLH-DSA-"+want[tc.TCID]+"-256s" || tc.Context == "" {
			t.Fatalf("unexpected parameter set or context for tcId %d", tc.TCID)
		}
		checkPublishedOutcome(t, tc)
		delete(want, tc.TCID)
		checkPublished256s(t, tc)
	}
	if len(want) != 0 {
		t.Fatalf("missing 256s ACVP cases: %v", want)
	}
}

func checkPublishedOutcome(t *testing.T, tc acvp256sCase) {
	t.Helper()
	switch tc.TCID {
	case 195, 252:
		if tc.TestPassed != nil || tc.SK == "" {
			t.Fatalf("expected SigGen fixture %d", tc.TCID)
		}
	case 309, 310, 394, 398:
		want := tc.TCID == 309 || tc.TCID == 398
		if tc.TestPassed == nil || *tc.TestPassed != want {
			t.Fatalf("unexpected SigVer outcome for %d", tc.TCID)
		}
	}
}

func checkPublished256s(t *testing.T, tc acvp256sCase) {
	t.Helper()
	p := slhParamByName(t, tc.ParameterSet)
	pk, err := slhdsa.NewPublicKey(p, mustHex(t, tc.PK))
	if err != nil {
		t.Fatal(err)
	}
	msg, sig := mustHex(t, tc.Message), mustHex(t, tc.Signature)
	opts := &pqc.SignOptions{Context: string(mustHex(t, tc.Context))}
	if tc.TCID == 195 || tc.TCID == 252 {
		tc.checkSignature(t, p, opts)
	} else if tc.TestPassed == nil {
		t.Fatalf("SigVer tcId %d lacks an expected result", tc.TCID)
	}
	var want error
	if tc.TestPassed != nil && !*tc.TestPassed {
		want = pqc.ErrInvalidSignature
	}
	if err := slhdsa.Verify(pk, msg, sig, opts); !errors.Is(err, want) {
		t.Fatalf("Verify tcId %d: got %v, want %v", tc.TCID, err, want)
	}
}

func (tc acvp256sCase) checkSignature(t *testing.T, p slhdsa.Parameters, opts *pqc.SignOptions) {
	t.Helper()
	sk, err := slhdsa.NewPrivateKeyFromExpanded(p, mustHex(t, tc.SK))
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	got, err := sk.SignDeterministic(mustHex(t, tc.Message), opts)
	if err != nil || !bytes.Equal(got, mustHex(t, tc.Signature)) {
		t.Fatalf("SigGen tcId %d mismatch: %v", tc.TCID, err)
	}
}
