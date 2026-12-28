package mlkem

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"testing"

	"gosuda.org/pqc"
)

func (sk *PrivateKey) hasExpandedDK() bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return sk.dkLen > 0
}

func verifyDefaultVerifiedCore(t *testing.T, params Parameters) {
	t.Helper()
	sk, err := GenerateKey(params)
	if err != nil {
		t.Fatalf("%s GenerateKey: %v", params, err)
	}
	defer sk.Destroy()
	if sk.usesStdlib() || sk.PublicKey().usesStdlib() {
		t.Fatalf("%s default key unexpectedly delegated to stdlib", params)
	}
	pkParsed, err := NewPublicKey(params, sk.PublicKey().Bytes())
	if err != nil {
		t.Fatalf("%s NewPublicKey: %v", params, err)
	}
	if pkParsed.usesStdlib() {
		t.Fatalf("%s parsed default public key unexpectedly delegated to stdlib", params)
	}
	ss1, ct := pkParsed.Encapsulate()
	ss2, err := sk.Decapsulate(ct)
	if err != nil {
		t.Fatalf("%s Decapsulate: %v", params, err)
	}
	if !bytes.Equal(ss1, ss2) {
		t.Fatalf("%s shared secret mismatch", params)
	}
}

func TestDefaultUsesVerifiedCore(t *testing.T) {
	if fips140.Enabled() {
		t.Skip("fips140 enabled in this run; verified by TestFIPS140UsesStdlib")
	}
	for _, params := range []Parameters{MLKEM512(), MLKEM768(), MLKEM1024()} {
		verifyDefaultVerifiedCore(t, params)
	}
}

func verifyFIPSStdlibAttributes(t *testing.T, params Parameters, sk *PrivateKey) []byte {
	t.Helper()
	if !sk.usesStdlib() || !sk.PublicKey().usesStdlib() {
		t.Fatalf("%s FIPS 140 key did not delegate to stdlib", params)
	}
	if sk.hasExpandedDK() {
		t.Fatalf("%s FIPS 140 key unexpectedly expanded cleanroom dk", params)
	}
	if _, err := sk.ExpandedBytes(); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("%s FIPS 140 ExpandedBytes err = %v, want ErrUnsupportedSuite", params, err)
	}
	seed, err := sk.Seed()
	if err != nil {
		t.Fatalf("%s Seed: %v", params, err)
	}
	return seed
}

func verifyFIPSStdlibDestroy(t *testing.T, params Parameters, sk *PrivateKey) {
	t.Helper()
	sk.Destroy()
	if sk.isAlive() {
		t.Fatalf("%s key still alive after Destroy", params)
	}
	if _, err := sk.Seed(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("%s destroyed Seed err = %v, want ErrKeyDestroyed", params, err)
	}
	if _, err := sk.ExpandedBytes(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("%s destroyed ExpandedBytes err = %v, want ErrKeyDestroyed", params, err)
	}
}

func verifyFIPSStdlibKey(t *testing.T, params Parameters) {
	t.Helper()
	sk, err := GenerateKey(params)
	if err != nil {
		t.Fatalf("%s GenerateKey: %v", params, err)
	}
	seed := verifyFIPSStdlibAttributes(t, params, sk)
	sk2, err := NewPrivateKey(params, seed)
	if err != nil {
		t.Fatalf("%s NewPrivateKey: %v", params, err)
	}
	defer sk2.Destroy()
	if !sk2.usesStdlib() || sk2.hasExpandedDK() || !sk.Equal(sk2) || !sk2.Equal(sk) {
		t.Fatalf("%s FIPS NewPrivateKey delegation or Equal mismatch", params)
	}
	verifyFIPSCrossFormEqual(t, params, sk, seed)

	ss1, ct := sk.PublicKey().Encapsulate()
	if ss2, err := sk.Decapsulate(ct); err != nil || !bytes.Equal(ss1, ss2) {
		t.Fatalf("%s Decapsulate mismatch: err=%v", params, err)
	}
	verifyFIPSStdlibDestroy(t, params, sk)
}

func verifyFIPSExpandedDecapRejected(t *testing.T, params Parameters, skExp *PrivateKey) {
	t.Helper()
	_, ct := skExp.PublicKey().Encapsulate()
	if _, err := skExp.Decapsulate(ct); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("%s FIPS expanded-only Decapsulate err = %v, want ErrUnsupportedSuite", params, err)
	}
	var ssBuf [SharedKeySize]byte
	if err := skExp.DecapsulateTo(ssBuf[:], ct); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("%s FIPS expanded-only DecapsulateTo err = %v, want ErrUnsupportedSuite", params, err)
	}
}

func verifyFIPSCrossFormEqual(t *testing.T, params Parameters, skStd *PrivateKey, seed []byte) {
	t.Helper()
	spec, err := params.spec()
	if err != nil {
		t.Fatal(err)
	}
	var seedArr [SeedSize]byte
	copy(seedArr[:], seed)
	ekBuf := make([]byte, spec.pkSize)
	dkBuf := make([]byte, spec.dkSize)
	keyGenInternal(spec, &seedArr, ekBuf, dkBuf)

	skExp, err := NewPrivateKeyFromExpanded(params, dkBuf)
	if err != nil {
		t.Fatalf("%s NewPrivateKeyFromExpanded: %v", params, err)
	}
	defer skExp.Destroy()
	if !skStd.Equal(skExp) || !skExp.Equal(skStd) {
		t.Fatalf("%s cross-form Equal(std, expanded) returned false", params)
	}
	verifyFIPSExpandedDecapRejected(t, params, skExp)

	otherSK, err := GenerateKey(params)
	if err != nil {
		t.Fatalf("%s GenerateKey(other): %v", params, err)
	}
	defer otherSK.Destroy()
	if otherSK.Equal(skExp) || skExp.Equal(otherSK) {
		t.Fatalf("%s cross-form Equal matched unrelated key", params)
	}
}

func TestFIPS140UsesStdlib(t *testing.T) {
	if !fips140.Enabled() {
		t.Skip("run with GODEBUG=fips140=on or GODEBUG=fips140=only to verify stdlib FIPS 140 delegation")
	}
	for _, params := range []Parameters{MLKEM768(), MLKEM1024()} {
		verifyFIPSStdlibKey(t, params)
	}
}

type kemSecExpect struct {
	p    Parameters
	cat  pqc.Category
	bits int
	fips pqc.FIPSMode
}

func verifyKEMSecurity(t *testing.T, tc kemSecExpect) {
	t.Helper()
	var kem pqc.KEM = tc.p
	sec := kem.Security()
	want := pqc.Security{
		Category:      tc.cat,
		IND:           pqc.INDCCA2,
		Reject:        pqc.RejectImplicit,
		ClassicalBits: tc.bits,
		ConstantTime:  true,
		FIPS:          tc.fips,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionStructuredLattice,
		Attrs:         pqc.AttrHonBindKCT | pqc.AttrHonBindKPK,
	}
	if sec != want {
		t.Fatalf("%s Security = %+v, want %+v", kem.Name(), sec, want)
	}
}

func verifyKEMRoundTrip(t *testing.T, kem pqc.KEM) {
	t.Helper()
	dec, err := kem.GenerateKey()
	if err != nil {
		t.Fatalf("%s GenerateKey: %v", kem.Name(), err)
	}
	pk := dec.PublicKey()
	if err := kem.ValidatePublicKey(pk); err != nil {
		dec.Destroy()
		t.Fatalf("%s ValidatePublicKey: %v", kem.Name(), err)
	}
	ss1, ct, err := kem.Encapsulate(pk)
	if err != nil {
		dec.Destroy()
		t.Fatalf("%s Encapsulate: %v", kem.Name(), err)
	}
	ss2, err := dec.Decapsulate(ct)
	dec.Destroy()
	if err != nil || !bytes.Equal(ss1, ss2) {
		t.Fatalf("%s Decapsulate mismatch: err=%v", kem.Name(), err)
	}
	if _, err := dec.Decapsulate(ct); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("%s destroyed Decapsulate err = %v, want ErrKeyDestroyed", kem.Name(), err)
	}
}

func TestKEMInterfaceAndSecurity(t *testing.T) {
	cases := []kemSecExpect{
		{MLKEM512(), pqc.Category1, 128, pqc.FIPSNone},
		{MLKEM768(), pqc.Category3, 192, pqc.FIPSOnly},
		{MLKEM1024(), pqc.Category5, 256, pqc.FIPSOnly},
	}
	for _, tc := range cases {
		verifyKEMSecurity(t, tc)
		verifyKEMRoundTrip(t, tc.p)
	}
}
