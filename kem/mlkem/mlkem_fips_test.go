package mlkem

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"testing"

	"gosuda.org/pqc"
)

func (sk *PrivateKey) usesStdlib() bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return sk.std768 != nil || sk.std1k != nil
}

func (sk *PrivateKey) hasExpandedDK() bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return len(sk.dk) != 0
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
	raw, err := sk.PublicKey().ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	pkParsed, err := params.ImportPublicKey(raw)
	if err != nil {
		t.Fatalf("%s ImportPublicKey: %v", params, err)
	}
	if pkParsed.usesStdlib() {
		t.Fatalf("%s parsed default public key unexpectedly delegated to stdlib", params)
	}
	checkInternalMLKEMRoundTrip(t, pkParsed, sk)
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
	if _, err := sk.ExportExpanded(); !errors.Is(err, pqc.ErrKeyNotExportable) {
		t.Fatalf("%s FIPS 140 ExportExpanded err = %v, want ErrKeyNotExportable", params, err)
	}
	seed, err := sk.ExportSeed()
	if err != nil {
		t.Fatalf("%s ExportSeed: %v", params, err)
	}
	return seed
}

func verifyFIPSStdlibDestroy(t *testing.T, params Parameters, sk *PrivateKey) {
	t.Helper()
	sk.Destroy()
	if sk.isAlive() {
		t.Fatalf("%s key still alive after Destroy", params)
	}
	if _, err := sk.ExportSeed(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("%s destroyed ExportSeed err = %v, want ErrKeyDestroyed", params, err)
	}
	if _, err := sk.ExportExpanded(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("%s destroyed ExportExpanded err = %v, want ErrKeyDestroyed", params, err)
	}
}

func verifyFIPSStdlibKey(t *testing.T, params Parameters) {
	t.Helper()
	sk, err := GenerateKey(params)
	if err != nil {
		t.Fatalf("%s GenerateKey: %v", params, err)
	}
	defer sk.Destroy()
	seed := verifyFIPSStdlibAttributes(t, params, sk)
	checkFIPSStdlibImportedSeed(t, sk, seed)
	verifyFIPSUnrelatedNotEqual(t, params, sk)
	checkInternalMLKEMRoundTrip(t, sk.PublicKey(), sk)
	verifyFIPSStdlibDestroy(t, params, sk)
}

func checkFIPSStdlibImportedSeed(t *testing.T, sk *PrivateKey, seed []byte) {
	t.Helper()
	params := sk.Parameters()
	sk2, err := params.ImportSeed(seed)
	if err != nil {
		t.Fatalf("%s ImportSeed: %v", params, err)
	}
	defer sk2.Destroy()
	if !sk2.usesStdlib() || sk2.hasExpandedDK() || !sk.Equal(sk2) || !sk2.Equal(sk) {
		t.Fatalf("%s FIPS ImportSeed delegation or Equal mismatch", params)
	}
}

func checkInternalMLKEMRoundTrip(t *testing.T, pk *PublicKey, sk *PrivateKey) {
	t.Helper()
	ss1, ct, err := pk.Encapsulate()
	if err != nil {
		t.Fatal(err)
	}
	if ss2, err := sk.Decapsulate(ct); err != nil || !bytes.Equal(ss1, ss2) {
		t.Fatalf("%s Decapsulate mismatch: err=%v", sk.Parameters(), err)
	}
}

func verifyFIPSUnrelatedNotEqual(t *testing.T, params Parameters, sk *PrivateKey) {
	t.Helper()
	otherSK, err := GenerateKey(params)
	if err != nil {
		t.Fatalf("%s GenerateKey(other): %v", params, err)
	}
	defer otherSK.Destroy()
	if otherSK.Equal(sk) || sk.Equal(otherSK) {
		t.Fatalf("%s Equal matched unrelated key", params)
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
		if tc.p == MLKEM512() && fips140.Enforced() {
			if dec, err := tc.p.GenerateKey(); dec != nil || !errors.Is(err, pqc.ErrPolicyViolation) {
				t.Fatalf("%s GenerateKey denied incorrectly: %v", tc.p, err)
			}
			continue
		}
		verifyKEMRoundTrip(t, tc.p)
	}
}
