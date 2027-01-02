package x509key_test

import (
	"bytes"
	"crypto/x509"
	"encoding/asn1"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/sign/mldsa"
	"gosuda.org/pqc/sign/slhdsa"
	"gosuda.org/pqc/x509key"
)

type publishedExample struct {
	RFC     int      `json:"rfc"`
	SPKI    []byte   `json:"spki"`
	Cert    []byte   `json:"cert"`
	Keys    [][]byte `json:"keys"`
	Invalid [][]byte `json:"invalid"`
}

// The three ML-KEM certificates in RFC 9935 use the respective ML-DSA
// issuers in RFC 9881. RFC 9909 supplies a self-signed SLH-DSA certificate.
func TestOfficialPKIXExamples(t *testing.T) {
	raw, err := os.ReadFile("testdata/rfc_examples.json")
	if err != nil {
		t.Fatal(err)
	}
	var cases []publishedExample
	if err := json.Unmarshal(raw, &cases); err != nil || len(cases) != 7 {
		t.Fatalf("expected seven sets: %v", err)
	}
	dsa := [...]mldsa.Parameters{mldsa.MLDSA44(), mldsa.MLDSA65(), mldsa.MLDSA87()}
	kem := [...]mlkem.Parameters{mlkem.MLKEM512(), mlkem.MLKEM768(), mlkem.MLKEM1024()}
	for i, tc := range cases {
		t.Run(fmt.Sprintf("RFC%d/%d", tc.RFC, i), func(t *testing.T) {
			checkPublishedCounts(t, i, tc)
			switch tc.RFC {
			case 9881:
				checkMLDSACertificate(t, tc, tc.SPKI, dsa[i])
				checkPublishedPrivate(t, tc, x509key.MLDSA(dsa[i]), dsaPolicy(dsa[i]))
			case 9935:
				checkMLDSACertificate(t, tc, cases[i-3].SPKI, dsa[i-3])
				checkPublishedPrivate(t, tc, x509key.MLKEM(kem[i-3]), kemPolicy(kem[i-3]))
				if i == 3 {
					checkPairwiseControls(t, tc)
				}
			case 9909:
				checkSLHCertificate(t, tc)
			}
		})
	}
}

func checkPublishedCounts(t *testing.T, i int, tc publishedExample) {
	t.Helper()
	want := [7][3]int{{9881, 3, 3}, {9881, 3, 0}, {9881, 3, 0}, {9935, 3, 4}, {9935, 3, 0}, {9935, 3, 0}, {9909, 1, 0}}
	if got := [3]int{tc.RFC, len(tc.Keys), len(tc.Invalid)}; got != want[i] {
		t.Fatalf("unexpected RFC/key counts %v", got)
	}
}

func checkMLDSACertificate(t *testing.T, tc publishedExample, issuer []byte, p mldsa.Parameters) {
	t.Helper()
	cert := publishedCertificate(t, tc)
	pk, err := x509key.MLDSA(p).ParseSPKI(issuer)
	if err != nil {
		t.Fatal(err)
	}
	if err := pk.Verify(cert.RawTBSCertificate, cert.Signature); err != nil {
		t.Fatalf("published certificate signature: %v", err)
	}
}

func checkSLHCertificate(t *testing.T, tc publishedExample) {
	t.Helper()
	cert := publishedCertificate(t, tc)
	codec := x509key.SLHDSA(slhdsa.SLHDSASHA2_128s())
	pk, err := codec.ParseSPKI(tc.SPKI)
	if err != nil {
		t.Fatal(err)
	}
	if err := pk.Verify(cert.RawTBSCertificate, cert.Signature); err != nil {
		t.Fatalf("published certificate signature: %v", err)
	}
	checkPublishedPrivate(t, tc, codec, func(x509key.PrivateMaterial) error { return nil })
}

func publishedCertificate(t *testing.T, tc publishedExample) *x509.Certificate {
	t.Helper()
	cert, err := x509.ParseCertificate(tc.Cert)
	if err != nil || !bytes.Equal(cert.RawSubjectPublicKeyInfo, tc.SPKI) {
		t.Fatalf("certificate SPKI mismatch: %v", err)
	}
	return cert
}

func dsaPolicy(p mldsa.Parameters) func(x509key.PrivateMaterial) error {
	return func(material x509key.PrivateMaterial) error {
		if material == x509key.Both && p.Support(pqc.OpImportSeed).Backend == pqc.BackendStandard {
			return pqc.ErrKeyNotExportable
		}
		return nil
	}
}

func kemPolicy(p mlkem.Parameters) func(x509key.PrivateMaterial) error {
	return func(material x509key.PrivateMaterial) error {
		if material == x509key.ExpandedOnly {
			return p.Support(pqc.OpImportExpandedKey).Reason
		}
		seed := p.Support(pqc.OpImportSeed)
		if material == x509key.Both && seed.Backend == pqc.BackendStandard {
			return pqc.ErrKeyNotExportable
		}
		return seed.Reason
	}
}

func checkPublishedPrivate[P testPublic, S testPrivate[P]](t *testing.T, tc publishedExample, c x509key.Codec[P, S], policy func(x509key.PrivateMaterial) error) {
	t.Helper()
	for i, der := range tc.Keys {
		info := inspectPrivate(t, der)
		if want := policy(info.Material); want != nil {
			assertParseError(t, c, der, want)
			continue
		}
		checkPublishedSPKI(t, c, der, tc.SPKI)
		if tc.RFC != 9909 && info.Material != [...]x509key.PrivateMaterial{x509key.SeedOnly, x509key.ExpandedOnly, x509key.Both}[i] {
			t.Fatalf("published key %d material: %v", i+1, info.Material)
		}
	}
	for _, der := range tc.Invalid {
		info := inspectPrivate(t, der)
		want := policy(info.Material)
		if want == nil {
			want = pqc.ErrInvalidKey
		}
		assertParseError(t, c, der, want)
	}
}

func inspectPrivate(t *testing.T, der []byte) x509key.KeyInfo {
	t.Helper()
	info, err := x509key.InspectPKCS8(der)
	if err != nil {
		t.Fatal(err)
	}
	return info
}

func assertParseError[P testPublic, S testPrivate[P]](t *testing.T, c x509key.Codec[P, S], der []byte, want error) {
	t.Helper()
	sk, err := c.ParsePKCS8(der)
	var zero S
	if sk != zero {
		sk.Destroy()
	}
	if sk != zero || !errors.Is(err, want) {
		t.Fatalf("ParsePKCS8: key=%t err=%v, want no key and %v", sk != zero, err, want)
	}
}

func checkPublishedSPKI[P testPublic, S testPrivate[P]](t *testing.T, c x509key.Codec[P, S], der, spki []byte) {
	t.Helper()
	sk, err := c.ParsePKCS8(der)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	got, err := c.MarshalSPKI(sk.PublicKey())
	if err != nil || !bytes.Equal(got, spki) {
		t.Fatalf("published private key produced wrong SPKI: %v", err)
	}
}

// RFC 9935 C.4.1 #2 shares the positive control's encapsulation key but
// must fail the operational import, without yielding a key to the caller.
func checkPairwiseControls(t *testing.T, tc publishedExample) {
	t.Helper()
	p := mlkem.MLKEM512()
	positive, negative := tc.Keys[1], tc.Invalid[1]
	if !bytes.Equal(publishedExpandedEK(t, positive), publishedExpandedEK(t, negative)) {
		t.Fatal("RFC controls do not share the encapsulation key")
	}
	c := x509key.MLKEM(p)
	if err := p.Support(pqc.OpImportExpandedKey).Reason; err != nil {
		assertParseError(t, c, positive, err)
		assertParseError(t, c, negative, err)
		return
	}
	assertParseError(t, c, negative, pqc.ErrInvalidKey)
	source := bytes.Clone(positive)
	sk, err := c.ParsePKCS8(source)
	pqc.ClearBytes(source)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	checkEncapDecap(t, sk)
}

func publishedExpandedEK(t *testing.T, der []byte) []byte {
	t.Helper()
	var outer struct {
		Version int
		Algo    asn1.RawValue
		Private []byte
	}
	if _, err := asn1.Unmarshal(der, &outer); err != nil {
		t.Fatal(err)
	}
	var dk []byte
	if _, err := asn1.Unmarshal(outer.Private, &dk); err != nil || len(dk) != mlkem.MLKEM512ExpandedKeySize {
		t.Fatalf("invalid expanded RFC fixture: %v", err)
	}
	end := len(dk) - 64 // Exclude H(ek) and z.
	return dk[end-mlkem.MLKEM512PublicKeySize : end]
}

func checkEncapDecap(t *testing.T, sk *mlkem.PrivateKey) {
	t.Helper()
	ss, ct, err := sk.PublicKey().Encapsulate()
	if err != nil {
		t.Fatal(err)
	}
	if got, err := sk.Decapsulate(ct); err != nil || !bytes.Equal(got, ss) {
		t.Fatalf("decapsulation did not reproduce the shared secret: %v", err)
	}
}
