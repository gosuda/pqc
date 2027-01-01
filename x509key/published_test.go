package x509key_test

import (
	"bytes"
	"crypto"
	"crypto/x509"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"testing"
	"testing/cryptotest"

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
	for i, tc := range cases {
		t.Run(fmt.Sprintf("RFC%d/%d", tc.RFC, i), func(t *testing.T) {
			checkPublishedCounts(t, i, tc)
			issuer := tc.SPKI
			if tc.RFC == 9935 {
				issuer = cases[i-3].SPKI
			}
			checkCertificateSignature(t, tc, issuer)
			for _, der := range tc.Keys {
				checkPublishedPrivate(t, tc.SPKI, der)
			}
			for j, der := range tc.Invalid {
				if tc.RFC == 9935 && j == 1 {
					t.Run("structural-only", func(t *testing.T) { checkPairwiseMismatch(t, tc.Keys[1], der) })
					continue
				}
				if _, err := x509key.ParsePKCS8PrivateKey(der); !errors.Is(err, pqc.ErrInvalidKey) {
					t.Fatalf("inconsistent key %d: got %v, want ErrInvalidKey", j+1, err)
				}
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

func checkCertificateSignature(t *testing.T, tc publishedExample, issuer []byte) {
	t.Helper()
	cert, err := x509.ParseCertificate(tc.Cert)
	if err != nil || !bytes.Equal(cert.RawSubjectPublicKeyInfo, tc.SPKI) {
		t.Fatalf("certificate SPKI mismatch: %v", err)
	}
	pub, err := x509key.ParsePKIXPublicKey(issuer)
	if err != nil {
		t.Fatal(err)
	}
	switch pk := pub.(type) {
	case *mldsa.PublicKey:
		err = mldsa.Verify(pk, cert.RawTBSCertificate, cert.Signature, nil)
	case *slhdsa.PublicKey:
		err = slhdsa.Verify(pk, cert.RawTBSCertificate, cert.Signature, nil)
	default:
		t.Fatalf("unsupported issuer %T", pk)
	}
	if err != nil {
		t.Fatalf("published certificate signature: %v", err)
	}
}

func checkPublishedPrivate(t *testing.T, spki, der []byte) {
	t.Helper()
	k, err := x509key.ParsePKCS8PrivateKey(der)
	if err != nil {
		t.Fatal(err)
	}
	defer k.(interface{ Destroy() }).Destroy()
	var public any
	switch sk := k.(type) {
	case crypto.Signer:
		public = sk.Public()
	case *mlkem.PrivateKey:
		public = sk.PublicKey()
	default:
		t.Fatalf("unexpected key %T", sk)
	}
	got, err := x509key.MarshalPKIXPublicKey(public)
	if err != nil || !bytes.Equal(got, spki) {
		t.Fatalf("published private key produced wrong SPKI: %v", err)
	}
}

// RFC 9935 C.4.1 #2 passes the documented structural checks but fails
// a separate pairwise consistency check.
func checkPairwiseMismatch(t *testing.T, valid, inconsistent []byte) {
	t.Helper()
	cryptotest.SetGlobalRandom(t, 9935)
	good := parsePublishedMLKEM(t, valid)
	bad := parsePublishedMLKEM(t, inconsistent)
	if !good.PublicKey().Equal(bad.PublicKey()) {
		t.Fatal("RFC 9935 controls must share the same public key")
	}
	ss, ct := good.PublicKey().Encapsulate()
	if len(ct) != mlkem.MLKEM512CiphertextSize {
		t.Fatalf("ciphertext length = %d", len(ct))
	}
	if got, err := good.Decapsulate(ct); err != nil || !bytes.Equal(got, ss) {
		t.Fatalf("valid expanded key failed pairwise check: %v", err)
	}
	if got, err := bad.Decapsulate(ct); err != nil || bytes.Equal(got, ss) {
		t.Fatalf("expected pairwise inconsistency: %v", err)
	}
}

func parsePublishedMLKEM(t *testing.T, der []byte) *mlkem.PrivateKey {
	t.Helper()
	key, err := x509key.ParsePKCS8PrivateKey(der)
	if err != nil {
		t.Fatalf("structural import: %v", err)
	}
	sk, ok := key.(*mlkem.PrivateKey)
	if !ok {
		t.Fatalf("expected ML-KEM key, got %T", key)
	}
	t.Cleanup(sk.Destroy)
	return sk
}
