package mlkem_test

import (
	"bytes"
	"crypto"
	"crypto/fips140"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/mlkem"
)

func TestMLKEMStandardAdaptersBorrowKey(t *testing.T) {
	for _, p := range []mlkem.Parameters{mlkem.MLKEM512(), mlkem.MLKEM768(), mlkem.MLKEM1024()} {
		t.Run(p.String(), func(t *testing.T) { checkStandardAdapters(t, p) })
	}
}

func checkFIPSLocalAdapterPolicy(t *testing.T, sk *mlkem.PrivateKey) {
	t.Helper()
	pk := sk.PublicKey()
	enc, err := pk.AsEncapsulator()
	if enc != nil || !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("FIPS local encapsulator conversion must fail closed: %v", err)
	}
	if sk.AsDecapsulator() != nil {
		t.Fatal("local decapsulator requires an available encapsulator")
	}
	ss, ct := encapsulateMLKEM(t, pk)
	if got, err := sk.Decapsulate(ct); err != nil || !bytes.Equal(got, ss) {
		t.Fatalf("FIPS on must still allow native ML-KEM-512: %v", err)
	}
}

func checkStandardAdapters(t *testing.T, p mlkem.Parameters) {
	t.Helper()
	sk, err := mlkem.GenerateKey(p)
	if verifyMLKEMStrictLocalDenied(t, p, sk, err) {
		return
	}
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	// Native ML-KEM-512 only requires non-enforcement. The error-free adapter
	// must be safe in every goroutine and requires the module to be off.
	if p == mlkem.MLKEM512() && fips140.Enabled() {
		checkFIPSLocalAdapterPolicy(t, sk)
		return
	}
	checkMLKEMAdapterUse(t, sk)
}

func checkMLKEMAdapterUse(t *testing.T, sk *mlkem.PrivateKey) {
	t.Helper()
	pk := sk.PublicKey()
	enc, err := pk.AsEncapsulator()
	if err != nil {
		t.Fatal(err)
	}
	dec := sk.AsDecapsulator()
	raw := exportMLKEMPublic(t, pk)
	if !bytes.Equal(enc.Bytes(), raw) || !bytes.Equal(dec.Encapsulator().Bytes(), raw) {
		t.Fatal("adapter changed encapsulation key encoding")
	}
	stdSS, stdCT := enc.Encapsulate()
	if got, err := sk.Decapsulate(stdCT); err != nil || !bytes.Equal(stdSS, got) {
		t.Fatalf("standard encapsulation, native decapsulation: %v", err)
	}
	ss, ct := encapsulateMLKEM(t, pk)
	if got, err := dec.Decapsulate(ct); err != nil || !bytes.Equal(ss, got) {
		t.Fatalf("native encapsulation, standard decapsulation: %v", err)
	}
	checkOverlappingDecapsulation(t, sk, ss, ct)
	sk.Destroy()
	checkDestroyedAdapter(t, sk, dec, ct)
}

func checkDestroyedAdapter(t *testing.T, sk *mlkem.PrivateKey, dec crypto.Decapsulator, ct []byte) {
	t.Helper()
	if got, err := dec.Decapsulate(ct); got != nil || !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("adapter outlived destroyed key: %v", err)
	}
	if support := sk.Support(pqc.OpDecapsulate); support.Allowed || !errors.Is(support.Reason, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed key Support: %+v", support)
	}
}

func checkOverlappingDecapsulation(t *testing.T, sk *mlkem.PrivateKey, want, ct []byte) {
	t.Helper()
	for _, offset := range []int{0, 1} {
		buf := bytes.Clone(ct)
		out := buf[offset : offset+mlkem.SharedKeySize]
		if err := sk.DecapsulateTo(out, buf); err != nil || !bytes.Equal(want, out) {
			t.Fatalf("offset %d decapsulation: %v", offset, err)
		}
		if !bytes.Equal(buf[:offset], ct[:offset]) || !bytes.Equal(buf[offset+len(out):], ct[offset+len(out):]) {
			t.Fatalf("offset %d decapsulation overwrote bytes outside output", offset)
		}
	}
}

type mlkemProvider struct {
	failed []byte
	calls  int
	err    error
}

func (r *mlkemProvider) GenerateRandom(dst []byte) error {
	r.calls++
	for i := range dst {
		dst[i] = byte(i + 1)
		if r.err != nil {
			r.failed = dst
			return r.err
		}
	}
	return nil
}

func TestMLKEMProviderAndSupport(t *testing.T) {
	p := mlkem.MLKEM768()
	sk, err := mlkem.GenerateKey(p)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.PublicKey()
	failure := errors.New("entropy failed")
	provider := &mlkemProvider{err: failure}
	if fips140.Enforced() {
		checkStrictMLKEMPolicy(t, pk, provider)
		return
	}
	var typedNil *mlkemProvider
	if key, err := mlkem.GenerateKeyWithRNG(p, typedNil); key != nil || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("GenerateKeyWithRNG typed nil: %v", err)
	}
	if key, err := mlkem.GenerateKeyWithRNG(p, provider); key != nil || !errors.Is(err, failure) || !errors.Is(err, pqc.ErrEntropyUnavailable) || provider.calls != 1 {
		t.Fatalf("GenerateKeyWithRNG entropy failure: %v, calls %d", err, provider.calls)
	}
	checkProviderWipe(t, provider)
	provider.calls = 0
	checkMLKEMProviderEncap(t, sk, provider)
	checkMLKEMProviderKeyGen(t, p)
}

func checkStrictMLKEMPolicy(t *testing.T, pk *mlkem.PublicKey, provider *mlkemProvider) {
	t.Helper()
	if got, err := mlkem.GenerateKeyWithRNG(pk.Parameters(), provider); got != nil || !errors.Is(err, pqc.ErrPolicyViolation) || provider.calls != 0 {
		t.Fatalf("strict provider key generation: %v", err)
	}
	if ss, ct, err := pk.EncapsulateWithRNG(provider); ss != nil || ct != nil || !errors.Is(err, pqc.ErrPolicyViolation) || provider.calls != 0 {
		t.Fatalf("strict provider encapsulation: %v, calls %d", err, provider.calls)
	}
	checkStrictLocalMLKEMKey(t)
}

func checkStrictLocalMLKEMKey(t *testing.T) {
	t.Helper()
	p := mlkem.MLKEM512()
	local, err := p.ImportPublicKey(make([]byte, p.PublicKeySize()))
	if err != nil {
		t.Fatalf("structural import denied: %v", err)
	}
	if support := local.Support(pqc.OpEncapsulate); support.Allowed || !errors.Is(support.Reason, pqc.ErrPolicyViolation) {
		t.Fatalf("strict local encapsulation Support: %+v", support)
	}
	checkStrictLocalEncapsulation(t, local)
}

func checkStrictLocalEncapsulation(t *testing.T, local *mlkem.PublicKey) {
	t.Helper()
	if ss, ct, err := local.Encapsulate(); ss != nil || ct != nil || !errors.Is(err, pqc.ErrPolicyViolation) {
		t.Fatalf("strict local encapsulation: %v", err)
	}
	if enc, err := local.AsEncapsulator(); enc != nil || !errors.Is(err, pqc.ErrPolicyViolation) {
		t.Fatalf("strict local standard adapter: %v", err)
	}
}

func checkMLKEMProviderEncap(t *testing.T, sk *mlkem.PrivateKey, provider *mlkemProvider) {
	t.Helper()
	pk := sk.PublicKey()
	if ss, ct, err := pk.EncapsulateWithRNG((*mlkemProvider)(nil)); ss != nil || ct != nil || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("EncapsulateWithRNG typed nil: %v", err)
	}
	checkMLKEMEncapProviderFailure(t, pk, provider)
	if !fips140.Enabled() {
		checkMLKEMEncapProviderSuccess(t, sk, provider)
	}
}

func checkMLKEMEncapProviderFailure(t *testing.T, pk *mlkem.PublicKey, provider *mlkemProvider) {
	t.Helper()
	ss, ct, err := pk.EncapsulateWithRNG(provider)
	if ss != nil || ct != nil {
		t.Fatal("failed provider encapsulation returned output")
	}
	if fips140.Enabled() {
		if !errors.Is(err, pqc.ErrUnsupportedSuite) || provider.calls != 0 {
			t.Fatalf("standard backend provider encapsulation: %v, calls %d", err, provider.calls)
		}
		return
	}
	checkProviderWipe(t, provider)
	if !errors.Is(err, provider.err) || !errors.Is(err, pqc.ErrEntropyUnavailable) || provider.calls != 1 {
		t.Fatalf("provider encapsulation failure: %v, calls %d", err, provider.calls)
	}
}

func checkMLKEMEncapProviderSuccess(t *testing.T, sk *mlkem.PrivateKey, provider *mlkemProvider) {
	t.Helper()
	provider.err = nil
	ss, ct, err := sk.PublicKey().EncapsulateWithRNG(provider)
	if err != nil || provider.calls != 2 {
		t.Fatalf("provider encapsulation: %v, calls %d", err, provider.calls)
	}
	if got, err := sk.Decapsulate(ct); err != nil || !bytes.Equal(got, ss) {
		t.Fatalf("provider encapsulation failed to decapsulate: %v", err)
	}
}

func checkMLKEMProviderKeyGen(t *testing.T, p mlkem.Parameters) {
	t.Helper()
	provider := &mlkemProvider{}
	sk, err := mlkem.GenerateKeyWithRNG(p, provider)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	seed, err := sk.ExportSeed()
	if err != nil || provider.calls != 1 {
		t.Fatalf("provider key generation output: %v, calls %d", err, provider.calls)
	}
	for i, b := range seed {
		if b != byte(i+1) {
			t.Fatalf("seed byte %d does not match entropy", i)
		}
	}
	_, _ = encapsulateMLKEM(t, sk.PublicKey())
	if provider.calls != 1 {
		t.Fatal("the key retained its generation provider")
	}
}

func TestOversizedOutputIsUntouched(t *testing.T) {
	sk, err := mlkem.GenerateKey(mlkem.MLKEM768())
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.PublicKey()
	ss, ct, err := pk.Encapsulate()
	if err != nil {
		t.Fatal(err)
	}
	defer clear(ss)
	large := bytes.Repeat([]byte{0x63}, len(ss)+1)
	copyOfCT := bytes.Clone(ct)
	if err := pk.EncapsulateTo(large, ct); !errors.Is(err, pqc.ErrShortBuffer) || !bytes.Equal(ct, copyOfCT) {
		t.Fatalf("oversized encapsulation destination: %v", err)
	}
	if err := sk.DecapsulateTo(large, ct); !errors.Is(err, pqc.ErrShortBuffer) || !bytes.Equal(large, bytes.Repeat([]byte{0x63}, len(large))) {
		t.Fatalf("oversized decapsulation destination: %v", err)
	}
}

func checkProviderWipe(t *testing.T, p *mlkemProvider) {
	t.Helper()
	if len(p.failed) == 0 || !bytes.Equal(p.failed, make([]byte, len(p.failed))) {
		t.Fatal("partly filled provider output not wiped")
	}
	p.failed = nil
}
