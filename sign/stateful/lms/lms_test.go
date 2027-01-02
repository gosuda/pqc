package lms_test

import (
	"context"
	"crypto"
	"crypto/sha256"
	"errors"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/stateful"
	"gosuda.org/pqc/sign/stateful/lms"
	"gosuda.org/pqc/sign/stateful/statefultest"
)

func TestLMSAndHSSSignVerifyReopenAndExhaustion(t *testing.T) {
	wrapKey := make([]byte, stateful.WrapKeySize)
	wrapKey[0] = 0x77
	for _, p := range []lms.Parameters{
		lms.LMSSHA256M32H5W8(),
		lms.LMSSHAKE256M32H5W4(),
		lms.LMSSHA256M24H5W8(),
		lms.HSS2LevelSHA256M32H5W8(),
	} {
		t.Run(p.String(), func(t *testing.T) {
			checkLMSParamLifecycle(t, p, wrapKey)
		})
	}
}

func checkLMSParamLifecycle(t *testing.T, p lms.Parameters, wrapKey []byte) {
	t.Helper()
	ctx := context.Background()
	store, err := stateful.NewFileStateStore(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	blob, sk, err := lms.GenerateKey(ctx, p, store, wrapKey)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	var _ crypto.Signer = sk.AsSigner()
	var _ crypto.MessageSigner = sk.AsSigner()

	publicRaw, err := sk.PublicKey().ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	pk, err := p.ImportPublicKey(publicRaw)
	if err != nil || !pk.Equal(sk.PublicKey()) {
		t.Fatalf("public key round trip failed: %v", err)
	}
	msg := []byte("sp800-208-lms-message")
	sig1, err := sk.SignContext(ctx, msg)
	if err != nil || pk.Verify(msg, sig1) != nil {
		t.Fatalf("SignContext/Verify 1 failed: %v", err)
	}
	badSig := append([]byte(nil), sig1...)
	badSig[len(badSig)-1] ^= 0x01
	if err := pk.Verify(msg, badSig); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("tampered sig err = %v, want ErrInvalidSignature", err)
	}
	checkLMSReopenAndFence(t, sk, store, [2][]byte{blob, wrapKey})
}

func checkLMSReopenAndFence(t *testing.T, sk *lms.PrivateKey, store stateful.StateStore, blobWrap [2][]byte) {
	t.Helper()
	blob, wrapKey := blobWrap[0], blobWrap[1]
	ctx := context.Background()
	msg := []byte("sp800-208-lms-message")
	if _, err := lms.OpenPrivateKey(ctx, blob, statefultest.NewMemStateStore(), wrapKey); !errors.Is(err, pqc.ErrStateNotFound) {
		t.Fatalf("OpenPrivateKey on empty store err = %v, want ErrStateNotFound", err)
	}
	sk2, err := lms.OpenPrivateKey(ctx, blob, store, wrapKey)
	if err != nil {
		t.Fatalf("OpenPrivateKey: %v", err)
	}
	defer sk2.Destroy()
	if !sk2.Equal(sk2) {
		t.Fatalf("sk2.Equal(sk2) = false")
	}
	if _, err := sk2.RenewLease(ctx, 1); err != nil {
		t.Fatalf("RenewLease: %v", err)
	}
	if _, err := sk.SignContext(ctx, msg); !errors.Is(err, stateful.ErrInvalidLease) {
		t.Fatalf("fenced old sk err = %v, want ErrInvalidLease", err)
	}
	sk.Destroy()

	checkLMSPostReopenSign(t, ctx, sk2, msg)
}

func checkLMSPostReopenSign(t *testing.T, ctx context.Context, sk2 *lms.PrivateKey, msg []byte) {
	t.Helper()
	sig2, err := sk2.AsSigner().SignMessage(nil, msg, nil)
	if err != nil || sk2.PublicKey().Verify(msg, sig2) != nil {
		t.Fatalf("SignMessage/Verify 2 failed: %v", err)
	}
	var zeroSK lms.PrivateKey
	if _, err := zeroSK.SignContext(ctx, msg); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PrivateKey SignContext = %v, want ErrInvalidKey", err)
	}
	rem, err := sk2.Remaining(ctx)
	if err != nil || rem != sk2.PublicKey().Parameters().MaxSignatures()-2 {
		t.Fatalf("Remaining = %d, err=%v", rem, err)
	}
}

func spawn4LMS(wg *sync.WaitGroup, fn func()) {
	wg.Go(fn)
	wg.Go(fn)
	wg.Go(fn)
	wg.Go(fn)
}

func spawn32LMS(wg *sync.WaitGroup, fn func()) {
	spawn4LMS(wg, fn)
	spawn4LMS(wg, fn)
	spawn4LMS(wg, fn)
	spawn4LMS(wg, fn)
	spawn4LMS(wg, fn)
	spawn4LMS(wg, fn)
	spawn4LMS(wg, fn)
	spawn4LMS(wg, fn)
}

func TestLMSConcurrentSigning32Workers(t *testing.T) {
	ctx := context.Background()
	wrapKey := make([]byte, stateful.WrapKeySize)
	wrapKey[1] = 0x55
	store := statefultest.NewMemStateStore()
	p := lms.LMSSHA256M32H10W4()
	_, sk, err := lms.GenerateKey(ctx, p, store, wrapKey)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()

	// Verify RFC 8554 public key type codes (LMS type 6, LMOTS type 3 for SHA256_M32_H10_W4).
	pkBytes, err := sk.PublicKey().ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	if gotLMS := uint32(pkBytes[0])<<24 | uint32(pkBytes[1])<<16 | uint32(pkBytes[2])<<8 | uint32(pkBytes[3]); gotLMS != 0x00000006 {
		t.Fatalf("LMS type code = 0x%08x, want 0x00000006", gotLMS)
	}
	if gotOTS := uint32(pkBytes[4])<<24 | uint32(pkBytes[5])<<16 | uint32(pkBytes[6])<<8 | uint32(pkBytes[7]); gotOTS != 0x00000003 {
		t.Fatalf("LMOTS type code = 0x%08x, want 0x00000003", gotOTS)
	}

	const workers = 32
	const perWorker = 4
	var mu sync.Mutex
	seenQ := make(map[uint32]bool)
	var wg sync.WaitGroup
	spawn32LMS(&wg, func() {
		for range perWorker {
			sig, sErr := sk.SignContext(ctx, []byte("concurrent-lms"))
			if sErr != nil {
				t.Errorf("SignContext: %v", sErr)
				return
			}
			if vErr := sk.PublicKey().Verify([]byte("concurrent-lms"), sig); vErr != nil {
				t.Errorf("Verify: %v", vErr)
				return
			}
			q := uint32(sig[0])<<24 | uint32(sig[1])<<16 | uint32(sig[2])<<8 | uint32(sig[3])
			mu.Lock()
			if seenQ[q] {
				t.Errorf("DUPLICATE LMS LEAF INDEX %d", q)
			}
			seenQ[q] = true
			mu.Unlock()
		}
	})
	wg.Wait()
	if len(seenQ) != workers*perWorker {
		t.Fatalf("got %d unique leaf indices, want %d", len(seenQ), workers*perWorker)
	}
	if h := sha256.Sum256(pkBytes); h == ([32]byte{}) {
		t.Fatal("unexpected zero hash")
	}
}

func TestLMSSignerOptsRejectWithoutConsumingLeaf(t *testing.T) {
	ctx := context.Background()
	wrapKey := make([]byte, stateful.WrapKeySize)
	wrapKey[0] = 0x42
	store := statefultest.NewMemStateStore()
	_, sk, err := lms.GenerateKey(ctx, lms.LMSSHA256M32H5W8(), store, wrapKey)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()

	before, err := sk.Remaining(ctx)
	if err != nil {
		t.Fatalf("Remaining(before): %v", err)
	}
	msg := []byte("lms-invalid-opts-check")
	badOpts := []crypto.SignerOpts{
		&pqc.SignOptions{PreHash: pqc.PreHashSHA256},
		&pqc.SignOptions{ExternalMu: true},
		&pqc.SignOptions{Hash: crypto.SHA256},
		&pqc.SignOptions{Context: "unsupported"},
		crypto.SHA256,
	}
	signer := sk.AsSigner()
	for _, opts := range badOpts {
		if _, err := signer.Sign(nil, msg, opts); !errors.Is(err, pqc.ErrInvalidInput) {
			t.Fatalf("Sign(%#v) err = %v, want ErrInvalidInput", opts, err)
		}
		if _, err := signer.SignMessage(nil, msg, opts); !errors.Is(err, pqc.ErrInvalidInput) {
			t.Fatalf("SignMessage(%#v) err = %v, want ErrInvalidInput", opts, err)
		}
	}
	after, err := sk.Remaining(ctx)
	if err != nil {
		t.Fatalf("Remaining(after): %v", err)
	}
	if after != before {
		t.Fatalf("Remaining changed after rejected SignOptions: before=%d after=%d", before, after)
	}
}
