package xmss_test

import (
	"context"
	"crypto"
	"errors"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/stateful"
	"gosuda.org/pqc/sign/stateful/statefultest"
	"gosuda.org/pqc/sign/stateful/xmss"
)

func TestXMSSAndXMSSMTRoundTripReopenAndFencing(t *testing.T) {
	wrapKey := make([]byte, stateful.WrapKeySize)
	wrapKey[0] = 0x99
	for _, p := range []xmss.Parameters{
		xmss.XMSSSHA2_10_256(),
		xmss.XMSSSHAKE256_10_256(),
		xmss.XMSSMTSHA2_20_4_256(),
		xmss.XMSSMTSHAKE256_20_4_256(),
	} {
		t.Run(p.String(), func(t *testing.T) {
			checkXMSSParamLifecycle(t, p, wrapKey)
		})
	}
}

func checkXMSSParamLifecycle(t *testing.T, p xmss.Parameters, wrapKey []byte) {
	t.Helper()
	ctx := context.Background()
	store, err := stateful.NewFileStateStore(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	blob, sk, err := xmss.GenerateKey(ctx, p, store, wrapKey)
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
	msg := []byte("sp800-208-xmss-message")
	sig1, err := sk.SignContext(ctx, msg)
	if err != nil || pk.Verify(msg, sig1) != nil {
		t.Fatalf("SignContext/Verify 1 failed: %v", err)
	}
	badSig := append([]byte(nil), sig1...)
	badSig[len(badSig)-1] ^= 0x01
	if err := pk.Verify(msg, badSig); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("tampered sig err = %v, want ErrInvalidSignature", err)
	}
	checkXMSSReopenAndFence(t, sk, store, [2][]byte{blob, wrapKey})
}

func checkXMSSReopenAndFence(t *testing.T, sk *xmss.PrivateKey, store stateful.StateStore, blobWrap [2][]byte) {
	t.Helper()
	blob, wrapKey := blobWrap[0], blobWrap[1]
	ctx := context.Background()
	msg := []byte("sp800-208-xmss-message")
	if _, err := xmss.OpenPrivateKey(ctx, blob, statefultest.NewMemStateStore(), wrapKey); !errors.Is(err, pqc.ErrStateNotFound) {
		t.Fatalf("OpenPrivateKey on empty store err = %v, want ErrStateNotFound", err)
	}
	sk2, err := xmss.OpenPrivateKey(ctx, blob, store, wrapKey)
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

	checkXMSSPostReopenSign(t, ctx, sk2, msg)
}

func checkXMSSPostReopenSign(t *testing.T, ctx context.Context, sk2 *xmss.PrivateKey, msg []byte) {
	t.Helper()
	sig2, err := sk2.AsSigner().SignMessage(nil, msg, nil)
	if err != nil || sk2.PublicKey().Verify(msg, sig2) != nil {
		t.Fatalf("SignMessage/Verify 2 failed: %v", err)
	}
	var zeroSK xmss.PrivateKey
	if _, err := zeroSK.SignContext(ctx, msg); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PrivateKey SignContext = %v, want ErrInvalidKey", err)
	}
	rem, err := sk2.Remaining(ctx)
	if err != nil || rem != sk2.PublicKey().Parameters().MaxSignatures()-2 {
		t.Fatalf("Remaining = %d, err=%v", rem, err)
	}
}

func spawn4XMSS(wg *sync.WaitGroup, fn func()) {
	wg.Go(fn)
	wg.Go(fn)
	wg.Go(fn)
	wg.Go(fn)
}

func spawn16XMSS(wg *sync.WaitGroup, fn func()) {
	spawn4XMSS(wg, fn)
	spawn4XMSS(wg, fn)
	spawn4XMSS(wg, fn)
	spawn4XMSS(wg, fn)
}

func spawn64XMSS(wg *sync.WaitGroup, fn func()) {
	spawn16XMSS(wg, fn)
	spawn16XMSS(wg, fn)
	spawn16XMSS(wg, fn)
	spawn16XMSS(wg, fn)
}

func TestXMSSMTConcurrent64GoroutinesZeroDuplicates(t *testing.T) {
	ctx := context.Background()
	wrapKey := make([]byte, stateful.WrapKeySize)
	wrapKey[2] = 0x33
	store := statefultest.NewMemStateStore()
	p := xmss.XMSSMTSHA2_20_4_256()
	_, sk, err := xmss.GenerateKey(ctx, p, store, wrapKey)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()

	const workers = 64
	var mu sync.Mutex
	seen := make(map[uint32]bool)
	var wg sync.WaitGroup
	spawn64XMSS(&wg, func() {
		sig, sErr := sk.SignContext(ctx, []byte("xmssmt-concurrent"))
		if sErr != nil {
			t.Errorf("SignContext: %v", sErr)
			return
		}
		if vErr := sk.PublicKey().Verify([]byte("xmssmt-concurrent"), sig); vErr != nil {
			t.Errorf("Verify: %v", vErr)
			return
		}
		idx := uint32(sig[0])<<16 | uint32(sig[1])<<8 | uint32(sig[2])
		mu.Lock()
		if seen[idx] {
			t.Errorf("DUPLICATE XMSSMT LEAF INDEX %d", idx)
		}
		seen[idx] = true
		mu.Unlock()
	})
	wg.Wait()
	if len(seen) != workers {
		t.Fatalf("got %d unique indices, want %d", len(seen), workers)
	}
	if sk.KeyID() == ([32]byte{}) {
		t.Fatal("KeyID() returned zero")
	}
}

func TestXMSSSP800208OIDs(t *testing.T) {
	ctx := context.Background()
	wrapKey := make([]byte, stateful.WrapKeySize)
	wrapKey[0] = 0xAA
	cases := []struct {
		params  xmss.Parameters
		wantOID uint32
	}{
		{xmss.XMSSSHA2_10_256(), 0x00000001},
		{xmss.XMSSSHAKE_10_256(), 0x00000007},
		{xmss.XMSSSHAKE256_10_256(), 0x00000010},
		{xmss.XMSSMTSHA2_20_4_256(), 0x00000002},
		{xmss.XMSSMTSHAKE256_20_4_256(), 0x0000002A},
	}
	for _, tc := range cases {
		store := statefultest.NewMemStateStore()
		_, sk, err := xmss.GenerateKey(ctx, tc.params, store, wrapKey)
		if err != nil {
			t.Fatalf("%s GenerateKey: %v", tc.params, err)
		}
		pkBytes, err := sk.PublicKey().ExportRaw()
		if err != nil {
			t.Fatal(err)
		}
		gotOID := uint32(pkBytes[0])<<24 | uint32(pkBytes[1])<<16 | uint32(pkBytes[2])<<8 | uint32(pkBytes[3])
		if gotOID != tc.wantOID {
			t.Fatalf("%s OID = 0x%08x, want 0x%08x", tc.params, gotOID, tc.wantOID)
		}
		sk.Destroy()
	}
}

func TestXMSSSignerOptsRejectWithoutConsumingLeaf(t *testing.T) {
	ctx := context.Background()
	wrapKey := make([]byte, stateful.WrapKeySize)
	wrapKey[0] = 0x43
	store := statefultest.NewMemStateStore()
	_, sk, err := xmss.GenerateKey(ctx, xmss.XMSSSHA2_10_256(), store, wrapKey)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()

	before, err := sk.Remaining(ctx)
	if err != nil {
		t.Fatalf("Remaining(before): %v", err)
	}
	msg := []byte("xmss-invalid-opts-check")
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
