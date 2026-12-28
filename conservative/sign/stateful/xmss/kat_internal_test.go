package xmss

import (
	"context"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"testing"

	"gosuda.org/pqc/conservative/internal/keccak"
	"gosuda.org/pqc/conservative/internal/kemtest"
	"gosuda.org/pqc/conservative/sign/stateful"
	"gosuda.org/pqc/conservative/sign/stateful/statefultest"
)

func TestXMSSForkDetectionAndMetaDigest(t *testing.T) {
	// 1. Verify fork PID detection aborts signing immediately on an initialized key.
	p := XMSSSHA2_10_256()
	sk := &PrivateKey{
		params:     p,
		pub:        &PublicKey{params: p, ok: true},
		store:      statefultest.NewMemStateStore(),
		createdPID: -1,
	}
	if _, err := sk.SignContext(context.Background(), []byte("forked")); !errors.Is(err, stateful.ErrForkDetected) {
		t.Fatalf("forked SignContext err = %v, want ErrForkDetected", err)
	}

	// 2. Deterministic internal KAT transcript for META.yml testvectors-sha256 (100 signatures on deterministic key).
	stream := keccak.NewSHAKE256()
	stream.Write([]byte("gosuda.pqc.tv.v1"))
	var lp [2]byte
	binary.BigEndian.PutUint16(lp[:], uint16(len(p.name)&0xFFFF))
	stream.Write(lp[:])
	stream.Write([]byte(p.name))

	var skSeed, skPRF, pubSeed [32]byte
	stream.Read(skSeed[:])
	stream.Read(skPRF[:])
	stream.Read(pubSeed[:])

	kctx := xmssCtx{p: p, skSeed: &skSeed, pubSeed: &pubSeed}
	topTree := kctx.buildSubtree(0, 0)
	pub := &PublicKey{params: p, root: topTree[1], pubSeed: pubSeed, ok: true}
	binary.BigEndian.PutUint32(pub.raw[0:4], p.oid)
	copy(pub.raw[4:36], pub.root[:])
	copy(pub.raw[36:68], pub.pubSeed[:])
	key := xmssSignKey{p: p, skSeed: &skSeed, skPRF: &skPRF, pub: pub, topTree: topTree}

	h := sha256.New()
	var msg [32]byte
	var lp64 [8]byte
	for round := range kemtest.TestVectorIterations {
		stream.Read(msg[:])
		sig, err := signAtIndex(key, uint64(round), msg[:])
		if err != nil {
			t.Fatalf("round %d signAtIndex failed: %v", round, err)
		}
		if err := Verify(pub, msg[:], sig); err != nil {
			t.Fatalf("round %d Verify failed: %v", round, err)
		}
		binary.BigEndian.PutUint64(lp64[:], uint64(len(pub.raw)))
		_, _ = h.Write(lp64[:])
		_, _ = h.Write(pub.raw[:])
		binary.BigEndian.PutUint64(lp64[:], uint64(len(sig)))
		_, _ = h.Write(lp64[:])
		_, _ = h.Write(sig)
	}
	stream.Zeroize()
	var digest [32]byte
	copy(digest[:], h.Sum(nil))
	if err := kemtest.VerifyMetaDigest("META.yml", digest); err != nil {
		t.Fatal(err)
	}
}
