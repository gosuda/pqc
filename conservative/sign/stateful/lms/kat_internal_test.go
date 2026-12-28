package lms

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

func TestLMSForkDetectionAndMetaDigest(t *testing.T) {
	// 1. Verify fork PID detection aborts signing immediately on an initialized key.
	p := LMSSHA256M32H5W8()
	sk := &PrivateKey{
		params:     p,
		pub:        &PublicKey{params: p, ok: true},
		store:      statefultest.NewMemStateStore(),
		createdPID: -1,
	}
	if _, err := sk.SignContext(context.Background(), []byte("forked")); !errors.Is(err, stateful.ErrForkDetected) {
		t.Fatalf("forked SignContext err = %v, want ErrForkDetected", err)
	}

	// 2. Deterministic internal KAT transcript for META.yml testvectors-sha256 (100 rounds).
	stream := keccak.NewSHAKE256()
	stream.Write([]byte("gosuda.pqc.tv.v1"))
	var lp [2]byte
	binary.BigEndian.PutUint16(lp[:], uint16(len(p.name)&0xFFFF))
	stream.Write(lp[:])
	stream.Write([]byte(p.name))

	h := sha256.New()
	var seed [32]byte
	var I [idSize]byte
	var cRand [32]byte
	var msg [32]byte
	var lp64 [8]byte
	for round := range kemtest.TestVectorIterations {
		stream.Read(seed[:p.m])
		stream.Read(I[:])
		stream.Read(cRand[:p.m])
		stream.Read(msg[:])
		tree, okTree := buildMerkleTree(p, I[:], seed[:p.m])
		if !okTree {
			t.Fatalf("round %d buildMerkleTree failed", round)
		}
		pk := buildPublicKey(p, I[:], tree)
		if pk == nil {
			t.Fatalf("round %d buildPublicKey failed", round)
		}
		sig, okSig := signSingleTree(p, treeMat{id: I[:], seed: seed[:p.m], tree: tree}, uint32(round%32), [2][]byte{cRand[:p.m], msg[:]})
		if !okSig {
			t.Fatalf("round %d signSingleTree failed", round)
		}
		if err := Verify(pk, msg[:], sig); err != nil {
			t.Fatalf("round %d Verify failed: %v", round, err)
		}
		binary.BigEndian.PutUint64(lp64[:], uint64(len(pk.raw)))
		_, _ = h.Write(lp64[:])
		_, _ = h.Write(pk.raw)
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
