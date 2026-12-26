package lms

import (
	"context"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"testing"

	"gosuda.org/pqc/conservative/internal/keccak"
	"gosuda.org/pqc/conservative/kem/kemtest"
	"gosuda.org/pqc/conservative/sign/stateful"
)

func TestLMSForkDetectionAndMetaDigest(t *testing.T) {
	// 1. Verify fork PID detection aborts signing immediately.
	sk := &PrivateKey{createdPID: -1}
	if _, err := sk.SignContext(context.Background(), []byte("forked")); !errors.Is(err, stateful.ErrForkDetected) {
		t.Fatalf("forked SignContext err = %v, want ErrForkDetected", err)
	}

	// 2. Deterministic internal KAT transcript for META.yml testvectors-sha256 (100 rounds).
	p := LMSSHA256M32H5W8()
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
		tree := buildMerkleTree(p, I[:], seed[:p.m])
		pk := buildPublicKey(p, I[:], tree)
		sig := signSingleTree(p, treeMat{id: I[:], seed: seed[:p.m], tree: tree}, uint32(round%32), [2][]byte{cRand[:p.m], msg[:]})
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
