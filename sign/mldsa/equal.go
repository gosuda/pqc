package mldsa

import (
	"crypto"
	"crypto/subtle"

	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
)

type equalSnapshot struct {
	alive   bool
	hasSeed bool
	seed    [SeedSize]byte
	skRaw   [MLDSA87ExpandedKeySize]byte
	skLen   int32
}

// Equal compares two ML-DSA private keys in constant time without lock-order deadlocks.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil || sk.params != other.params {
		return false
	}
	if sk == other {
		return sk.isAlive()
	}
	spec, err := sk.params.spec()
	if err != nil {
		return false
	}
	var snapA, snapB equalSnapshot
	sk.snapshotForEqual(&snapA)
	other.snapshotForEqual(&snapB)
	eq := compareEqualSnapshots(spec, &snapA, &snapB)
	subtleext.Clear32(&snapA.seed)
	subtleext.ClearBytes(snapA.skRaw[:])
	subtleext.Clear32(&snapB.seed)
	subtleext.ClearBytes(snapB.skRaw[:])
	return eq
}

func ensureExpandedSnapshot(spec paramSpec, snap *equalSnapshot) bool {
	if snap.skLen > 0 {
		return true
	}
	return expandSnapshotForEqual(spec, snap)
}

func compareEqualSnapshots(spec paramSpec, a, b *equalSnapshot) bool {
	if !a.alive || !b.alive {
		return false
	}
	if a.hasSeed && b.hasSeed {
		return subtle.ConstantTimeCompare(a.seed[:], b.seed[:]) == 1
	}
	if !ensureExpandedSnapshot(spec, a) || !ensureExpandedSnapshot(spec, b) {
		return false
	}
	nA, nB := int(a.skLen), int(b.skLen)
	return nA == nB && subtle.ConstantTimeCompare(sliceRange(a.skRaw[:], 0, nA), sliceRange(b.skRaw[:], 0, nB)) == 1
}

func expandSnapshotForEqual(spec paramSpec, snap *equalSnapshot) bool {
	pkSize, skSize := spec.pkSize, spec.skSize
	if !snap.hasSeed || pkSize <= 0 || pkSize > MLDSA87PublicKeySize || skSize <= 0 || skSize > MLDSA87ExpandedKeySize {
		return false
	}
	var pkBuf [MLDSA87PublicKeySize]byte
	pkSlice := pkBuf[:pkSize]
	skSlice := snap.skRaw[:skSize]
	secretmem.Do(func() {
		keyGenInternal(spec, &snap.seed, pkSlice, skSlice)
	})
	subtleext.ClearBytes(pkBuf[:])
	snap.skLen = int32(skSize)
	return true
}

func (sk *PrivateKey) isAlive() bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	_, err := sk.activePublicLocked()
	return err == nil
}

func (sk *PrivateKey) snapshotForEqual(dst *equalSnapshot) {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if _, err := sk.activePublicLocked(); err != nil {
		return
	}
	dst.alive = true
	dst.hasSeed = sk.hasSeed
	if sk.hasSeed {
		dst.seed = sk.seed
	}
	if raw := sk.skBytesLocked(); raw != nil {
		n := copy(dst.skRaw[:], raw)
		dst.skLen = int32(n) //nolint:gosec // n <= MLDSA87ExpandedKeySize (4896)
	}
}
