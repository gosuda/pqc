// Package stateful defines the atomic StateStore persistence contract, Gobra-verified
// monotonic reservation state machine, fork detection guard, authenticated sealed key
// blobs, and single-host crash-safe FileStateStore for LMS/HSS and XMSS/XMSS^MT.
package stateful

import (
	"context"
	"encoding/binary"
	"errors"
	"os"
	"time"
)

// ErrForkDetected is returned when a stateful signer detects that the process PID
// changed after key creation or opening, preventing OTS index reuse after fork().
var ErrForkDetected = errors.New("pqc: stateful signer fork detected")

// ErrInvalidLease is returned when a lease ID does not match the active fencing lease.
var ErrInvalidLease = errors.New("pqc: invalid or fenced stateful lease")

// Reservation represents an atomically persisted, non-reusable leaf index interval [Start, Start+Count).
type Reservation struct {
	Start uint64
	Count uint64
	Epoch uint64
}

// StateStore enforces crash-safe, strictly monotonic OTS leaf-index persistence for
// stateful hash-based signatures (LMS/HSS, XMSS/XMSS^MT).
//
// Implementations must persist nextIndex += count BEFORE returning a Reservation so
// any crash after persistence permanently burns the reserved index rather than reusing it.
type StateStore interface {
	// Init creates a brand-new key state [startIndex, maxIndex). Returns pqc.ErrStateExists if keyID already exists.
	Init(ctx context.Context, keyID [32]byte, startIndex, maxIndex uint64) error
	// AcquireLease obtains an exclusive fencing lease with a strictly monotonic epoch.
	AcquireLease(ctx context.Context, keyID [32]byte, ttl time.Duration) (leaseID [16]byte, epoch uint64, err error)
	// Reserve validates leaseID and atomically persists nextIndex += count, returning [start, start+count).
	Reserve(ctx context.Context, keyID [32]byte, leaseID [16]byte, count uint64) (Reservation, error)
	// SplitRange atomically shrinks parent maxIndex by splitCount and initializes childKeyID over [newParentMax, oldParentMax).
	SplitRange(ctx context.Context, parentKeyID [32]byte, leaseID [16]byte, childKeyID [32]byte, splitCount uint64) (childStart, childMax uint64, err error)
	// Current returns the currently persisted (nextIndex, maxIndex) for keyID.
	Current(ctx context.Context, keyID [32]byte) (nextIndex, maxIndex uint64, err error)
}

// CheckFork returns ErrForkDetected if the current process PID differs from createdPID.
func CheckFork(createdPID int64) error {
	if int64(os.Getpid()) != createdPID {
		return ErrForkDetected
	}
	return nil
}

// LeaseToPair unpacks a 16-byte lease identifier into two uint64 halves for reservation_core.
func LeaseToPair(leaseID [16]byte) (lo, hi uint64) {
	return binary.LittleEndian.Uint64(leaseID[:8]), binary.LittleEndian.Uint64(leaseID[8:])
}
