// Package stateful defines the atomic StateStore persistence contract, optional
// LeaseRenewer extension, fork detection guard, and single-host crash-safe
// FileStateStore for LMS/HSS and XMSS/XMSS^MT.
package stateful

import (
	"context"
	"errors"
	"time"

	"gosuda.org/pqc/sign/stateful/internal/statecore"
)

// WrapKeySize is the 32-byte key-wrapping key length required for sealed stateful private keys.
const WrapKeySize = statecore.WrapKeySize

// ErrForkDetected is returned when a stateful signer detects that the process PID
// changed after key creation or opening, preventing OTS index reuse after fork().
var ErrForkDetected = errors.New("pqc: stateful signer fork detected")

// ErrInvalidLease is returned when a lease ID does not match the active fencing lease.
var ErrInvalidLease = errors.New("pqc: invalid or fenced stateful lease")

// ErrUnsupportedStateStore is returned on platforms that lack OS-level exclusive file locking.
var ErrUnsupportedStateStore = errors.New("pqc: stateful file store unsupported on this platform")

// ErrLeaseRenewalUnsupported is returned when a StateStore does not implement LeaseRenewer.
var ErrLeaseRenewalUnsupported = errors.New("pqc: stateful lease renewal unsupported by store")

// Reservation represents an atomically persisted, non-reusable leaf index interval [Start, Start+Count).
type Reservation struct {
	Start uint64
	Count uint64
	Epoch uint64
}

// StateStore enforces crash-safe, strictly monotonic OTS leaf-index persistence for
// stateful hash-based signatures (LMS/HSS, XMSS/XMSS^MT).
//
// Implementations must persist nextIndex += count before returning a Reservation.
// If the result is lost or the process crashes after persistence, those indices
// stay spent. Store methods can be called concurrently, including through
// separate handles to the same backing state. An already-cancelled context
// must return its error without changing store state.
//
// Use [gosuda.org/pqc/sign/stateful/statefultest.RunStoreConformance] to exercise
// reservation recovery, fencing, and range splitting against an implementation.
type StateStore interface {
	// Init creates a brand-new key state [startIndex, maxIndex). Returns pqc.ErrStateExists if keyID already exists.
	Init(ctx context.Context, keyID [32]byte, startIndex, maxIndex uint64) error
	// AcquireLease obtains an exclusive fencing lease with a strictly monotonic epoch.
	// It returns pqc.ErrStateNotFound if keyID has not been initialized.
	AcquireLease(ctx context.Context, keyID [32]byte, ttl time.Duration) (leaseID [16]byte, epoch uint64, err error)
	// Reserve validates leaseID and atomically persists nextIndex += count, returning [start, start+count).
	// It returns pqc.ErrStateExhausted without changing state if count is zero or exceeds the remaining range.
	Reserve(ctx context.Context, keyID [32]byte, leaseID [16]byte, count uint64) (Reservation, error)
	// SplitRange atomically shrinks parent maxIndex by splitCount and initializes childKeyID over [newParentMax, oldParentMax).
	SplitRange(ctx context.Context, parentKeyID [32]byte, leaseID [16]byte, childKeyID [32]byte, splitCount uint64) (childStart, childMax uint64, err error)
	// Current returns the currently persisted (nextIndex, maxIndex) for keyID.
	// It returns pqc.ErrStateNotFound if keyID has not been initialized.
	Current(ctx context.Context, keyID [32]byte) (nextIndex, maxIndex uint64, err error)
}

// LeaseRenewer is an optional extension interface for StateStore implementations that support
// extending an active fencing lease without rotating the lease identifier or silently fencing peers.
// An already-cancelled context must return its error without changing the lease.
type LeaseRenewer interface {
	RenewLease(ctx context.Context, keyID [32]byte, leaseID [16]byte, ttl time.Duration) (epoch uint64, err error)
}

// CheckFork returns ErrForkDetected if the current process PID differs from createdPID.
func CheckFork(createdPID int64) error {
	if statecore.ForkDetected(createdPID) {
		return ErrForkDetected
	}
	return nil
}
