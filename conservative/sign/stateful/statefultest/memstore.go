// Package statefultest provides in-memory and fault-injecting StateStore implementations
// strictly isolated from production stateful signing packages.
package statefultest

import (
	"context"
	"crypto/rand"
	"errors"
	"sync"
	"time"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/sign/stateful"
	"gosuda.org/pqc/conservative/sign/stateful/internal/statecore"
)

// ErrInjectedIO is returned by FaultStateStore to simulate storage crashes before, during, or after persistence.
var ErrInjectedIO = errors.New("statefultest: injected I/O fault")

// FaultMode selects when FaultStateStore fails a Reserve or SplitRange call.
type FaultMode uint8

const (
	// FaultNone disables fault injection.
	FaultNone FaultMode = iota
	// FaultPrePersist fails before modifying durable state.
	FaultPrePersist
	// FaultPostPersist commits durable state (burning the index) and then fails the RPC.
	FaultPostPersist
)

// MemStateStore is a concurrency-safe in-memory StateStore for tests only.
type MemStateStore struct {
	mu sync.Mutex
	// +checklocks:mu
	states map[[32]byte]statecore.RangeState
}

// NewMemStateStore returns an empty MemStateStore.
func NewMemStateStore() *MemStateStore {
	return &MemStateStore{states: make(map[[32]byte]statecore.RangeState)}
}

// Init creates a new key range entry in memory.
func (m *MemStateStore) Init(ctx context.Context, keyID [32]byte, startIndex, maxIndex uint64) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	st, ok := statecore.InitRangeState(startIndex, maxIndex)
	if !ok {
		return pqc.ErrInvalidInput
	}
	m.mu.Lock()
	defer m.mu.Unlock()
	if _, exists := m.states[keyID]; exists {
		return pqc.ErrStateExists
	}
	m.states[keyID] = st
	return nil
}

// AcquireLease issues a new monotonic fencing lease.
func (m *MemStateStore) AcquireLease(ctx context.Context, keyID [32]byte, ttl time.Duration) (leaseID [16]byte, epoch uint64, err error) {
	if err := ctx.Err(); err != nil {
		return leaseID, 0, err
	}
	if ttl < 0 {
		return leaseID, 0, pqc.ErrInvalidInput
	}
	_, _ = rand.Read(leaseID[:])
	lo, hi := statecore.LeaseToPair(leaseID)

	m.mu.Lock()
	defer m.mu.Unlock()
	cur, ok := m.states[keyID]
	if !ok {
		return leaseID, 0, pqc.ErrStateNotFound
	}
	next, ep, ok := statecore.AcquireLeaseState(cur, lo, hi)
	if !ok {
		return leaseID, 0, pqc.ErrStateExhausted
	}
	m.states[keyID] = next
	return leaseID, ep, nil
}

// RenewLease verifies leaseID matches the active fencing lease without fencing peer epochs.
func (m *MemStateStore) RenewLease(ctx context.Context, keyID [32]byte, leaseID [16]byte, ttl time.Duration) (uint64, error) {
	if err := ctx.Err(); err != nil {
		return 0, err
	}
	if ttl <= 0 {
		return 0, pqc.ErrInvalidInput
	}
	lo, hi := statecore.LeaseToPair(leaseID)
	m.mu.Lock()
	defer m.mu.Unlock()
	cur, ok := m.states[keyID]
	if !ok {
		return 0, pqc.ErrStateNotFound
	}
	if !statecore.LeaseMatches(cur, lo, hi) {
		return 0, stateful.ErrInvalidLease
	}
	return cur.LeaseEpoch, nil
}

// Reserve atomically advances nextIndex += count under the active lease.
func (m *MemStateStore) Reserve(ctx context.Context, keyID [32]byte, leaseID [16]byte, count uint64) (stateful.Reservation, error) {
	if err := ctx.Err(); err != nil {
		return stateful.Reservation{}, err
	}
	lo, hi := statecore.LeaseToPair(leaseID)
	m.mu.Lock()
	defer m.mu.Unlock()
	cur, ok := m.states[keyID]
	if !ok {
		return stateful.Reservation{}, pqc.ErrStateNotFound
	}
	if !statecore.LeaseMatches(cur, lo, hi) {
		return stateful.Reservation{}, stateful.ErrInvalidLease
	}
	next, start, ep, ok := statecore.ReserveRangeState(cur, lo, hi, count)
	if !ok {
		return stateful.Reservation{}, pqc.ErrStateExhausted
	}
	m.states[keyID] = next
	return stateful.Reservation{Start: start, Count: count, Epoch: ep}, nil
}

// SplitRange atomically partitions [newParentMax, oldParentMax) to childKeyID.
//
//nolint:complexity // StateStore.SplitRange interface requires 5 parameters
func (m *MemStateStore) SplitRange(ctx context.Context, parentKeyID [32]byte, leaseID [16]byte, childKeyID [32]byte, splitCount uint64) (childStart, childMax uint64, err error) {
	if err := ctx.Err(); err != nil {
		return 0, 0, err
	}
	if parentKeyID == childKeyID {
		return 0, 0, pqc.ErrInvalidInput
	}
	lo, hi := statecore.LeaseToPair(leaseID)
	m.mu.Lock()
	defer m.mu.Unlock()
	parent, ok := m.states[parentKeyID]
	if !ok {
		return 0, 0, pqc.ErrStateNotFound
	}
	if _, exists := m.states[childKeyID]; exists {
		return 0, 0, pqc.ErrStateExists
	}
	if !statecore.LeaseMatches(parent, lo, hi) {
		return 0, 0, stateful.ErrInvalidLease
	}
	newParent, child, ok := statecore.SplitRangeState(parent, lo, hi, splitCount)
	if !ok {
		return 0, 0, pqc.ErrStateExhausted
	}
	m.states[parentKeyID] = newParent
	m.states[childKeyID] = child
	return child.NextIndex, child.MaxIndex, nil
}

// Current returns the persisted (nextIndex, maxIndex).
func (m *MemStateStore) Current(ctx context.Context, keyID [32]byte) (nextIndex, maxIndex uint64, err error) {
	if err := ctx.Err(); err != nil {
		return 0, 0, err
	}
	m.mu.Lock()
	defer m.mu.Unlock()
	cur, ok := m.states[keyID]
	if !ok {
		return 0, 0, pqc.ErrStateNotFound
	}
	ni, mi, ok := statecore.CurrentRangeState(cur)
	if !ok {
		return 0, 0, pqc.ErrStateNotFound
	}
	return ni, mi, nil
}

// FaultStateStore wraps an inner StateStore and deterministically injects pre/post-persist faults.
type FaultStateStore struct {
	mu    sync.Mutex
	inner stateful.StateStore
	// +checklocks:mu
	mode FaultMode
}

// NewFaultStateStore creates a fault-injecting wrapper around inner.
func NewFaultStateStore(inner stateful.StateStore) *FaultStateStore {
	return &FaultStateStore{inner: inner}
}

// SetFaultMode updates the active fault injection mode.
func (f *FaultStateStore) SetFaultMode(m FaultMode) {
	f.mu.Lock()
	f.mode = m
	f.mu.Unlock()
}

func (f *FaultStateStore) currentMode() FaultMode {
	f.mu.Lock()
	m := f.mode
	f.mu.Unlock()
	return m
}

// Init delegates to the underlying store.
func (f *FaultStateStore) Init(ctx context.Context, keyID [32]byte, startIndex, maxIndex uint64) error {
	return f.inner.Init(ctx, keyID, startIndex, maxIndex)
}

// AcquireLease delegates to the underlying store.
func (f *FaultStateStore) AcquireLease(ctx context.Context, keyID [32]byte, ttl time.Duration) ([16]byte, uint64, error) {
	return f.inner.AcquireLease(ctx, keyID, ttl)
}

// Reserve injects pre-persist or post-persist I/O errors according to the active mode.
func (f *FaultStateStore) Reserve(ctx context.Context, keyID [32]byte, leaseID [16]byte, count uint64) (stateful.Reservation, error) {
	mode := f.currentMode()
	if mode == FaultPrePersist {
		return stateful.Reservation{}, ErrInjectedIO
	}
	res, err := f.inner.Reserve(ctx, keyID, leaseID, count)
	if err != nil {
		return stateful.Reservation{}, err
	}
	if mode == FaultPostPersist {
		return stateful.Reservation{}, ErrInjectedIO
	}
	return res, nil
}

// SplitRange injects pre-persist or post-persist I/O errors according to the active mode.
//
//nolint:complexity // StateStore.SplitRange interface requires 5 parameters
func (f *FaultStateStore) SplitRange(ctx context.Context, parentKeyID [32]byte, leaseID [16]byte, childKeyID [32]byte, splitCount uint64) (uint64, uint64, error) {
	mode := f.currentMode()
	if mode == FaultPrePersist {
		return 0, 0, ErrInjectedIO
	}
	cs, cm, err := f.inner.SplitRange(ctx, parentKeyID, leaseID, childKeyID, splitCount)
	if err != nil {
		return 0, 0, err
	}
	if mode == FaultPostPersist {
		return 0, 0, ErrInjectedIO
	}
	return cs, cm, nil
}

// Current delegates to the underlying store.
func (f *FaultStateStore) Current(ctx context.Context, keyID [32]byte) (uint64, uint64, error) {
	return f.inner.Current(ctx, keyID)
}
