package statecore

// RangeState captures the pure, lock-free state machine of a single stateful signature key's
// monotonic leaf-index range [NextIndex, MaxIndex) and fencing lease epoch.
// This file adheres strictly to the Layer 1 Gobra verification subset (no sync, os, clear, or range).
type RangeState struct {
	NextIndex   uint64
	MaxIndex    uint64
	LeaseEpoch  uint64
	LeaseLo     uint64
	LeaseHi     uint64
	HasLease    bool
	Initialized bool
}

/*@
pure
decreases
@*/

func ValidRangeState(st RangeState) bool {
	return !st.Initialized || st.NextIndex <= st.MaxIndex
}

/*@
pure
decreases
@*/

func LeaseMatches(st RangeState, reqLo, reqHi uint64) bool {
	return st.Initialized && st.HasLease && st.LeaseLo == reqLo && st.LeaseHi == reqHi
}

/*@
requires 0 <= startIndex && 0 <= maxIndex
ensures  ok == (startIndex <= maxIndex)
ensures  ValidRangeState(st)
ensures  ok ==> (st.Initialized && st.NextIndex == startIndex && st.MaxIndex == maxIndex)
ensures  ok ==> (!st.HasLease && st.LeaseEpoch == 0)
ensures  !ok ==> (!st.Initialized && !st.HasLease && st.NextIndex == 0 && st.MaxIndex == 0 && st.LeaseEpoch == 0)
@*/

func InitRangeState(startIndex, maxIndex uint64) (st RangeState, ok bool) {
	if startIndex > maxIndex {
		return RangeState{}, false
	}
	return RangeState{
		NextIndex:   startIndex,
		MaxIndex:    maxIndex,
		LeaseEpoch:  0,
		HasLease:    false,
		Initialized: true,
	}, true
}

// Total transition matching Spec.Refinement.Conservative.statecore_rangeState_init_lease_refines.
/*@
requires 0 <= st.LeaseEpoch && st.LeaseEpoch <= 18446744073709551615
ensures  ValidRangeState(st) ==> ValidRangeState(next)
ensures  ok ==> st.Initialized && st.LeaseEpoch < 18446744073709551615
ensures  ok ==> next.Initialized && next.HasLease
ensures  ok ==> next.LeaseEpoch == st.LeaseEpoch + 1 && epoch == next.LeaseEpoch
ensures  ok ==> next.LeaseLo == newLo && next.LeaseHi == newHi
ensures  ok ==> next.NextIndex == st.NextIndex && next.MaxIndex == st.MaxIndex
ensures  !ok ==> next == st && epoch == 0
@*/

func AcquireLeaseState(st RangeState, newLo, newHi uint64) (next RangeState, epoch uint64, ok bool) {
	if !st.Initialized {
		return st, 0, false
	}
	if st.LeaseEpoch == 18446744073709551615 {
		return st, 0, false
	}
	nextEpoch := st.LeaseEpoch + 1
	next = RangeState{
		NextIndex:   st.NextIndex,
		MaxIndex:    st.MaxIndex,
		LeaseEpoch:  nextEpoch,
		LeaseLo:     newLo,
		LeaseHi:     newHi,
		HasLease:    true,
		Initialized: true,
	}
	return next, nextEpoch, true
}

/*@
requires 0 <= count
ensures  ValidRangeState(st) ==> ValidRangeState(next)
ensures  ok ==> ValidRangeState(next)
ensures  ok ==> LeaseMatches(st, reqLo, reqHi)
ensures  ok ==> count > 0 && count <= st.MaxIndex - st.NextIndex
ensures  ok ==> start == st.NextIndex && next.NextIndex == st.NextIndex + count
ensures  ok ==> next.NextIndex > st.NextIndex && next.NextIndex <= st.MaxIndex
ensures  ok ==> next.MaxIndex == st.MaxIndex && next.LeaseEpoch == st.LeaseEpoch
ensures  ok ==> epoch == st.LeaseEpoch
ensures  !ok ==> next == st && start == 0 && epoch == 0
@*/

func ReserveRangeState(st RangeState, reqLo, reqHi, count uint64) (next RangeState, start, epoch uint64, ok bool) {
	if !LeaseMatches(st, reqLo, reqHi) {
		return st, 0, 0, false
	}
	if count == 0 || st.NextIndex > st.MaxIndex || count > st.MaxIndex-st.NextIndex {
		return st, 0, 0, false
	}
	start = st.NextIndex
	next = RangeState{
		NextIndex:   st.NextIndex + count,
		MaxIndex:    st.MaxIndex,
		LeaseEpoch:  st.LeaseEpoch,
		LeaseLo:     st.LeaseLo,
		LeaseHi:     st.LeaseHi,
		HasLease:    true,
		Initialized: true,
	}
	return next, start, st.LeaseEpoch, true
}

/*@
requires 0 <= splitCount
ensures  ValidRangeState(parent) ==> ValidRangeState(newParent)
ensures  ok ==> ValidRangeState(newParent)
ensures  ValidRangeState(child)
ensures  ok ==> LeaseMatches(parent, reqLo, reqHi)
ensures  ok ==> splitCount > 0 && splitCount <= parent.MaxIndex - parent.NextIndex
ensures  ok ==> newParent.NextIndex == parent.NextIndex
ensures  ok ==> newParent.MaxIndex == parent.MaxIndex - splitCount
ensures  ok ==> child.Initialized && !child.HasLease && child.LeaseEpoch == 0
ensures  ok ==> child.NextIndex == newParent.MaxIndex && child.MaxIndex == parent.MaxIndex
ensures  ok ==> newParent.MaxIndex <= child.NextIndex && child.NextIndex < child.MaxIndex
ensures  !ok ==> newParent == parent && !child.Initialized
@*/

func SplitRangeState(parent RangeState, reqLo, reqHi, splitCount uint64) (newParent, child RangeState, ok bool) {
	if !LeaseMatches(parent, reqLo, reqHi) {
		return parent, RangeState{}, false
	}
	if splitCount == 0 || parent.NextIndex > parent.MaxIndex || splitCount > parent.MaxIndex-parent.NextIndex {
		return parent, RangeState{}, false
	}
	newParentMax := parent.MaxIndex - splitCount
	newParent = RangeState{
		NextIndex:   parent.NextIndex,
		MaxIndex:    newParentMax,
		LeaseEpoch:  parent.LeaseEpoch,
		LeaseLo:     parent.LeaseLo,
		LeaseHi:     parent.LeaseHi,
		HasLease:    true,
		Initialized: true,
	}
	child = RangeState{
		NextIndex:   newParentMax,
		MaxIndex:    parent.MaxIndex,
		LeaseEpoch:  0,
		HasLease:    false,
		Initialized: true,
	}
	return newParent, child, true
}

// Total query matching Spec.Refinement.Conservative.statecore_rangeState_init_lease_refines.
/*@
requires true
ensures  ok == st.Initialized
ensures  ok ==> nextIdx == st.NextIndex && maxIdx == st.MaxIndex
ensures  (ValidRangeState(st) && ok) ==> nextIdx <= maxIdx
ensures  !ok ==> nextIdx == 0 && maxIdx == 0
@*/

func CurrentRangeState(st RangeState) (nextIdx, maxIdx uint64, ok bool) {
	if !st.Initialized {
		return 0, 0, false
	}
	return st.NextIndex, st.MaxIndex, true
}
