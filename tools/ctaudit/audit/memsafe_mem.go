package audit

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

type originKind uint8

const (
	originUnknown originKind = iota
	originAlloc
	originMakeSlice
	originFreshCall
	originGlobal
	originParam
)

type memOrigin struct {
	kind          originKind
	root          ssa.Value
	fieldPath     []int
	hasIndex      bool
	indexVal      ssa.Value
	hasSlice      bool
	sliceParent   ssa.Value
	sliceLo       ssa.Value
	sliceHi       ssa.Value
	hasConstRange bool
	constLo       int64
	constHi       int64
	fresh         bool
}

type valPair struct {
	a ssa.Value
	b ssa.Value
}

func makeValPair(a, b ssa.Value) valPair {
	if a == nil || b == nil {
		return valPair{a: a, b: b}
	}
	if a.Name() > b.Name() {
		return valPair{a: b, b: a}
	}
	return valPair{a: a, b: b}
}

// traceMemOrigin resolves a pointer or slice value back to its underlying allocation/object,
// preserving inline struct field paths and sub-slice ranges. Loads through pointer/slice fields
// stop at the loaded value so potentially aliased heap buffers are never conflated with struct fields.
func (st *blockState) traceMemOrigin(v ssa.Value) memOrigin {
	return st.traceMemOriginDepth(v, 0)
}

func (st *blockState) traceMemOriginDepth(v ssa.Value, depth int) memOrigin {
	if v == nil || depth > 12 {
		return memOrigin{kind: originUnknown, root: v}
	}
	if bound, ok := st.resolveFreeVarBinding(v); ok {
		return st.traceMemOriginDepth(bound, depth+1)
	}
	if orig, ok := traceBaseOrigin(v); ok {
		return orig
	}
	if orig, ok := st.traceDerivedOrigin(v, depth); ok {
		return orig
	}
	return st.traceCallOrLoadOrigin(v, depth)
}

func (st *blockState) resolveFreeVarBinding(v ssa.Value) (ssa.Value, bool) {
	if st == nil || st.freeVarMap == nil {
		return nil, false
	}
	bound, ok := st.freeVarMap[v]
	return bound, ok && bound != v
}

func traceBaseOrigin(v ssa.Value) (memOrigin, bool) {
	switch x := v.(type) {
	case *ssa.Alloc:
		return memOrigin{kind: originAlloc, root: x, fresh: true}, true
	case *ssa.MakeSlice:
		return memOrigin{kind: originMakeSlice, root: x, fresh: true}, true
	case *ssa.Global:
		return memOrigin{kind: originGlobal, root: x}, true
	case *ssa.Parameter, *ssa.FreeVar:
		return memOrigin{kind: originParam, root: x}, true
	default:
		return memOrigin{}, false
	}
}

func (st *blockState) traceDerivedOrigin(v ssa.Value, depth int) (memOrigin, bool) {
	switch x := v.(type) {
	case *ssa.SliceToArrayPointer:
		return st.traceSliceToArrayOrigin(x, depth), true
	case *ssa.ChangeType:
		return st.traceMemOriginDepth(x.X, depth+1), true
	case *ssa.Convert:
		return st.traceConvertOrigin(x, depth), true
	case *ssa.FieldAddr:
		return st.traceFieldAddrOrigin(x, depth), true
	case *ssa.IndexAddr:
		return st.traceIndexAddrOrigin(x, depth), true
	case *ssa.Slice:
		return st.traceSliceOrigin(x, depth), true
	default:
		return memOrigin{}, false
	}
}

func (st *blockState) traceCallOrLoadOrigin(v ssa.Value, depth int) memOrigin {
	switch x := v.(type) {
	case *ssa.Call:
		if st.isFreshCall(x, 0) {
			return memOrigin{kind: originFreshCall, root: x, fresh: true}
		}
	case *ssa.Extract:
		if call, ok := x.Tuple.(*ssa.Call); ok && st.isFreshCall(call, x.Index) {
			return memOrigin{kind: originFreshCall, root: x, fresh: true}
		}
	case *ssa.UnOp:
		if x.Op == token.MUL && st != nil {
			return st.traceSlotLoadOrigin(x.X, depth)
		}
	default:
	}
	return memOrigin{kind: originUnknown, root: v}
}

func (st *blockState) traceSlotLoadOrigin(ptr ssa.Value, depth int) memOrigin {
	slot := ptr
	if fv, ok := ptr.(*ssa.FreeVar); ok && st.freeVarMap != nil {
		if bound, okB := st.freeVarMap[fv]; okB {
			slot = bound
		}
	}
	if held, ok := st.allocSlotVal[slot]; ok && held != nil && held != ptr {
		return st.traceMemOriginDepth(held, depth+1)
	}
	return memOrigin{kind: originUnknown, root: ptr}
}

func (st *blockState) traceSliceToArrayOrigin(x *ssa.SliceToArrayPointer, depth int) memOrigin {
	orig := st.traceMemOriginDepth(x.X, depth+1)
	if !orig.hasConstRange {
		if arrLen, ok := arrayPtrLen(x.Type()); ok {
			orig.hasConstRange = true
			orig.constLo = 0
			orig.constHi = arrLen
		}
	}
	return orig
}

func (st *blockState) traceConvertOrigin(x *ssa.Convert, depth int) memOrigin {
	// []byte(str) or []rune(str) allocates a fresh slice copy.
	if _, isSlice := x.Type().Underlying().(*types.Slice); isSlice {
		if basic, ok := x.X.Type().Underlying().(*types.Basic); ok && basic.Kind() == types.String {
			return memOrigin{kind: originMakeSlice, root: x, fresh: true}
		}
	}
	return st.traceMemOriginDepth(x.X, depth+1)
}

func (st *blockState) traceFieldAddrOrigin(x *ssa.FieldAddr, depth int) memOrigin {
	orig := st.traceMemOriginDepth(x.X, depth+1)
	orig.fieldPath = append(slices.Clone(orig.fieldPath), x.Field)
	orig.hasConstRange = false
	orig.hasSlice = false
	return orig
}

func (st *blockState) traceIndexAddrOrigin(x *ssa.IndexAddr, depth int) memOrigin {
	orig := st.traceMemOriginDepth(x.X, depth+1)
	orig.hasIndex = true
	orig.indexVal = x.Index
	if c, ok := st.exactInt(x.Index); ok {
		orig.hasConstRange = true
		orig.constLo = c
		orig.constHi = c + 1
	}
	return orig
}

func (st *blockState) traceSliceOrigin(x *ssa.Slice, depth int) memOrigin {
	orig := st.traceMemOriginDepth(x.X, depth+1)
	orig.hasSlice = true
	orig.sliceParent = x.X
	orig.sliceLo = x.Low
	orig.sliceHi = x.High
	lo, okLo := st.sliceLowConst(x.Low)
	hi, okHi := st.sliceHighConst(x.X, x.High)
	if okLo && okHi {
		baseLo := int64(0)
		if orig.hasConstRange {
			baseLo = orig.constLo
		}
		orig.hasConstRange = true
		orig.constLo = baseLo + lo
		orig.constHi = baseLo + hi
	}
	return orig
}

func (st *blockState) sliceLowConst(lo ssa.Value) (int64, bool) {
	if lo == nil {
		return 0, true
	}
	return st.exactInt(lo)
}

func (st *blockState) sliceHighConst(base, hi ssa.Value) (int64, bool) {
	if hi != nil {
		return st.exactInt(hi)
	}
	return st.sliceLenDomain(base).exact()
}

func (st *blockState) isFreshCall(call *ssa.Call, retIdx int) bool {
	if st == nil || st.env == nil || st.env.summaries == nil {
		return false
	}
	callee := call.Call.StaticCallee()
	if callee == nil {
		return false
	}
	sum := st.env.summaries.get(callee)
	if sum == nil {
		return false
	}
	return sum.retAll.fresh[retIdx]
}

// areDisjoint proves that two pointer/slice values refer to strictly non-overlapping memory.
func (st *blockState) areDisjoint(a, b ssa.Value) bool {
	if a == nil || b == nil {
		return false
	}
	if st.hasDisjointGuard(a, b) {
		return true
	}
	oa := st.traceMemOrigin(a)
	ob := st.traceMemOrigin(b)
	if st.originsDisjoint(oa, ob) {
		return true
	}
	return st.symbolicSubslicesDisjoint(a, b)
}

func (st *blockState) hasDisjointGuard(a, b ssa.Value) bool {
	if st == nil || len(st.disjointPairs) == 0 {
		return false
	}
	ancA := st.sliceAncestors(a)
	ancB := st.sliceAncestors(b)
	for _, xa := range ancA {
		for _, xb := range ancB {
			if st.disjointPairs[makeValPair(xa, xb)] {
				return true
			}
		}
	}
	return false
}

func (st *blockState) sliceAncestors(v ssa.Value) []ssa.Value {
	var out []ssa.Value
	cur := v
	for range 8 {
		if cur == nil {
			break
		}
		out = append(out, cur)
		next, ok := st.stepSliceAncestor(cur)
		if !ok {
			return out
		}
		cur = next
	}
	return out
}

func (st *blockState) stepSliceAncestor(cur ssa.Value) (ssa.Value, bool) {
	if bound, ok := st.resolveFreeVarBinding(cur); ok {
		return bound, true
	}
	switch x := cur.(type) {
	case *ssa.Slice:
		return x.X, true
	case *ssa.SliceToArrayPointer:
		return x.X, true
	case *ssa.ChangeType:
		return x.X, true
	default:
		return nil, false
	}
}

func (st *blockState) originsDisjoint(a, b memOrigin) bool {
	if distinctRootsDisjoint(a, b) {
		return true
	}
	return a.root != nil && a.root == b.root && st.sameRootDisjoint(a, b)
}

func distinctRootsDisjoint(a, b memOrigin) bool {
	if a.root == b.root {
		return false
	}
	if a.fresh && b.fresh {
		return true
	}
	if a.kind == originGlobal && b.kind == originGlobal {
		return true
	}
	return isFreshVsExternal(a, b) || isFreshVsExternal(b, a)
}

func isFreshVsExternal(fresh, other memOrigin) bool {
	if !fresh.fresh || fresh.root == other.root {
		return false
	}
	return other.kind == originParam || other.kind == originGlobal || other.kind == originUnknown
}

func (st *blockState) sameRootDisjoint(a, b memOrigin) bool {
	if fieldPathsDiverge(a.fieldPath, b.fieldPath) {
		return true
	}
	if !slices.Equal(a.fieldPath, b.fieldPath) {
		return false
	}
	if a.hasIndex && b.hasIndex && st.proveNotEqual(a.indexVal, b.indexVal) {
		return true
	}
	if a.hasConstRange && b.hasConstRange {
		return a.constHi <= b.constLo || b.constHi <= a.constLo
	}
	return false
}

func fieldPathsDiverge(p1, p2 []int) bool {
	n := min(len(p1), len(p2))
	for i := range n {
		if p1[i] != p2[i] {
			return true
		}
	}
	return false
}

func (st *blockState) symbolicSubslicesDisjoint(a, b ssa.Value) bool {
	sa, okA := unwrapSliceInst(a)
	sb, okB := unwrapSliceInst(b)
	if !okA || !okB || sa.X != sb.X {
		return false
	}
	if st.sliceEndLeStart(sa.High, sb.Low) || st.sliceEndLeStart(sb.High, sa.Low) {
		return true
	}
	return false
}

func unwrapSliceInst(v ssa.Value) (*ssa.Slice, bool) {
	for range 4 {
		switch x := v.(type) {
		case *ssa.Slice:
			return x, true
		case *ssa.SliceToArrayPointer:
			v = x.X
		case *ssa.ChangeType:
			v = x.X
		default:
			return nil, false
		}
	}
	return nil, false
}

func (st *blockState) sliceEndLeStart(hi, lo ssa.Value) bool {
	if hi == nil || lo == nil {
		return false
	}
	if hi == lo {
		return true
	}
	if d, ok := st.rels.queryDiff(relKey{val: hi, kind: relVal}, relKey{val: lo, kind: relVal}); ok && d <= 0 {
		return true
	}
	dHi := st.scalarDomain(hi)
	dLo := st.scalarDomain(lo)
	return dHi.hasMax && dLo.hasMin && dHi.maxVal <= dLo.minVal
}

func (st *blockState) proveNotEqual(a, b ssa.Value) bool {
	if a == nil || b == nil {
		return false
	}
	if da, okA := st.exactInt(a); okA {
		if db, okB := st.exactInt(b); okB {
			return da != db
		}
	}
	if d, ok := st.rels.queryDiff(relKey{val: a, kind: relVal}, relKey{val: b, kind: relVal}); ok && d < 0 {
		return true
	}
	if d, ok := st.rels.queryDiff(relKey{val: b, kind: relVal}, relKey{val: a, kind: relVal}); ok && d < 0 {
		return true
	}
	return false
}

func arrayPtrLen(t types.Type) (int64, bool) {
	if t == nil {
		return 0, false
	}
	ptr, ok := t.Underlying().(*types.Pointer)
	if !ok {
		return 0, false
	}
	arr, ok := ptr.Elem().Underlying().(*types.Array)
	if !ok {
		return 0, false
	}
	return arr.Len(), true
}

func arrayOrPtrLen(t types.Type) (int64, bool) {
	if t == nil {
		return 0, false
	}
	if arr, ok := t.Underlying().(*types.Array); ok {
		return arr.Len(), true
	}
	return arrayPtrLen(t)
}
