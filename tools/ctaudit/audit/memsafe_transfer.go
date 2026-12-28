package audit

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

func (st *blockState) transferMakeSlice(x *ssa.MakeSlice) {
	st.nonNil[x] = true
	st.sliceLens[x] = st.scalarDomain(x.Len).meet(domainGe(0))
	st.sliceCaps[x] = st.scalarDomain(x.Cap).meet(domainGe(0))
	st.rels.addEq(relKey{val: x, kind: relLen}, relKey{val: x.Len, kind: relVal}, 0)
	st.rels.addEq(relKey{val: x, kind: relCap}, relKey{val: x.Cap, kind: relVal}, 0)
}

func (st *blockState) transferMakeInterface(x *ssa.MakeInterface) {
	if x.X == nil {
		return
	}
	st.nonNil[x] = true
	if x.X.Type() != nil {
		st.typeAsserted[typeAssertKey{val: x, typ: x.X.Type().String()}] = true
	}
}

func (st *blockState) transferField(x *ssa.Field) {
	fname := structFieldName(x.X.Type(), x.Field)
	if fname == "" {
		return
	}
	fk := fieldKey{base: x.X, field: fname}
	if st.fieldNonNil[fk] {
		st.nonNil[x] = true
	}
	st.applyFieldScalarToVal(x, fk, x.X.Type(), fname)
	if d, ok := st.fieldLens[fk]; ok {
		st.sliceLens[x] = d
	}
	st.copySubFieldFacts(x.X, fname+".", x)
	if arrLen, ok := arrayOrPtrLen(x.Type()); ok {
		st.sliceLens[x] = domainConst(arrLen)
		st.sliceCaps[x] = domainConst(arrLen)
	}
}

func (st *blockState) applyFieldScalarToVal(dst ssa.Value, fk fieldKey, structType types.Type, fname string) {
	if d, ok := st.fieldScalars[fk]; ok {
		st.scalars[dst] = st.scalarDomain(dst).meet(d).meet(domainFromType(dst.Type()))
		return
	}
	if st.env == nil || st.env.summaries == nil || fname == "" {
		return
	}
	if d, ok := st.env.summaries.lookupAlwaysFieldScalar(structType, fname); ok {
		st.scalars[dst] = st.scalarDomain(dst).meet(d).meet(domainFromType(dst.Type()))
	}
}

func (st *blockState) transferIndex(x *ssa.Index) {
	if st.elemNonNil[x.X] {
		st.nonNil[x] = true
	}
	if arrLen, ok := arrayOrPtrLen(x.Type()); ok {
		st.sliceLens[x] = domainConst(arrLen)
		st.sliceCaps[x] = domainConst(arrLen)
	}
	if st.env != nil && st.env.summaries != nil {
		if elemDom, ok := st.env.summaries.lookupGlobalElemDomain(x.X, st.scalarDomain(x.Index)); ok {
			st.scalars[x] = elemDom.meet(domainFromType(x.Type()))
		}
	}
}

func (st *blockState) transferSlice(x *ssa.Slice) {
	if st.isNonNil(x.X) {
		st.nonNil[x] = true
	}
	if st.elemNonNil[x.X] {
		st.elemNonNil[x] = true
	}
	loDom := st.sliceBoundDomain(x.Low, domainConst(0))
	hiDom := st.sliceBoundDomain(x.High, st.sliceLenDomain(x.X))
	resLen := domainSub(hiDom, loDom).meet(domainGe(0))
	resLen = st.tightenSliceLenFromRels(x, resLen)
	st.sliceLens[x] = resLen
	st.transferSliceCapAndRels(x, loDom)
}

func (st *blockState) sliceBoundDomain(v ssa.Value, fallback intDomain) intDomain {
	if v == nil {
		return fallback
	}
	return st.scalarDomain(v).meet(domainGe(0))
}

func (st *blockState) tightenSliceLenFromRels(x *ssa.Slice, resLen intDomain) intDomain {
	if x.Low == nil || x.High == nil {
		return resLen
	}
	d1, ok1 := st.rels.queryDiff(relKey{val: x.High, kind: relVal}, relKey{val: x.Low, kind: relVal})
	if !ok1 || d1 < 0 {
		return resLen
	}
	d2, ok2 := st.rels.queryDiff(relKey{val: x.Low, kind: relVal}, relKey{val: x.High, kind: relVal})
	if ok2 && d1 == -d2 {
		return resLen.meet(domainConst(d1))
	}
	return resLen.meet(domainLe(d1))
}

func (st *blockState) transferSliceCapAndRels(x *ssa.Slice, loDom intDomain) {
	capHi := st.sliceBoundDomain(x.Max, st.sliceCapDomain(x.X))
	st.sliceCaps[x] = domainSub(capHi, loDom).meet(domainGe(0))
	loConst, okLo := loDom.exact()
	if okLo && loConst == 0 {
		st.addZeroLoSliceRels(x)
		return
	}
	if x.High == nil {
		st.addOpenHiSliceRels(x, loDom, loConst, okLo)
	}
}

func (st *blockState) addZeroLoSliceRels(x *ssa.Slice) {
	if x.High != nil {
		st.rels.addEq(relKey{val: x, kind: relLen}, relKey{val: x.High, kind: relVal}, 0)
	} else {
		st.rels.addEq(relKey{val: x, kind: relLen}, relKey{val: x.X, kind: relLen}, 0)
		if x.Max == nil {
			st.rels.addEq(relKey{val: x, kind: relCap}, relKey{val: x.X, kind: relCap}, 0)
		}
	}
	if x.Max != nil {
		st.rels.addEq(relKey{val: x, kind: relCap}, relKey{val: x.Max, kind: relVal}, 0)
	}
}

func (st *blockState) addOpenHiSliceRels(x *ssa.Slice, loDom intDomain, loConst int64, okLo bool) {
	if okLo {
		st.rels.addEq(relKey{val: x, kind: relLen}, relKey{val: x.X, kind: relLen}, -loConst)
	}
	if loDom.hasMin && loDom.minVal >= 0 {
		st.rels.addDiff(relKey{val: x, kind: relLen}, relKey{val: x.X, kind: relLen}, 0)
	}
}

func (st *blockState) transferSliceToArrayPtr(x *ssa.SliceToArrayPointer) {
	arrLen, ok := arrayPtrLen(x.Type())
	if !ok {
		return
	}
	st.sliceLens[x] = domainConst(arrLen)
	st.sliceCaps[x] = domainConst(arrLen)
	if arrLen > 0 || st.isNonNil(x.X) {
		st.nonNil[x] = true
	}
}

func resolveFieldAddrPath(fa *ssa.FieldAddr) (ssa.Value, string) {
	var parts []string
	cur := fa
	for range 8 {
		fname := structFieldName(cur.X.Type(), cur.Field)
		if fname == "" {
			return cur.X, ""
		}
		parts = append(parts, fname)
		parent, ok := cur.X.(*ssa.FieldAddr)
		if !ok {
			slices.Reverse(parts)
			return cur.X, joinDotParts(parts)
		}
		cur = parent
	}
	slices.Reverse(parts)
	return cur.X, joinDotParts(parts)
}

func joinDotParts(parts []string) string {
	if len(parts) == 1 {
		return parts[0]
	}
	n := len(parts) - 1
	for _, p := range parts {
		n += len(p)
	}
	buf := make([]byte, 0, n)
	for i, p := range parts {
		if i > 0 {
			buf = append(buf, '.')
		}
		buf = append(buf, p...)
	}
	return string(buf)
}

func (st *blockState) transferStore(x *ssa.Store) {
	if ia, okI := x.Addr.(*ssa.IndexAddr); okI {
		st.trackArrayElemStore(ia, x.Val)
		return
	}
	fa, ok := x.Addr.(*ssa.FieldAddr)
	if !ok {
		if alloc, okA := x.Addr.(*ssa.Alloc); okA {
			st.updateAllocSlot(alloc, x.Val)
		}
		return
	}
	base, path := resolveFieldAddrPath(fa)
	if path == "" {
		return
	}
	st.storeFieldFacts(base, path, x.Val)
}

func (st *blockState) storeFieldFacts(base ssa.Value, path string, val ssa.Value) {
	fk := fieldKey{base: base, field: path}
	st.fieldLastVal[fk] = val
	if st.isNonNil(val) {
		st.fieldNonNil[fk] = true
	} else {
		delete(st.fieldNonNil, fk)
	}
	if isIntType(val.Type()) {
		st.fieldScalars[fk] = st.scalarDomain(val)
	} else {
		delete(st.fieldScalars, fk)
	}
	if isSliceOrString(val.Type()) {
		st.fieldLens[fk] = st.sliceLenDomain(val)
	} else {
		delete(st.fieldLens, fk)
	}
	st.copySubFieldFactsTo(val, base, path+".")
}

func (st *blockState) trackArrayElemStore(ia *ssa.IndexAddr, val ssa.Value) {
	if !st.isNonNil(val) {
		delete(st.elemNonNil, ia.X)
		return
	}
	arrLen, idx, ok := st.validSmallArrayStoreIdx(ia)
	if !ok {
		return
	}
	slots := st.elemSlotsSet[ia.X]
	if slots == nil {
		slots = make(map[int64]bool, arrLen)
		st.elemSlotsSet[ia.X] = slots
	}
	slots[idx] = true
	if int64(len(slots)) == arrLen {
		st.elemNonNil[ia.X] = true
	}
}

func (st *blockState) validSmallArrayStoreIdx(ia *ssa.IndexAddr) (arrLen, idx int64, ok bool) {
	arrLen, okLen := arrayOrPtrLen(ia.X.Type())
	if !okLen || arrLen <= 0 || arrLen > 32 {
		return 0, 0, false
	}
	idx, okIdx := st.exactInt(ia.Index)
	if !okIdx || idx < 0 || idx >= arrLen {
		return 0, 0, false
	}
	return arrLen, idx, true
}

func (st *blockState) updateAllocSlot(alloc *ssa.Alloc, val ssa.Value) {
	st.allocSlotVal[alloc] = val
	if st.elemNonNil[val] {
		st.elemNonNil[alloc] = true
	}
	fk := fieldKey{base: alloc, field: "$slot"}
	if st.isNonNil(val) {
		st.fieldNonNil[fk] = true
	} else {
		delete(st.fieldNonNil, fk)
	}
	if isIntType(val.Type()) {
		st.fieldScalars[fk] = st.scalarDomain(val)
	}
	if isSliceOrString(val.Type()) {
		st.fieldLens[fk] = st.sliceLenDomain(val)
	}
	st.copyFieldFacts(val, alloc)
}

func (st *blockState) transferUnOp(x *ssa.UnOp) {
	if x.Op == token.SUB {
		d := st.scalarDomain(x.X)
		st.scalars[x] = domainSub(domainConst(0), d).meet(domainFromType(x.Type()))
		return
	}
	if x.Op != token.MUL {
		return
	}
	if arrLen, ok := arrayOrPtrLen(x.Type()); ok {
		st.sliceLens[x] = domainConst(arrLen)
		st.sliceCaps[x] = domainConst(arrLen)
	}
	st.transferDerefLoad(x)
}

func (st *blockState) transferDerefLoad(x *ssa.UnOp) {
	switch ptr := x.X.(type) {
	case *ssa.FieldAddr:
		st.transferFieldAddrLoad(ptr, x)
	case *ssa.Alloc:
		st.loadAllocSlot(ptr, x)
	case *ssa.FreeVar:
		if bound, ok := st.resolveFreeVarBinding(ptr); ok {
			st.loadAllocSlot(bound, x)
		}
	case *ssa.Global:
		if st.env != nil && st.env.summaries != nil {
			st.env.summaries.applyGlobalLoadFacts(ptr, x, st)
		}
	case *ssa.IndexAddr:
		st.transferIndexAddrLoad(ptr, x)
	default:
	}
}

func (st *blockState) transferIndexAddrLoad(idx *ssa.IndexAddr, dst *ssa.UnOp) {
	if st.elemNonNil[idx.X] {
		st.nonNil[dst] = true
	}
	if st.env == nil || st.env.summaries == nil {
		return
	}
	idxDom := st.scalarDomain(idx.Index)
	if elemDom, okD := st.env.summaries.lookupGlobalElemDomain(idx.X, idxDom); okD {
		st.scalars[dst] = elemDom.meet(domainFromType(dst.Type()))
	}
	st.env.summaries.applyGlobalStructElemFacts(idx.X, idxDom, dst, st)
}

func (st *blockState) loadAllocSlot(slot, dst ssa.Value) {
	if held, ok := st.allocSlotVal[slot]; ok && held != nil {
		st.copyValueFacts(held, dst)
	}
	if st.elemNonNil[slot] {
		st.elemNonNil[dst] = true
	}
	fk := fieldKey{base: slot, field: "$slot"}
	if st.fieldNonNil[fk] {
		st.nonNil[dst] = true
	}
	if d, ok := st.fieldScalars[fk]; ok {
		st.scalars[dst] = st.scalarDomain(dst).meet(d).meet(domainFromType(dst.Type()))
	}
	if d, ok := st.fieldLens[fk]; ok {
		st.sliceLens[dst] = st.sliceLenDomain(dst).meet(d)
	}
	st.copyFieldFacts(slot, dst)
}

func (st *blockState) transferBinOp(x *ssa.BinOp) {
	if !isIntType(x.Type()) {
		return
	}
	dx := st.scalarDomain(x.X)
	dy := st.scalarDomain(x.Y)
	st.scalars[x] = evalBinOpDomain(x.Op, dx, dy, x.Type())
	switch x.Op {
	case token.ADD:
		st.transferAddRels(x, dx, dy)
	case token.SUB:
		st.transferSubRels(x, dy)
	case token.MUL:
		st.mulDefs[x] = mulFact{a: x.X, b: x.Y}
	case token.QUO:
		st.transferQuoFacts(x, dy)
	default:
	}
}

func (st *blockState) transferAddRels(x *ssa.BinOp, dx, dy intDomain) {
	if c, ok := dy.exact(); ok {
		st.rels.addEq(relKey{val: x, kind: relVal}, relKey{val: x.X, kind: relVal}, c)
	} else if c, ok := dx.exact(); ok {
		st.rels.addEq(relKey{val: x, kind: relVal}, relKey{val: x.Y, kind: relVal}, c)
	}
	if dy.hasMin && dy.minVal >= 0 {
		st.rels.addDiff(relKey{val: x.X, kind: relVal}, relKey{val: x, kind: relVal}, 0)
	}
	if dx.hasMin && dx.minVal >= 0 {
		st.rels.addDiff(relKey{val: x.Y, kind: relVal}, relKey{val: x, kind: relVal}, 0)
	}
}

func (st *blockState) transferSubRels(x *ssa.BinOp, dy intDomain) {
	if c, ok := dy.exact(); ok {
		if neg, okN := safeSubInt64(0, c); okN {
			st.rels.addEq(relKey{val: x, kind: relVal}, relKey{val: x.X, kind: relVal}, neg)
		}
	}
	if dy.hasMin && dy.minVal >= 0 {
		st.rels.addDiff(relKey{val: x, kind: relVal}, relKey{val: x.X, kind: relVal}, 0)
	}
	if d, ok := st.rels.queryDiff(relKey{val: x.Y, kind: relVal}, relKey{val: x.X, kind: relVal}); ok {
		if neg, okN := safeSubInt64(0, d); okN {
			st.scalars[x] = st.scalars[x].meet(domainGe(neg))
		}
	}
}

func (st *blockState) transferQuoFacts(x *ssa.BinOp, dy intDomain) {
	if dy.hasMin && dy.minVal > 0 {
		st.divBounds[x] = divFact{num: x.X, denom: x.Y}
	}
	if c, okC := dy.exact(); okC && c == 2 {
		if dim, okTri := matchTriangularProd(x.X, st); okTri {
			st.triOf[x] = dim
		}
	}
}

func matchTriangularProd(v ssa.Value, st *blockState) (ssa.Value, bool) {
	mf, ok := st.mulDefs[v]
	if !ok {
		return nil, false
	}
	if isExactDiffOne(st, mf.b, mf.a) {
		return mf.a, true
	}
	if isExactDiffOne(st, mf.a, mf.b) {
		return mf.b, true
	}
	return nil, false
}

func isExactDiffOne(st *blockState, hi, lo ssa.Value) bool {
	d1, ok1 := st.rels.queryDiff(relKey{val: hi, kind: relVal}, relKey{val: lo, kind: relVal})
	d2, ok2 := st.rels.queryDiff(relKey{val: lo, kind: relVal}, relKey{val: hi, kind: relVal})
	return ok1 && ok2 && d1 == 1 && d2 == -1
}

func (st *blockState) transferConvert(x *ssa.Convert) {
	if isIntType(x.Type()) && isIntType(x.X.Type()) {
		st.transferIntConvert(x)
		return
	}
	if isSliceOrString(x.Type()) && isSliceOrString(x.X.Type()) {
		st.nonNil[x] = true
		st.sliceLens[x] = st.sliceLenDomain(x.X)
		st.rels.addEq(relKey{val: x, kind: relLen}, relKey{val: x.X, kind: relLen}, 0)
		return
	}
	if isPointerOrUnsafePtr(x.Type()) && isPointerOrUnsafePtr(x.X.Type()) && st.isNonNil(x.X) {
		st.nonNil[x] = true
	}
}

func (st *blockState) transferIntConvert(x *ssa.Convert) {
	srcDom := st.scalarDomain(x.X)
	dstTypeDom := domainFromType(x.Type())
	if domainFitsInType(srcDom, dstTypeDom) {
		st.scalars[x] = srcDom.meet(dstTypeDom)
		st.rels.addEq(relKey{val: x, kind: relVal}, relKey{val: x.X, kind: relVal}, 0)
		return
	}
	st.scalars[x] = dstTypeDom
}

func isPointerOrUnsafePtr(t types.Type) bool {
	if t == nil {
		return false
	}
	if _, ok := t.Underlying().(*types.Pointer); ok {
		return true
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Kind() == types.UnsafePointer
}

func domainFitsInType(src, dstType intDomain) bool {
	if !src.hasMin || !src.hasMax {
		return false
	}
	if dstType.hasMin && src.minVal < dstType.minVal {
		return false
	}
	return !dstType.hasMax || src.maxVal <= dstType.maxVal
}

func (st *blockState) transferTypeAssert(x *ssa.TypeAssert) {
	if !x.CommaOk && x.AssertedType != nil {
		st.typeAsserted[typeAssertKey{val: x.X, typ: x.AssertedType.String()}] = true
	}
}

func (st *blockState) transferCall(x *ssa.Call) {
	if bi, ok := x.Call.Value.(*ssa.Builtin); ok {
		st.transferBuiltinCall(x, bi)
		return
	}
	st.invalidateCalledPtrs(&x.Call)
	callee := x.Call.StaticCallee()
	if callee != nil && st.env != nil && st.env.summaries != nil {
		st.env.summaries.applyCallReturnFacts(x, callee, st)
	}
}

func (st *blockState) invalidateCalledPtrs(cc *ssa.CallCommon) {
	for _, arg := range cc.Args {
		if _, isPtr := arg.Type().Underlying().(*types.Pointer); !isPtr {
			continue
		}
		base := arg
		if fa, ok := arg.(*ssa.FieldAddr); ok {
			base, _ = resolveFieldAddrPath(fa)
		}
		st.deleteFieldLastValsFor(base)
	}
}

func (st *blockState) deleteFieldLastValsFor(base ssa.Value) {
	for fk := range st.fieldLastVal {
		if fk.base == base {
			delete(st.fieldLastVal, fk)
		}
	}
}

func (st *blockState) transferFieldAddrLoad(fa *ssa.FieldAddr, dst ssa.Value) {
	base, path := resolveFieldAddrPath(fa)
	if path == "" {
		return
	}
	fk := fieldKey{base: base, field: path}
	if prev, ok := st.fieldLastVal[fk]; ok && prev != dst {
		st.copyValueFacts(prev, dst)
	}
	st.fieldLastVal[fk] = dst
	if st.fieldNonNil[fk] {
		st.nonNil[dst] = true
	}
	fname := structFieldName(fa.X.Type(), fa.Field)
	st.applyFieldScalarToVal(dst, fk, fa.X.Type(), fname)
	if d, ok := st.fieldLens[fk]; ok {
		st.sliceLens[dst] = st.sliceLenDomain(dst).meet(d)
	}
	st.copySubFieldFacts(base, path+".", dst)
}

func (st *blockState) transferBuiltinCall(x *ssa.Call, bi *ssa.Builtin) {
	switch bi.Name() {
	case "len":
		st.transferLenCapBuiltin(x, relLen)
	case "cap":
		st.transferLenCapBuiltin(x, relCap)
	case "copy":
		st.transferCopyBuiltin(x)
	case "append":
		st.transferAppendBuiltin(x)
	case "min", "max":
		st.transferMinMaxBuiltin(x, bi.Name() == "min")
	case "new":
		st.nonNil[x] = true
	case "Add":
		st.transferUnsafeAddBuiltin(x)
	default:
	}
}

func (st *blockState) transferUnsafeAddBuiltin(x *ssa.Call) {
	if isPointerOrUnsafePtr(x.Type()) && len(x.Call.Args) == 2 && st.isNonNil(x.Call.Args[0]) {
		st.nonNil[x] = true
	}
}

func (st *blockState) transferLenCapBuiltin(x *ssa.Call, kind relKeyKind) {
	if len(x.Call.Args) != 1 {
		return
	}
	arg := x.Call.Args[0]
	if kind == relCap {
		st.scalars[x] = st.sliceCapDomain(arg)
	} else {
		st.scalars[x] = st.sliceLenDomain(arg)
	}
	st.rels.addEq(relKey{val: x, kind: relVal}, relKey{val: arg, kind: kind}, 0)
}

func (st *blockState) transferCopyBuiltin(x *ssa.Call) {
	if len(x.Call.Args) != 2 {
		return
	}
	dst, src := x.Call.Args[0], x.Call.Args[1]
	dDst, dSrc := st.sliceLenDomain(dst), st.sliceLenDomain(src)
	res := domainGe(0)
	if hasMax, maxV := meetMaxBound(dDst, dSrc); hasMax {
		res = domainRange(0, maxV)
	}
	st.scalars[x] = res
	st.rels.addDiff(relKey{val: x, kind: relVal}, relKey{val: dst, kind: relLen}, 0)
	st.rels.addDiff(relKey{val: x, kind: relVal}, relKey{val: src, kind: relLen}, 0)
}

func (st *blockState) transferAppendBuiltin(x *ssa.Call) {
	if len(x.Call.Args) != 2 {
		return
	}
	dst, src := x.Call.Args[0], x.Call.Args[1]
	st.nonNil[x] = true
	dDst, dSrc := st.sliceLenDomain(dst), st.sliceLenDomain(src)
	st.sliceLens[x] = domainAdd(dDst, dSrc).meet(domainGe(0))
	st.rels.addDiff(relKey{val: dst, kind: relLen}, relKey{val: x, kind: relLen}, 0)
	if c, ok := dSrc.exact(); ok {
		st.rels.addEq(relKey{val: x, kind: relLen}, relKey{val: dst, kind: relLen}, c)
	}
}

func (st *blockState) transferMinMaxBuiltin(x *ssa.Call, isMin bool) {
	if len(x.Call.Args) == 0 || !isIntType(x.Type()) {
		return
	}
	res := st.scalarDomain(x.Call.Args[0])
	for _, arg := range x.Call.Args[1:] {
		res = combineMinMaxDomain(res, st.scalarDomain(arg), isMin)
	}
	st.scalars[x] = res.meet(domainFromType(x.Type()))
	st.addMinMaxRels(x, isMin)
}

func combineMinMaxDomain(a, b intDomain, isMin bool) intDomain {
	var next intDomain
	if isMin {
		if a.hasMin && b.hasMin {
			next.hasMin, next.minVal = true, min(a.minVal, b.minVal)
		}
		next.hasMax, next.maxVal = meetMaxBound(a, b)
	} else {
		next.hasMin, next.minVal = meetMinBound(a, b)
		if a.hasMax && b.hasMax {
			next.hasMax, next.maxVal = true, max(a.maxVal, b.maxVal)
		}
	}
	next.normalize()
	return next
}

func (st *blockState) addMinMaxRels(x *ssa.Call, isMin bool) {
	for _, arg := range x.Call.Args {
		if isMin {
			st.rels.addDiff(relKey{val: x, kind: relVal}, relKey{val: arg, kind: relVal}, 0)
		} else {
			st.rels.addDiff(relKey{val: arg, kind: relVal}, relKey{val: x, kind: relVal}, 0)
		}
	}
}

func (st *blockState) transferExtract(x *ssa.Extract) {
	if call, ok := x.Tuple.(*ssa.Call); ok {
		if callee := call.Call.StaticCallee(); callee != nil && st.env != nil && st.env.summaries != nil {
			st.env.summaries.applyCallExtractFacts(call, callee, x, st)
		}
	}
	if isSliceOrString(x.Type()) {
		st.sliceLens[x] = meetOrSetValDomain(st.sliceLens, x, domainGe(0))
	}
	if isIntType(x.Type()) {
		st.scalars[x] = meetOrSetValDomain(st.scalars, x, domainFromType(x.Type()))
	}
}

func (st *blockState) copyValueFacts(src, dst ssa.Value) {
	if st.isNonNil(src) {
		st.nonNil[dst] = true
	}
	if st.elemNonNil[src] {
		st.elemNonNil[dst] = true
	}
	if st.nonZeroStructs[src] {
		st.nonZeroStructs[dst] = true
	}
	if d, ok := st.scalars[src]; ok {
		st.scalars[dst] = d
	}
	if d, ok := st.sliceLens[src]; ok {
		st.sliceLens[dst] = d
	}
	if d, ok := st.sliceCaps[src]; ok {
		st.sliceCaps[dst] = d
	}
	st.copyFieldFacts(src, dst)
	st.rels.addEq(relKey{val: dst, kind: relVal}, relKey{val: src, kind: relVal}, 0)
	st.rels.addEq(relKey{val: dst, kind: relLen}, relKey{val: src, kind: relLen}, 0)
	st.rels.addEq(relKey{val: dst, kind: relCap}, relKey{val: src, kind: relCap}, 0)
}

func copyFieldMap[V any](m map[fieldKey]V, src, dst ssa.Value, prefix string) {
	for fk, v := range m {
		if fk.base == src && fk.field != "$slot" {
			m[fieldKey{base: dst, field: prefix + fk.field}] = v
		}
	}
}

func copySubFieldMap[V any](m map[fieldKey]V, src ssa.Value, prefix string, dst ssa.Value) {
	pLen := len(prefix)
	for fk, v := range m {
		if fk.base == src && len(fk.field) > pLen && fk.field[:pLen] == prefix {
			m[fieldKey{base: dst, field: fk.field[pLen:]}] = v
		}
	}
}

func (st *blockState) copyFieldFacts(src, dst ssa.Value) {
	copyFieldMap(st.fieldNonNil, src, dst, "")
	copyFieldMap(st.fieldScalars, src, dst, "")
	copyFieldMap(st.fieldLens, src, dst, "")
}

func (st *blockState) copySubFieldFacts(src ssa.Value, prefix string, dst ssa.Value) {
	copySubFieldMap(st.fieldNonNil, src, prefix, dst)
	copySubFieldMap(st.fieldScalars, src, prefix, dst)
	copySubFieldMap(st.fieldLens, src, prefix, dst)
}

func (st *blockState) copySubFieldFactsTo(src, dst ssa.Value, prefix string) {
	copyFieldMap(st.fieldNonNil, src, dst, prefix)
	copyFieldMap(st.fieldScalars, src, dst, prefix)
	copyFieldMap(st.fieldLens, src, dst, prefix)
}
