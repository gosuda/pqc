package audit

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// refineEdge derives path-sensitive facts along pred -> succ when pred ends in *ssa.If.
func (st *blockState) refineEdge(pred, succ *ssa.BasicBlock) *blockState {
	return st.refineEdgeDepth(pred, succ, 0)
}

func (st *blockState) refineEdgeDepth(pred, succ *ssa.BasicBlock, depth int) *blockState {
	out := st.clone()
	if depth > 6 || len(pred.Instrs) == 0 {
		return out
	}
	ifInst, ok := pred.Instrs[len(pred.Instrs)-1].(*ssa.If)
	if !ok || len(pred.Succs) != 2 {
		return out
	}
	out.assumeCondDepth(ifInst.Cond, pred.Succs[0] == succ, depth)
	return out
}

func (st *blockState) assumeCond(cond ssa.Value, truth bool) {
	st.assumeCondDepth(cond, truth, 0)
}

func (st *blockState) assumeCondDepth(cond ssa.Value, truth bool, depth int) {
	if depth > 6 || st.unreachable || cond == nil {
		return
	}
	if st.assumeSimpleCond(cond, truth, depth) {
		return
	}
	st.assumeComplexCond(cond, truth)
}

func (st *blockState) assumeSimpleCond(cond ssa.Value, truth bool, depth int) bool {
	switch x := cond.(type) {
	case *ssa.Const:
		if bVal, okB := constBool(x); okB && bVal != truth {
			st.unreachable = true
		}
	case *ssa.UnOp:
		st.assumeUnOpCond(x, truth, depth)
	case *ssa.Phi:
		st.assumeBoolPhi(x, truth, depth+1)
	default:
		return false
	}
	return true
}

func (st *blockState) assumeComplexCond(cond ssa.Value, truth bool) {
	switch x := cond.(type) {
	case *ssa.BinOp:
		st.assumeComparison(x, truth)
	case *ssa.Call:
		st.assumeCallBool(x, truth)
	case *ssa.Extract:
		st.assumeExtractBool(x, truth)
	case *ssa.Field:
		if truth && isUnexportedFieldPath(structFieldName(x.X.Type(), x.Field)) {
			st.markStructNonZero(x.X)
		}
	default:
	}
}

func (st *blockState) assumeUnOpCond(un *ssa.UnOp, truth bool, depth int) {
	if un.Op == token.NOT {
		st.assumeCondDepth(un.X, !truth, depth+1)
		return
	}
	if truth && un.Op == token.MUL {
		if fa, okF := un.X.(*ssa.FieldAddr); okF {
			if base, path := resolveFieldAddrPath(fa); isUnexportedFieldPath(path) {
				st.markStructNonZero(base)
			}
		}
	}
}

func (st *blockState) assumeBoolPhi(phi *ssa.Phi, truth bool, depth int) {
	b := phi.Block()
	if b == nil || st.env == nil || len(phi.Edges) != len(b.Preds) {
		return
	}
	if slices.ContainsFunc(b.Preds, b.Dominates) {
		return
	}
	merged := st.mergeBoolPhiEdges(phi, truth, depth)
	if merged == nil {
		st.unreachable = true
		return
	}
	st.mergeRefinementFrom(merged)
}

func (st *blockState) mergeBoolPhiEdges(phi *ssa.Phi, truth bool, depth int) *blockState {
	var merged *blockState
	for i, ev := range phi.Edges {
		if c, ok := ev.(*ssa.Const); ok {
			if bv, okB := constBool(c); okB && bv != truth {
				continue
			}
		}
		edgeSt := st.refineBoolPhiEdge(phi, i, truth, depth)
		if edgeSt == nil {
			continue
		}
		if merged == nil {
			merged = edgeSt
		} else {
			merged = joinStates(merged, edgeSt, false)
		}
	}
	return merged
}

func (st *blockState) refineBoolPhiEdge(phi *ssa.Phi, idx int, truth bool, depth int) *blockState {
	b := phi.Block()
	pred := b.Preds[idx]
	pOut := st.env.blockOut[pred]
	if pOut == nil || pOut.unreachable {
		return nil
	}
	edgeSt := pOut.refineEdgeDepth(pred, b, depth)
	edgeSt.assumeCondDepth(phi.Edges[idx], truth, depth)
	if edgeSt.unreachable {
		return nil
	}
	return edgeSt
}

func (st *blockState) mergeRefinementFrom(ref *blockState) {
	mergeTrueBoolMap(st.nonNil, ref.nonNil)
	mergeTrueBoolMap(st.fieldNonNil, ref.fieldNonNil)
	mergeTrueBoolMap(st.disjointPairs, ref.disjointPairs)
	for k, v := range ref.nonZeroStructs {
		if v {
			st.markStructNonZero(k)
		}
	}
	meetDomainMapInto(st.fieldScalars, ref.fieldScalars)
	meetDomainMapInto(st.fieldLens, ref.fieldLens)
	meetDomainMapInto(st.scalars, ref.scalars)
	meetDomainMapInto(st.sliceLens, ref.sliceLens)
	for e, w := range ref.rels.edges {
		st.rels.addDiff(e.lhs, e.rhs, w)
	}
}

func mergeTrueBoolMap[K comparable](dst, src map[K]bool) {
	for k, v := range src {
		if v {
			dst[k] = true
		}
	}
}

func meetDomainMapInto[K comparable](dst, src map[K]intDomain) {
	for k, d := range src {
		dst[k] = meetOrSetDomain(dst, k, d)
	}
}

func (st *blockState) assumeComparison(bin *ssa.BinOp, truth bool) {
	op := bin.Op
	if !truth {
		op = negateCmpOp(op)
	}
	if isNilConst(bin.Y) {
		st.assumeNilCmp(bin.X, op)
		return
	}
	if isNilConst(bin.X) {
		st.assumeNilCmp(bin.Y, op)
		return
	}
	if isIntType(bin.X.Type()) && isIntType(bin.Y.Type()) {
		st.assumeIntCmp(bin.X, bin.Y, op)
	}
}

func (st *blockState) assumeNilCmp(v ssa.Value, op token.Token) {
	switch op {
	case token.NEQ:
		st.nonNil[v] = true
		st.propagateFieldNonNil(v)
	case token.EQL:
		st.assumeErrIsNil(v)
	default:
	}
}

func (st *blockState) assumeErrIsNil(v ssa.Value) {
	if !isErrorType(v.Type()) {
		return
	}
	call := st.errCallSource(v)
	if call == nil {
		return
	}
	st.errIsNil[call] = true
	if callee := call.Call.StaticCallee(); callee != nil && st.env.summaries != nil {
		st.env.summaries.applyCallErrNilFacts(call, callee, st)
	}
}

func (st *blockState) errCallSource(v ssa.Value) *ssa.Call {
	if c, ok := v.(*ssa.Call); ok {
		return c
	}
	if ts, ok := st.env.tupleSources[v]; ok {
		return ts.call
	}
	return nil
}

func (st *blockState) propagateFieldNonNil(v ssa.Value) {
	if un, ok := v.(*ssa.UnOp); ok && un.Op == token.MUL {
		if fa, okF := un.X.(*ssa.FieldAddr); okF {
			if base, path := resolveFieldAddrPath(fa); path != "" {
				st.recordFieldNonNil(base, path)
			}
		}
	}
	if f, ok := v.(*ssa.Field); ok {
		if fname := structFieldName(f.X.Type(), f.Field); fname != "" {
			st.recordFieldNonNil(f.X, fname)
		}
	}
}

func (st *blockState) recordFieldNonNil(base ssa.Value, path string) {
	st.fieldNonNil[fieldKey{base: base, field: path}] = true
	if isUnexportedFieldPath(path) {
		st.markStructNonZero(base)
	}
	if held, ok := st.allocSlotVal[base]; ok && held != nil && held != base {
		st.fieldNonNil[fieldKey{base: held, field: path}] = true
		if isUnexportedFieldPath(path) {
			st.markStructNonZero(held)
		}
	}
}

func (st *blockState) assumeIntCmp(x, y ssa.Value, op token.Token) {
	switch op {
	case token.EQL:
		st.assumeIntEq(x, y)
	case token.NEQ:
		st.assumeIntNeq(x, y)
	case token.LSS:
		st.assumeIntLss(x, y)
	case token.LEQ:
		st.assumeIntLeq(x, y)
	case token.GTR:
		st.assumeIntLss(y, x)
	case token.GEQ:
		st.assumeIntLeq(y, x)
	default:
	}
}

func (st *blockState) assumeIntEq(x, y ssa.Value) {
	m := st.scalarDomain(x).meet(st.scalarDomain(y))
	st.setScalar(x, m)
	st.setScalar(y, m)
	st.rels.addEq(relKey{val: x, kind: relVal}, relKey{val: y, kind: relVal}, 0)
}

func (st *blockState) assumeIntNeq(x, y ssa.Value) {
	if c, ok := st.scalarDomain(y).exact(); ok {
		st.refineNotConst(x, c)
	}
	if c, ok := st.scalarDomain(x).exact(); ok {
		st.refineNotConst(y, c)
	}
}

func (st *blockState) assumeIntLss(x, y ssa.Value) {
	dx, dy := st.scalarDomain(x), st.scalarDomain(y)
	st.rels.addDiff(relKey{val: x, kind: relVal}, relKey{val: y, kind: relVal}, -1)
	if dim, okTri := st.triOf[y]; okTri {
		st.triBound[x] = dim
	}
	if dy.hasMax {
		if hi, ok := safeSubInt64(dy.maxVal, 1); ok {
			st.setScalar(x, dx.meet(domainLe(hi)))
		}
	}
	if dx.hasMin {
		if lo, ok := safeAddInt64(dx.minVal, 1); ok {
			st.setScalar(y, dy.meet(domainGe(lo)))
		}
	}
}

func (st *blockState) assumeIntLeq(x, y ssa.Value) {
	dx, dy := st.scalarDomain(x), st.scalarDomain(y)
	st.rels.addDiff(relKey{val: x, kind: relVal}, relKey{val: y, kind: relVal}, 0)
	if dy.hasMax {
		st.setScalar(x, dx.meet(domainLe(dy.maxVal)))
	}
	if dx.hasMin {
		st.setScalar(y, dy.meet(domainGe(dx.minVal)))
	}
}

func (st *blockState) refineNotConst(v ssa.Value, c int64) {
	d := st.scalarDomain(v)
	if c == 0 {
		d.notZero = true
	}
	if c == -1 {
		d.notNegOne = true
	}
	if d.hasEnum {
		d = removeConstFromEnum(d, c)
	}
	d.normalize()
	st.setScalar(v, d)
}

func removeConstFromEnum(d intDomain, c int64) intDomain {
	var kept []int64
	for _, e := range d.enum {
		if e != c {
			kept = append(kept, e)
		}
	}
	if len(kept) > 0 {
		return domainEnum(kept)
	}
	return d
}

func (st *blockState) setScalar(v ssa.Value, d intDomain) {
	st.scalars[v] = d
	if d.hasMin && d.hasMax && d.minVal > d.maxVal {
		st.unreachable = true
		return
	}
	st.propagateLenCapScalar(v, d)
	st.propagateFieldScalar(v, d)
}

func (st *blockState) propagateLenCapScalar(v ssa.Value, d intDomain) {
	call, ok := v.(*ssa.Call)
	if !ok || len(call.Call.Args) != 1 {
		return
	}
	bi, okB := call.Call.Value.(*ssa.Builtin)
	if !okB {
		return
	}
	arg := call.Call.Args[0]
	if bi.Name() == "len" {
		st.sliceLens[arg] = st.sliceLenDomain(arg).meet(d)
		st.propagateFieldSliceLen(arg, d)
	} else if bi.Name() == "cap" {
		st.sliceCaps[arg] = st.sliceCapDomain(arg).meet(d)
	}
}

func (st *blockState) propagateFieldSliceLen(sliceVal ssa.Value, d intDomain) {
	un, okU := sliceVal.(*ssa.UnOp)
	if !okU || un.Op != token.MUL {
		return
	}
	fa, okF := un.X.(*ssa.FieldAddr)
	if !okF {
		return
	}
	if base, path := resolveFieldAddrPath(fa); path != "" {
		st.recordFieldLen(base, path, d)
	}
}

func (st *blockState) propagateFieldScalar(v ssa.Value, d intDomain) {
	if un, ok := v.(*ssa.UnOp); ok && un.Op == token.MUL {
		if fa, okF := un.X.(*ssa.FieldAddr); okF {
			if base, path := resolveFieldAddrPath(fa); path != "" {
				st.recordFieldScalar(base, path, d)
			}
		}
	}
	if f, ok := v.(*ssa.Field); ok {
		if fname := structFieldName(f.X.Type(), f.Field); fname != "" {
			st.recordFieldScalar(f.X, fname, d)
		}
	}
}

func (st *blockState) recordFieldScalar(base ssa.Value, path string, d intDomain) {
	st.setFieldScalarOnBase(base, path, d)
	if held, ok := st.allocSlotVal[base]; ok && held != nil && held != base {
		st.setFieldScalarOnBase(held, path, d)
	}
}

func (st *blockState) setFieldScalarOnBase(base ssa.Value, path string, d intDomain) {
	fk := fieldKey{base: base, field: path}
	st.fieldScalars[fk] = st.fieldScalars[fk].meet(d)
	if isUnexportedFieldPath(path) && !d.isZeroPossible() {
		st.markStructNonZero(base)
	}
}

func (st *blockState) recordFieldLen(base ssa.Value, path string, d intDomain) {
	st.setFieldLenOnBase(base, path, d)
	if held, ok := st.allocSlotVal[base]; ok && held != nil && held != base {
		st.setFieldLenOnBase(held, path, d)
	}
}

func (st *blockState) setFieldLenOnBase(base ssa.Value, path string, d intDomain) {
	fk := fieldKey{base: base, field: path}
	st.fieldLens[fk] = st.fieldLens[fk].meet(d)
	if isUnexportedFieldPath(path) && d.hasMin && d.minVal > 0 {
		st.markStructNonZero(base)
	}
}

func (st *blockState) assumeCallBool(call *ssa.Call, truth bool) {
	callee := call.Call.StaticCallee()
	if callee == nil {
		return
	}
	sym := ssaFuncSymbol(callee)
	if !truth && isSliceAliasAnyOverlap(sym) && len(call.Call.Args) == 2 {
		st.disjointPairs[makeValPair(call.Call.Args[0], call.Call.Args[1])] = true
		return
	}
	if !truth {
		st.assumeFalseCall(call, callee)
		return
	}
	st.okIsTrue[call] = true
	if st.env != nil && st.env.summaries != nil {
		st.env.summaries.applyCallOkTrueFacts(call, callee, st)
	}
}

func (st *blockState) assumeFalseCall(call *ssa.Call, callee *ssa.Function) {
	if st.env == nil {
		return
	}
	sum := st.env.summaries.get(callee)
	if sum == nil {
		return
	}
	for _, i := range sum.nonNilOnFalse {
		if i >= len(call.Call.Args) {
			continue
		}
		v := call.Call.Args[i]
		st.nonNil[v] = true
		// An interface conversion preserves nil. A MakeInterface wrapping a
		// typed nil pointer does not, so don't follow it to the pointer.
		if c, ok := v.(*ssa.ChangeInterface); ok {
			st.nonNil[c.X] = true
		}
	}
}

func (st *blockState) assumeExtractBool(ext *ssa.Extract, truth bool) {
	if !truth {
		return
	}
	if ta, ok := ext.Tuple.(*ssa.TypeAssert); ok && ext.Index == 1 {
		st.assumeTypeAssertOk(ta)
		return
	}
	if call, ok := ext.Tuple.(*ssa.Call); ok {
		st.okIsTrue[call] = true
		if callee := call.Call.StaticCallee(); callee != nil && st.env != nil && st.env.summaries != nil {
			st.env.summaries.applyCallOkTrueFacts(call, callee, st)
		}
	}
}

func (st *blockState) assumeTypeAssertOk(ta *ssa.TypeAssert) {
	st.nonNil[ta.X] = true
	if ta.AssertedType == nil {
		return
	}
	st.typeAsserted[typeAssertKey{val: ta.X, typ: ta.AssertedType.String()}] = true
	if _, isIface := ta.AssertedType.Underlying().(*types.Interface); isIface && st.env != nil {
		if val0, okV := st.env.typeAssertVal0[ta]; okV {
			st.nonNil[val0] = true
		}
	}
}

func isSliceAliasAnyOverlap(sym string) bool {
	return sym == "gosuda.org/pqc/internal/slicealias.AnyOverlap" ||
		lastDotSegment(sym) == "AnyOverlap"
}

func lastDotSegment(s string) string {
	for i := len(s) - 1; i >= 0; i-- {
		if s[i] == '.' {
			return s[i+1:]
		}
	}
	return s
}

func (st *blockState) isNonNil(v ssa.Value) bool {
	if v == nil {
		return false
	}
	if st != nil && st.nonNil[v] {
		return true
	}
	if bound, ok := st.resolveFreeVarBinding(v); ok && st.isNonNil(bound) {
		return true
	}
	if isAlwaysNonNilSSA(v) {
		return true
	}
	return st.isDerivedNonNil(v)
}

func isAlwaysNonNilSSA(v ssa.Value) bool {
	switch x := v.(type) {
	case *ssa.Alloc, *ssa.MakeSlice, *ssa.MakeMap, *ssa.MakeChan, *ssa.MakeClosure,
		*ssa.FieldAddr, *ssa.IndexAddr, *ssa.Global, *ssa.Function:
		return true
	case *ssa.MakeInterface:
		return x.X != nil
	case *ssa.UnOp:
		g, ok := x.X.(*ssa.Global)
		return x.Op == token.MUL && ok && isKnownNonNilGlobal(g)
	default:
		return false
	}
}

func (st *blockState) isDerivedNonNil(v ssa.Value) bool {
	switch x := v.(type) {
	case *ssa.ChangeType:
		return st.isNonNil(x.X)
	case *ssa.ChangeInterface:
		return st.isNonNil(x.X)
	case *ssa.Slice:
		return st.isNonNil(x.X)
	case *ssa.Convert:
		return st.isNonNilPtrConvert(x)
	case *ssa.SliceToArrayPointer:
		arrLen, ok := arrayPtrLen(x.Type())
		return (ok && arrLen > 0) || st.isNonNil(x.X)
	default:
		return false
	}
}

func (st *blockState) isNonNilPtrConvert(x *ssa.Convert) bool {
	return isPointerOrUnsafePtr(x.Type()) && isPointerOrUnsafePtr(x.X.Type()) && st.isNonNil(x.X)
}

func (st *blockState) scalarDomain(v ssa.Value) intDomain {
	if v == nil {
		return domainTop()
	}
	if c, ok := constInt64(v); ok {
		return domainConst(c)
	}
	if st != nil {
		if d, ok := st.scalars[v]; ok {
			return d
		}
		if bound, ok := st.resolveFreeVarBinding(v); ok {
			return st.scalarDomain(bound)
		}
	}
	return domainFromType(v.Type())
}

func (st *blockState) exactInt(v ssa.Value) (int64, bool) {
	return st.scalarDomain(v).exact()
}

func (st *blockState) sliceLenDomain(v ssa.Value) intDomain {
	if d, ok := constSliceLenDomain(v); ok {
		return d
	}
	if st == nil {
		return domainGe(0)
	}
	if d, ok := st.sliceLens[v]; ok {
		return d.meet(domainGe(0))
	}
	if bound, ok := st.resolveFreeVarBinding(v); ok {
		return st.sliceLenDomain(bound)
	}
	return domainGe(0)
}

func constSliceLenDomain(v ssa.Value) (intDomain, bool) {
	if v == nil {
		return domainGe(0), true
	}
	if arrLen, ok := arrayOrPtrLen(v.Type()); ok {
		return domainConst(arrLen), true
	}
	if c, ok := v.(*ssa.Const); ok && c.Value != nil {
		if s, okS := constString(c); okS {
			return domainConst(int64(len(s))), true
		}
	}
	return domainTop(), false
}

func (st *blockState) sliceCapDomain(v ssa.Value) intDomain {
	if v == nil {
		return domainGe(0)
	}
	if arrLen, ok := arrayOrPtrLen(v.Type()); ok {
		return domainConst(arrLen)
	}
	if st == nil {
		return domainGe(0)
	}
	return st.stateSliceCapDomain(v)
}

func (st *blockState) stateSliceCapDomain(v ssa.Value) intDomain {
	if d, ok := st.sliceCaps[v]; ok {
		return d.meet(domainGe(0))
	}
	if d, ok := st.sliceLens[v]; ok && d.hasMin {
		return domainGe(d.minVal)
	}
	if bound, ok := st.resolveFreeVarBinding(v); ok {
		return st.sliceCapDomain(bound)
	}
	return domainGe(0)
}

func structFieldName(t types.Type, idx int) string {
	if t == nil {
		return ""
	}
	if ptr, ok := t.Underlying().(*types.Pointer); ok {
		t = ptr.Elem()
	}
	st, ok := t.Underlying().(*types.Struct)
	if !ok || idx < 0 || idx >= st.NumFields() {
		return ""
	}
	return st.Field(idx).Name()
}

func isIntType(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsInteger != 0
}

func isSliceOrString(t types.Type) bool {
	if t == nil {
		return false
	}
	if _, ok := t.Underlying().(*types.Slice); ok {
		return true
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Kind() == types.String
}

func isErrorType(t types.Type) bool {
	return t != nil && t.String() == "error"
}

func isNilConst(v ssa.Value) bool {
	c, ok := v.(*ssa.Const)
	return ok && c.IsNil()
}

func constBool(c *ssa.Const) (bool, bool) {
	if c == nil || c.Value == nil {
		return false, false
	}
	s := c.Value.ExactString()
	if s == "true" {
		return true, true
	}
	if s == "false" {
		return false, true
	}
	return false, false
}

func constString(c *ssa.Const) (string, bool) {
	if c == nil || c.Value == nil || c.Value.Kind().String() != "String" {
		return "", false
	}
	raw := c.Value.ExactString()
	if len(raw) >= 2 && raw[0] == '"' && raw[len(raw)-1] == '"' {
		return raw[1 : len(raw)-1], true
	}
	return "", false
}

func negateCmpOp(op token.Token) token.Token {
	switch op {
	case token.EQL:
		return token.NEQ
	case token.NEQ:
		return token.EQL
	case token.LSS:
		return token.GEQ
	case token.GEQ:
		return token.LSS
	case token.GTR:
		return token.LEQ
	case token.LEQ:
		return token.GTR
	default:
		return op
	}
}
