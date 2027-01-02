package audit

import (
	"go/ast"
	"go/token"
	"go/types"
	"path/filepath"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

type linearOffset struct {
	val      ssa.Value
	constOff int64
	hasConst bool
}

type panicSiteSpec struct {
	pkgPath   string
	targetPos token.Position
	fnName    string
}

func hasAllowedPanicAnnotation(loc siteLoc, lp *packages.Package, pkgPath string) bool {
	if !loc.pos.IsValid() {
		return false
	}
	spec := panicSiteSpec{
		pkgPath:   pkgPath,
		targetPos: loc.fset.Position(loc.pos),
		fnName:    loc.fn.Name(),
	}
	for _, file := range lp.Syntax {
		fpos := lp.Fset.Position(file.Pos())
		if filepath.Clean(fpos.Filename) != filepath.Clean(spec.targetPos.Filename) {
			continue
		}
		if fileHasAllowedPanic(lp.Fset, file, spec) {
			return true
		}
	}
	return false
}

func fileHasAllowedPanic(fset *token.FileSet, file *ast.File, spec panicSiteSpec) bool {
	cmap := ast.NewCommentMap(fset, file, file.Comments)
	for _, decl := range file.Decls {
		fd, ok := decl.(*ast.FuncDecl)
		if !ok || fd.Body == nil || fd.Name == nil || fd.Name.Name != spec.fnName {
			continue
		}
		if funcDeclAllowsPanic(fset, cmap, file.Comments, fd, spec) {
			return true
		}
	}
	return false
}

func funcDeclAllowsPanic(fset *token.FileSet, cmap ast.CommentMap, comments []*ast.CommentGroup, fd *ast.FuncDecl, spec panicSiteSpec) bool {
	if isAllowedStdlibEncapsulate(fd) || isAllowedStdlibAEADSeal(fd) {
		return true
	}
	if spec.pkgPath == keccakInternalPkg {
		if countPanicCallsOnLine(fset, fd.Body, spec.targetPos.Line) != 1 {
			return false
		}
		return panicCallMatchesLine(fset, fd, spec.targetPos.Line, func(call *ast.CallExpr) bool {
			return hasLineAllowTag(fset, comments, call, keccakPanicAllowTag)
		})
	}
	baseName := filepath.Base(spec.targetPos.Filename)
	if !isMLDSAPackUnexported(spec.pkgPath, baseName, fd) {
		return false
	}
	if fd.Doc != nil && strings.Contains(fd.Doc.Text(), "nopanic:allow-internal-bce") {
		return true
	}
	return panicCallMatchesLine(fset, fd, spec.targetPos.Line, func(call *ast.CallExpr) bool {
		return hasAllowComment(cmap, call)
	})
}

func panicCallMatchesLine(fset *token.FileSet, fd *ast.FuncDecl, line int, pred func(*ast.CallExpr) bool) bool {
	allowed := false
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if allowed {
			return false
		}
		call := panicCallExpr(n)
		if call == nil {
			return true
		}
		if fset.Position(call.Pos()).Line == line && pred(call) {
			allowed = true
			return false
		}
		return true
	})
	return allowed
}

func (st *blockState) proveGeZero(v ssa.Value) bool {
	if v == nil {
		return false
	}
	if isUnsignedIntType(v.Type()) {
		return true
	}
	d := st.scalarDomain(v)
	return d.hasMin && d.minVal >= 0
}

func (st *blockState) proveLe(a, b ssa.Value) bool {
	if a == nil || b == nil {
		return false
	}
	if a == b {
		return true
	}
	da := st.scalarDomain(a)
	db := st.scalarDomain(b)
	if da.hasMax && db.hasMin && da.maxVal <= db.minVal {
		return true
	}
	d, ok := st.rels.queryDiff(relKey{val: a, kind: relVal}, relKey{val: b, kind: relVal})
	return ok && d <= 0
}

func (st *blockState) proveLenGeConst(s ssa.Value, n int64) bool {
	d := st.sliceLenDomain(s)
	return d.hasMin && d.minVal >= n
}

func (st *blockState) proveLenLeVal(s, bound ssa.Value) bool {
	dl := st.sliceLenDomain(s)
	db := st.scalarDomain(bound)
	if dl.hasMax && db.hasMin && dl.maxVal <= db.minVal {
		return true
	}
	d, ok := st.rels.queryDiff(relKey{val: s, kind: relLen}, relKey{val: bound, kind: relVal})
	return ok && d <= 0
}

func (st *blockState) proveIndexLtLen(idx, container ssa.Value) bool {
	if idx == nil || container == nil {
		return false
	}
	di := st.scalarDomain(idx)
	dl := st.sliceLenDomain(container)
	if di.hasMax && dl.hasMin && di.maxVal < dl.minVal {
		return true
	}
	if d, ok := st.rels.queryDiff(relKey{val: idx, kind: relVal}, relKey{val: container, kind: relLen}); ok && d <= -1 {
		return true
	}
	return st.proveLinearBounds(idx, container, false, false)
}

func (st *blockState) proveSliceHiLeBound(hi, container ssa.Value, allowCap bool) bool {
	if hi == nil || container == nil {
		return false
	}
	if st.proveValLeTargetBound(hi, container, relLen) {
		return true
	}
	if allowCap && st.proveValLeTargetBound(hi, container, relCap) {
		return true
	}
	return st.proveLinearBounds(hi, container, true, allowCap)
}

func (st *blockState) proveValLeTargetBound(v, container ssa.Value, kind relKeyKind) bool {
	dv := st.scalarDomain(v)
	var db intDomain
	if kind == relCap {
		db = st.sliceCapDomain(container)
	} else {
		db = st.sliceLenDomain(container)
	}
	if dv.hasMax && db.hasMin && dv.maxVal <= db.minVal {
		return true
	}
	d, ok := st.rels.queryDiff(relKey{val: v, kind: relVal}, relKey{val: container, kind: kind})
	return ok && d <= 0
}

type boundTarget struct {
	container ssa.Value
	inclusive bool
	allowCap  bool
}

// proveLinearBounds discharges offset, div-bound (i < len/B => i*B+off < len),
// and stride-product (r < A && off < B && A*B <= len => r*B+off < len) bounds.
func (st *blockState) proveLinearBounds(expr, container ssa.Value, inclusive, allowCap bool) bool {
	bt := boundTarget{container: container, inclusive: inclusive, allowCap: allowCap}
	base, off := decomposeLinearAdd(expr)
	if off.hasConst && base != nil && st.proveConstOffsetBound(base, off.constOff, bt) {
		return true
	}
	if base != nil && st.proveStrideTerm(base, off, container, inclusive) {
		return true
	}
	return st.proveStrideTerm(expr, linearOffset{hasConst: true}, container, inclusive)
}

func (st *blockState) proveConstOffsetBound(base ssa.Value, offConst int64, bt boundTarget) bool {
	limit := int64(-1)
	if bt.inclusive {
		limit = 0
	}
	if st.diffPlusOffsetLe(base, relKey{val: bt.container, kind: relLen}, offConst, limit) {
		return true
	}
	if bt.allowCap {
		return st.diffPlusOffsetLe(base, relKey{val: bt.container, kind: relCap}, offConst, limit)
	}
	return false
}

func (st *blockState) diffPlusOffsetLe(base ssa.Value, target relKey, offConst, limit int64) bool {
	d, ok := st.rels.queryDiff(relKey{val: base, kind: relVal}, target)
	if !ok {
		return false
	}
	sum, okS := safeAddInt64(d, offConst)
	return okS && sum <= limit
}

func decomposeLinearAdd(v ssa.Value) (ssa.Value, linearOffset) {
	bin, ok := v.(*ssa.BinOp)
	if !ok || bin.Op != token.ADD {
		return nil, linearOffset{}
	}
	if c, okC := constInt64(bin.Y); okC {
		return bin.X, linearOffset{constOff: c, hasConst: true}
	}
	if c, okC := constInt64(bin.X); okC {
		return bin.Y, linearOffset{constOff: c, hasConst: true}
	}
	return bin.X, linearOffset{val: bin.Y}
}

func (st *blockState) proveStrideTerm(term ssa.Value, off linearOffset, container ssa.Value, inclusive bool) bool {
	r, stride, ok := st.extractMulOrShift(term)
	if !ok || !st.isPositiveScalar(stride) || !st.offsetWithinStride(off, stride, inclusive) {
		return false
	}
	if inclusive && off.hasConst && off.constOff == 0 {
		if prevR, okPrev := matchAddOne(r); okPrev && st.proveFactorLtLimit(prevR, stride, container) {
			return true
		}
	}
	return st.proveFactorLtLimit(r, stride, container)
}

func (st *blockState) isPositiveScalar(v ssa.Value) bool {
	d := st.scalarDomain(v)
	return d.hasMin && d.minVal > 0
}

func (st *blockState) extractMulOrShift(v ssa.Value) (factor, stride ssa.Value, ok bool) {
	if mf, exists := st.mulDefs[v]; exists {
		return mf.a, mf.b, true
	}
	bin, isBin := v.(*ssa.BinOp)
	if !isBin || bin.Op != token.MUL {
		return nil, nil, false
	}
	if _, okC := constInt64(bin.X); okC {
		return bin.Y, bin.X, true
	}
	return bin.X, bin.Y, true
}

func (st *blockState) offsetWithinStride(off linearOffset, stride ssa.Value, inclusive bool) bool {
	if off.hasConst {
		return st.constOffsetWithinStride(off.constOff, stride, inclusive)
	}
	if off.val == nil || !st.proveGeZero(off.val) {
		return false
	}
	if inclusive {
		return st.proveLe(off.val, stride)
	}
	return st.proveStrictLt(off.val, stride)
}

func (st *blockState) constOffsetWithinStride(offConst int64, stride ssa.Value, inclusive bool) bool {
	if offConst < 0 {
		return false
	}
	sd := st.scalarDomain(stride)
	if !sd.hasMin {
		return false
	}
	if inclusive {
		return offConst <= sd.minVal
	}
	return offConst < sd.minVal
}

func (st *blockState) proveStrictLt(a, b ssa.Value) bool {
	if d, ok := st.rels.queryDiff(relKey{val: a, kind: relVal}, relKey{val: b, kind: relVal}); ok && d <= -1 {
		return true
	}
	da := st.scalarDomain(a)
	db := st.scalarDomain(b)
	return da.hasMax && db.hasMin && da.maxVal < db.minVal
}

func matchAddOne(v ssa.Value) (ssa.Value, bool) {
	bin, ok := v.(*ssa.BinOp)
	if !ok || bin.Op != token.ADD {
		return nil, false
	}
	if c, okC := constInt64(bin.Y); okC && c == 1 {
		return bin.X, true
	}
	if c, okC := constInt64(bin.X); okC && c == 1 {
		return bin.Y, true
	}
	return nil, false
}

func (st *blockState) proveFactorLtLimit(r, stride, container ssa.Value) bool {
	if !st.proveGeZero(r) {
		return false
	}
	if st.proveFactorViaDivBounds(r, stride, container) {
		return true
	}
	if st.proveFactorViaMulDefs(r, stride, container) {
		return true
	}
	return st.proveFactorViaConstLen(r, stride, container)
}

func (st *blockState) proveFactorViaDivBounds(r, stride, container ssa.Value) bool {
	for qVal, df := range st.divBounds {
		if !st.samePositiveStride(df.denom, stride) || !st.valLeLen(df.num, container) {
			continue
		}
		if d, ok := st.rels.queryDiff(relKey{val: r, kind: relVal}, relKey{val: qVal, kind: relVal}); ok && d <= -1 {
			return true
		}
	}
	return false
}

func (st *blockState) proveFactorViaMulDefs(r, stride, container ssa.Value) bool {
	for prodVal, mf := range st.mulDefs {
		limitA := st.matchMulOtherFactor(mf, stride)
		if limitA == nil || !st.valLeLen(prodVal, container) {
			continue
		}
		if st.proveValLtVal(r, limitA) {
			return true
		}
	}
	return false
}

func (st *blockState) matchMulOtherFactor(mf mulFact, stride ssa.Value) ssa.Value {
	if st.samePositiveStride(mf.b, stride) {
		return mf.a
	}
	if st.samePositiveStride(mf.a, stride) {
		return mf.b
	}
	return nil
}

func (st *blockState) proveFactorViaConstLen(r, stride, container ssa.Value) bool {
	dr := st.scalarDomain(r)
	ds := st.scalarDomain(stride)
	dl := st.sliceLenDomain(container)
	if !dr.hasMax || !ds.hasMax || ds.maxVal <= 0 || !dl.hasMin {
		return false
	}
	nextR, ok1 := safeAddInt64(dr.maxVal, 1)
	if !ok1 {
		return false
	}
	prod, ok2 := safeMulInt64(nextR, ds.maxVal)
	return ok2 && prod <= dl.minVal
}

// proveValLtVal proves a < b using difference bounds, intervals, upperIdx/triOf bounds, or 2D stride products.
func (st *blockState) proveValLtVal(a, b ssa.Value) bool {
	if a == nil || b == nil {
		return false
	}
	if st.proveStrictLt(a, b) {
		return true
	}
	if st.proveTriangularLt(a, b) {
		return true
	}
	return st.prove2DStrideLt(a, b)
}

func (st *blockState) proveTriangularLt(a, b ssa.Value) bool {
	dimA, okA := st.triBound[a]
	dimB, okB := st.triOf[b]
	return okA && okB && st.sameScalarVal(dimA, dimB)
}

func (st *blockState) prove2DStrideLt(a, b ssa.Value) bool {
	mfB, okB := st.mulDefs[b]
	if !okB {
		return false
	}
	base, off := decomposeLinearAdd(a)
	if base == nil {
		return false
	}
	r, stride, okM := st.extractMulOrShift(base)
	if !okM || !st.proveGeZero(r) {
		return false
	}
	limitA := st.matchMulOtherFactor(mfB, stride)
	if limitA == nil || !st.offsetWithinStride(off, stride, false) {
		return false
	}
	d, okD := st.rels.queryDiff(relKey{val: r, kind: relVal}, relKey{val: limitA, kind: relVal})
	return okD && d <= -1
}

func (st *blockState) sameScalarVal(a, b ssa.Value) bool {
	if a == b {
		return true
	}
	d1, ok1 := st.rels.queryDiff(relKey{val: a, kind: relVal}, relKey{val: b, kind: relVal})
	d2, ok2 := st.rels.queryDiff(relKey{val: b, kind: relVal}, relKey{val: a, kind: relVal})
	if ok1 && ok2 && d1 == 0 && d2 == 0 {
		return true
	}
	ca, okA := st.exactInt(a)
	cb, okB := st.exactInt(b)
	return okA && okB && ca == cb
}

func (st *blockState) samePositiveStride(a, b ssa.Value) bool {
	if a == b {
		return true
	}
	ca, okA := st.exactInt(a)
	cb, okB := st.exactInt(b)
	return okA && okB && ca == cb && ca > 0
}

func (st *blockState) valLeLen(v, container ssa.Value) bool {
	if d, ok := st.rels.queryDiff(relKey{val: v, kind: relVal}, relKey{val: container, kind: relLen}); ok && d <= 0 {
		return true
	}
	dv := st.scalarDomain(v)
	dl := st.sliceLenDomain(container)
	return dv.hasMax && dl.hasMin && dv.maxVal <= dl.minVal
}

func isStringType(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Kind() == types.String
}
