package emit

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"strings"

	"gosuda.org/pqc/tools/go2lean/internal/checker"
	"gosuda.org/pqc/tools/go2lean/internal/ir"
	"gosuda.org/pqc/tools/go2lean/internal/sanitize"
)

func (e *emitter) exprType(ex ast.Expr) types.Type {
	if ex == nil {
		return nil
	}
	return e.unit.Pkg.TypesInfo.TypeOf(ex)
}

func (e *emitter) emitExpr(ex ast.Expr, target types.Type) string {
	if ex == nil {
		return e.zeroVal(target)
	}
	if tv, ok := e.unit.Pkg.TypesInfo.Types[ex]; ok && tv.Value != nil {
		eff := target
		if eff == nil || isUntyped(eff) {
			eff = tv.Type
		}
		return e.constVal(tv.Value, eff)
	}
	if out, ok := e.emitAtomExpr(ex, target); ok {
		return out
	}
	return e.emitCompoundExpr(ex, target)
}

func (e *emitter) emitAtomExpr(ex ast.Expr, target types.Type) (string, bool) {
	switch x := ex.(type) {
	case *ast.ParenExpr:
		return "(" + e.emitExpr(x.X, target) + ")", true
	case *ast.Ident:
		return e.emitIdent(x, target), true
	case *ast.BasicLit:
		return e.emitBasicLit(x, target), true
	case *ast.SelectorExpr:
		return e.emitSelector(x), true
	case *ast.StarExpr:
		return e.emitExpr(x.X, target), true
	default:
		return "", false
	}
}

func (e *emitter) emitCompoundExpr(ex ast.Expr, target types.Type) string {
	switch x := ex.(type) {
	case *ast.IndexExpr:
		return e.emitIndex(x)
	case *ast.SliceExpr:
		return e.emitSlice(x)
	case *ast.UnaryExpr:
		return e.emitUnary(x, target)
	case *ast.BinaryExpr:
		return e.emitBinary(x, target)
	case *ast.CompositeLit:
		return e.emitComposite(x, target)
	case *ast.CallExpr:
		return e.emitPureCall(x, target)
	default:
		e.setErr("go2lean: unit %s: unsupported expression %T", e.unit.Spec.Name, ex)
		return "()"
	}
}

func (e *emitter) emitIdent(id *ast.Ident, target types.Type) string {
	if id.Name == "true" || id.Name == "false" {
		return id.Name
	}
	if id.Name == "nil" {
		return e.zeroVal(target)
	}
	obj := e.unit.Pkg.TypesInfo.Uses[id]
	if c, ok := obj.(*types.Const); ok {
		return e.constVal(c.Val(), pickConcrete(target, c.Type()))
	}
	return sanitize.Ident(id.Name)
}

func (e *emitter) emitBasicLit(lit *ast.BasicLit, target types.Type) string {
	if lit.Kind == token.STRING {
		return lit.Value
	}
	t := target
	if t == nil {
		t = e.exprType(lit)
	}
	lt := "Int"
	if t != nil {
		if b, ok := t.Underlying().(*types.Basic); ok {
			lt = basicLeanType(b.Kind())
		}
	}
	return fmt.Sprintf("(%s : %s)", lit.Value, lt)
}

func (e *emitter) emitSelector(sel *ast.SelectorExpr) string {
	if out, ok := e.emitPkgQualifiedSelector(sel); ok {
		return out
	}
	base := e.emitExpr(sel.X, nil)
	return fmt.Sprintf("(%s).%s", base, sanitize.Ident(sel.Sel.Name))
}

func (e *emitter) emitPkgQualifiedSelector(sel *ast.SelectorExpr) (string, bool) {
	obj := e.unit.Pkg.TypesInfo.Uses[sel.Sel]
	if obj == nil {
		return "", false
	}
	if c, ok := obj.(*types.Const); ok {
		return e.constVal(c.Val(), c.Type()), true
	}
	pkgID, ok := sel.X.(*ast.Ident)
	if !ok {
		return "", false
	}
	pkgName, ok := e.unit.Pkg.TypesInfo.Uses[pkgID].(*types.PkgName)
	if !ok {
		return "", false
	}
	depUnit, ok := e.unit.PkgToUnit[pkgName.Imported().Path()]
	if !ok {
		return "", false
	}
	return e.unit.Namespace + "." + depUnit + "." + sanitize.Ident(sel.Sel.Name), true
}

func (e *emitter) emitIndex(ix *ast.IndexExpr) string {
	baseExpr := e.emitExpr(ix.X, nil)
	idxExpr := e.toIntExpr(e.emitExpr(ix.Index, nil), e.exprType(ix.Index))
	if isSliceType(e.exprType(ix.X)) {
		return fmt.Sprintf("(%s %s %s)", e.rt("sGet"), baseExpr, idxExpr)
	}
	return fmt.Sprintf("(%s %s %s)", e.rt("getArr"), baseExpr, idxExpr)
}

func (e *emitter) emitSlice(sl *ast.SliceExpr) string {
	xt := e.exprType(sl.X)
	base := e.emitExpr(sl.X, nil)
	isArr, arrLen := arrayLenOf(xt)
	if sl.Low == nil && sl.High == nil {
		if isArr {
			return fmt.Sprintf("(%s %s)", e.rt("sliceOf"), base)
		}
		return base
	}
	sliceBase := base
	if isArr {
		sliceBase = fmt.Sprintf("(%s %s)", e.rt("sliceOf"), base)
	}
	lo := e.sliceLowExpr(sl.Low)
	hi := e.sliceHighExpr(sl.High, base, isArr, arrLen)
	return fmt.Sprintf("(%s %s %s %s)", e.rt("subSlice"), sliceBase, lo, hi)
}

func (e *emitter) sliceLowExpr(low ast.Expr) string {
	if low == nil {
		return "(0 : Int)"
	}
	return e.toIntExpr(e.emitExpr(low, nil), e.exprType(low))
}

func (e *emitter) sliceHighExpr(high ast.Expr, base string, isArr bool, arrLen int64) string {
	if high != nil {
		return e.toIntExpr(e.emitExpr(high, nil), e.exprType(high))
	}
	if isArr {
		return fmt.Sprintf("(%d : Int)", arrLen)
	}
	return fmt.Sprintf("(%s %s)", e.rt("sLen"), base)
}

func (e *emitter) emitUnary(u *ast.UnaryExpr, target types.Type) string {
	et := pickConcrete(target, e.exprType(u))
	inner := e.emitExpr(u.X, et)
	switch u.Op {
	case token.NOT:
		return "(!" + inner + ")"
	case token.ADD:
		return inner
	case token.AND:
		return e.emitExpr(u.X, nil)
	case token.SUB:
		return e.emitNeg(inner, et)
	case token.XOR:
		return e.emitBitNot(inner, et)
	default:
		e.setErr("go2lean: unit %s: unsupported unary operator %s", e.unit.Spec.Name, u.Op)
		return inner
	}
}

func (e *emitter) emitNeg(inner string, t types.Type) string {
	lt := leanBasicOrInt(t)
	if isUnsignedLean(lt) {
		return fmt.Sprintf("((0 : %s) - %s)", lt, inner)
	}
	return "(-" + inner + ")"
}

func (e *emitter) emitBitNot(inner string, t types.Type) string {
	lt := leanBasicOrInt(t)
	if lt == "Int" {
		return fmt.Sprintf("(%s (%s (%s %s)))", e.rt("i64ToInt"), e.rt("bitNotI64"), e.rt("i64"), inner)
	}
	return fmt.Sprintf("(%s %s)", e.rt(bitNotHelper(lt)), inner)
}

func (e *emitter) emitBinary(b *ast.BinaryExpr, target types.Type) string {
	switch b.Op {
	case token.LAND:
		return fmt.Sprintf("(%s && %s)", e.emitExpr(b.X, nil), e.emitExpr(b.Y, nil))
	case token.LOR:
		return fmt.Sprintf("(%s || %s)", e.emitExpr(b.X, nil), e.emitExpr(b.Y, nil))
	case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
		return e.emitCompare(b)
	case token.SHL, token.SHR:
		return e.emitShift(b, target)
	default:
		return e.emitArithOrBitBin(b, target)
	}
}

func (e *emitter) emitCompare(b *ast.BinaryExpr) string {
	opT := pickConcrete(e.exprType(b.X), e.exprType(b.Y))
	lhs := e.emitExpr(b.X, opT)
	rhs := e.emitExpr(b.Y, opT)
	switch b.Op {
	case token.EQL:
		return fmt.Sprintf("(%s == %s)", lhs, rhs)
	case token.NEQ:
		return fmt.Sprintf("(%s != %s)", lhs, rhs)
	case token.LSS:
		return fmt.Sprintf("(decide (%s < %s))", lhs, rhs)
	case token.LEQ:
		return fmt.Sprintf("(decide (%s ≤ %s))", lhs, rhs)
	case token.GTR:
		return fmt.Sprintf("(decide (%s < %s))", rhs, lhs)
	case token.GEQ:
		return fmt.Sprintf("(decide (%s ≤ %s))", rhs, lhs)
	default:
		e.setErr("go2lean: unit %s: unsupported comparison operator %s", e.unit.Spec.Name, b.Op)
		return "false"
	}
}

func (e *emitter) emitShift(b *ast.BinaryExpr, target types.Type) string {
	lt := leanBasicOrInt(pickConcrete(target, e.exprType(b)))
	lhs := e.emitExpr(b.X, pickConcrete(target, e.exprType(b)))
	rhs := e.shiftCountNat(b.Y)
	if lt == "Int" {
		h := "shlI64"
		if b.Op == token.SHR {
			h = "sarI64"
		}
		return fmt.Sprintf("(%s (%s (%s %s) %s))", e.rt("i64ToInt"), e.rt(h), e.rt("i64"), lhs, rhs)
	}
	return fmt.Sprintf("(%s %s %s)", e.rt(shiftHelper(lt, b.Op)), lhs, rhs)
}

func (e *emitter) shiftCountNat(y ast.Expr) string {
	if tv, ok := e.unit.Pkg.TypesInfo.Types[y]; ok && tv.Value != nil && tv.Value.Kind() == constant.Int {
		if v, exact := constant.Int64Val(tv.Value); exact && v >= 0 {
			return fmt.Sprintf("(%d : Nat)", v)
		}
	}
	return e.toNatExpr(e.emitExpr(y, nil), e.exprType(y))
}

func (e *emitter) emitArithOrBitBin(b *ast.BinaryExpr, target types.Type) string {
	opT := pickConcrete(target, e.exprType(b))
	lt := leanBasicOrInt(opT)
	lhs := e.emitExpr(b.X, opT)
	rhs := e.emitExpr(b.Y, opT)
	switch b.Op {
	case token.ADD:
		return fmt.Sprintf("(%s + %s)", lhs, rhs)
	case token.SUB:
		return fmt.Sprintf("(%s - %s)", lhs, rhs)
	case token.MUL:
		return fmt.Sprintf("(%s * %s)", lhs, rhs)
	case token.QUO:
		return e.emitDivRem(lt, lhs, rhs, true)
	case token.REM:
		return e.emitDivRem(lt, lhs, rhs, false)
	default:
		return e.emitBitBin(lt, b.Op, lhs, rhs)
	}
}

func (e *emitter) emitDivRem(lt, lhs, rhs string, isDiv bool) string {
	if lt == "Int8" || lt == "Int16" {
		op := "remI32"
		if isDiv {
			op = "divI32"
		}
		toI := toIntHelper(lt)
		fromI := fromIntHelper(lt)
		return fmt.Sprintf("(%s (%s (%s (%s (%s %s)) (%s (%s %s)))))",
			e.rt(fromI), e.rt("i32ToInt"), e.rt(op),
			e.rt("i32"), e.rt(toI), lhs,
			e.rt("i32"), e.rt(toI), rhs)
	}
	return fmt.Sprintf("(%s %s %s)", e.rt(divRemHelper(lt, isDiv)), lhs, rhs)
}

func (e *emitter) emitBitBin(lt string, op token.Token, lhs, rhs string) string {
	if lt == "Int" {
		l64 := fmt.Sprintf("(%s %s)", e.rt("i64"), lhs)
		r64 := fmt.Sprintf("(%s %s)", e.rt("i64"), rhs)
		inner := e.emitFixedBitBin("Int64", op, l64, r64)
		return fmt.Sprintf("(%s %s)", e.rt("i64ToInt"), inner)
	}
	return e.emitFixedBitBin(lt, op, lhs, rhs)
}

func (e *emitter) emitFixedBitBin(lt string, op token.Token, lhs, rhs string) string {
	switch op {
	case token.AND:
		return fmt.Sprintf("(%s &&& %s)", lhs, rhs)
	case token.OR:
		return fmt.Sprintf("(%s ||| %s)", lhs, rhs)
	case token.XOR:
		return fmt.Sprintf("(%s ^^^ %s)", lhs, rhs)
	case token.AND_NOT:
		return fmt.Sprintf("(%s %s %s)", e.rt(andNotHelper(lt)), lhs, rhs)
	default:
		e.setErr("go2lean: unit %s: unsupported binary operator %s", e.unit.Spec.Name, op)
		return lhs
	}
}

func (e *emitter) emitComposite(cl *ast.CompositeLit, target types.Type) string {
	t := pickConcrete(target, e.exprType(cl))
	switch u := t.Underlying().(type) {
	case *types.Struct:
		return e.emitStructLit(cl, t, u)
	case *types.Array:
		return e.emitArrayLit(cl, u)
	case *types.Slice:
		return e.emitSliceLit(cl, u)
	default:
		e.setErr("go2lean: unit %s: unsupported composite literal type %s", e.unit.Spec.Name, t)
		return "()"
	}
}

func (e *emitter) emitStructLit(cl *ast.CompositeLit, named types.Type, st *types.Struct) string {
	lt := e.leanType(named)
	if len(cl.Elts) == 0 {
		return fmt.Sprintf("({} : %s)", lt)
	}
	parts := make([]string, 0, len(cl.Elts))
	for i, elt := range cl.Elts {
		parts = append(parts, e.emitStructFieldInit(elt, st, i))
	}
	return fmt.Sprintf("({ %s : %s })", strings.Join(parts, ", "), lt)
}

func (e *emitter) emitStructFieldInit(elt ast.Expr, st *types.Struct, pos int) string {
	if kv, ok := elt.(*ast.KeyValueExpr); ok {
		if id, okID := kv.Key.(*ast.Ident); okID {
			ft := fieldTypeByName(st, id.Name)
			return fmt.Sprintf("%s := %s", sanitize.Ident(id.Name), e.emitExpr(kv.Value, ft))
		}
	}
	f := st.Field(pos)
	return fmt.Sprintf("%s := %s", sanitize.Ident(f.Name()), e.emitExpr(elt, f.Type()))
}

func (e *emitter) emitArrayLit(cl *ast.CompositeLit, arr *types.Array) string {
	n := int(arr.Len())
	if len(cl.Elts) == 0 {
		return e.zeroVal(arr)
	}
	vals := make([]string, n)
	z := e.zeroVal(arr.Elem())
	for i := range n {
		vals[i] = z
	}
	cur := 0
	for _, elt := range cl.Elts {
		cur = e.fillArrayElt(vals, elt, arr.Elem(), cur)
	}
	return "#[" + strings.Join(vals, ", ") + "]"
}

func (e *emitter) fillArrayElt(vals []string, elt ast.Expr, elemT types.Type, cur int) int {
	valExpr := elt
	if kv, ok := elt.(*ast.KeyValueExpr); ok {
		if idx, okI := evalConstInt(e.unit.Pkg.TypesInfo, kv.Key); okI {
			cur = int(idx)
		}
		valExpr = kv.Value
	}
	if cur >= 0 && cur < len(vals) {
		vals[cur] = e.emitExpr(valExpr, elemT)
	}
	return cur + 1
}

func (e *emitter) emitSliceLit(cl *ast.CompositeLit, sl *types.Slice) string {
	if len(cl.Elts) == 0 {
		return e.zeroVal(sl)
	}
	vals := make([]string, 0, len(cl.Elts))
	for _, elt := range cl.Elts {
		vals = append(vals, e.emitExpr(elt, sl.Elem()))
	}
	return fmt.Sprintf("(%s #[%s])", e.rt("sliceOf"), strings.Join(vals, ", "))
}

func (e *emitter) emitPureCall(call *ast.CallExpr, target types.Type) string {
	if tv, ok := e.unit.Pkg.TypesInfo.Types[call.Fun]; ok && tv.IsType() && len(call.Args) == 1 {
		return e.emitConvert(e.emitExpr(call.Args[0], nil), e.exprType(call.Args[0]), tv.Type)
	}
	if out, ok := e.emitBuiltinExpr(call); ok {
		return out
	}
	if out, ok := e.emitBinaryGetExpr(call); ok {
		return out
	}
	callee, args := checker.ResolveCallTarget(e.unit.Pkg, call)
	if callee == nil {
		return e.zeroVal(target)
	}
	if callee.Pkg() != nil && callee.Pkg().Path() == "math/bits" {
		return e.emitBitsCall(callee.Name(), args)
	}
	return e.emitUserCallExpr(callee, args)
}

func (e *emitter) emitBuiltinExpr(call *ast.CallExpr) (string, bool) {
	id, ok := unparenExpr(call.Fun).(*ast.Ident)
	if !ok {
		return "", false
	}
	b, ok := e.unit.Pkg.TypesInfo.Uses[id].(*types.Builtin)
	if !ok {
		return "", false
	}
	switch b.Name() {
	case "len":
		return e.emitLenCall(call.Args[0]), true
	case "make":
		return e.emitMakeCall(call), true
	case "min", "max":
		return e.emitMinMaxCall(b.Name(), call.Args), true
	default:
		return "", false
	}
}

func (e *emitter) emitLenCall(arg ast.Expr) string {
	if isArr, n := arrayLenOf(e.exprType(arg)); isArr {
		return fmt.Sprintf("(%d : Int)", n)
	}
	return fmt.Sprintf("(%s %s)", e.rt("sLen"), e.emitExpr(arg, nil))
}

func (e *emitter) emitMakeCall(call *ast.CallExpr) string {
	slType, ok := e.exprType(call).Underlying().(*types.Slice)
	if !ok {
		return "()"
	}
	nNat := e.toNatExpr(e.emitExpr(call.Args[1], nil), e.exprType(call.Args[1]))
	return fmt.Sprintf("(%s (%s %s %s))", e.rt("sliceOf"), e.rt("mkArr"), nNat, e.zeroVal(slType.Elem()))
}

func (e *emitter) emitMinMaxCall(name string, args []ast.Expr) string {
	opT := e.exprType(args[0])
	cur := e.emitExpr(args[0], opT)
	for _, a := range args[1:] {
		next := e.emitExpr(a, opT)
		if name == "min" {
			cur = fmt.Sprintf("(if decide (%s < %s) then %s else %s)", cur, next, cur, next)
		} else {
			cur = fmt.Sprintf("(if decide (%s < %s) then %s else %s)", next, cur, cur, next)
		}
	}
	return cur
}

func (e *emitter) emitBinaryGetExpr(call *ast.CallExpr) (string, bool) {
	sel, ok := unparenExpr(call.Fun).(*ast.SelectorExpr)
	if !ok {
		return "", false
	}
	pkgPath, order, ok := checker.BinaryOrderOf(e.unit.Pkg, sel.X)
	if !ok || pkgPath != "encoding/binary" {
		return "", false
	}
	helper, okH := binarySliceGetHelper(order, sel.Sel.Name)
	if !okH || len(call.Args) != 1 {
		return "", false
	}
	return fmt.Sprintf("(%s %s)", e.rt(helper), e.emitExpr(call.Args[0], nil)), true
}

func (e *emitter) emitBitsCall(name string, args []ast.Expr) string {
	switch name {
	case "RotateLeft32":
		return fmt.Sprintf("(%s %s %s)", e.rt("rotl32"), e.emitExpr(args[0], nil), e.toIntExpr(e.emitExpr(args[1], nil), e.exprType(args[1])))
	case "RotateLeft64":
		return fmt.Sprintf("(%s %s %s)", e.rt("rotl64"), e.emitExpr(args[0], nil), e.toIntExpr(e.emitExpr(args[1], nil), e.exprType(args[1])))
	case "Mul64":
		return fmt.Sprintf("(%s %s %s)", e.rt("mul64"), e.emitExpr(args[0], nil), e.emitExpr(args[1], nil))
	case "Add64":
		return fmt.Sprintf("(%s %s %s %s)", e.rt("add64"), e.emitExpr(args[0], nil), e.emitExpr(args[1], nil), e.emitExpr(args[2], nil))
	case "Sub64":
		return fmt.Sprintf("(%s %s %s %s)", e.rt("sub64"), e.emitExpr(args[0], nil), e.emitExpr(args[1], nil), e.emitExpr(args[2], nil))
	case "OnesCount8":
		return fmt.Sprintf("(%s (%s %s))", e.rt("onesCount32"), e.rt("u8ToU32"), e.emitExpr(args[0], nil))
	default:
		return fmt.Sprintf("(%s %s)", e.rt(bitsUnaryHelper(name)), e.emitExpr(args[0], nil))
	}
}

func (e *emitter) emitUserCallExpr(callee *types.Func, args []ast.Expr) string {
	calleeName := e.qualifyFunc(callee)
	sig, ok := callee.Type().(*types.Signature)
	if !ok {
		return calleeName
	}
	paramTypes := signatureParamTypes(sig)
	rendered := make([]string, 0, len(args))
	for i, arg := range args {
		var pt types.Type
		if i < len(paramTypes) {
			pt = paramTypes[i]
		}
		rendered = append(rendered, e.emitCallArg(arg, pt))
	}
	if len(rendered) == 0 {
		return calleeName
	}
	return "(" + calleeName + " " + strings.Join(rendered, " ") + ")"
}

func (e *emitter) emitCallArg(arg ast.Expr, pt types.Type) string {
	a := unparenExpr(arg)
	if call, ok := a.(*ast.CallExpr); ok {
		if tv, okT := e.unit.Pkg.TypesInfo.Types[call.Fun]; okT && tv.IsType() && len(call.Args) == 1 {
			if _, isPtr := tv.Type.(*types.Pointer); isPtr {
				return e.emitExpr(call.Args[0], pt)
			}
		}
	}
	return e.emitExpr(arg, pt)
}

func (e *emitter) qualifyFunc(callee *types.Func) string {
	if callee.Pkg() == e.unit.Pkg.Types {
		if fd, ok := e.unit.FuncByObj[callee]; ok {
			return fd.LeanName
		}
		return ir.LeanFuncName(callee)
	}
	if sum, ok := e.summaries[callee]; ok {
		return e.unit.Namespace + "." + sum.UnitName + "." + sum.LeanName
	}
	return ir.LeanFuncName(callee)
}

func signatureParamTypes(sig *types.Signature) []types.Type {
	var out []types.Type
	if sig.Recv() != nil {
		out = append(out, sig.Recv().Type())
	}
	for v := range sig.Params().Variables() {
		out = append(out, v.Type())
	}
	return out
}

func leanBasicOrInt(t types.Type) string {
	if t == nil {
		return "Int"
	}
	if b, ok := t.Underlying().(*types.Basic); ok {
		return basicLeanType(b.Kind())
	}
	return "Int"
}

func pickConcrete(a, b types.Type) types.Type {
	if a != nil && !isUntyped(a) {
		return a
	}
	if b != nil {
		return b
	}
	return a
}

func isUntyped(t types.Type) bool {
	b, ok := t.(*types.Basic)
	return ok && (b.Info()&types.IsUntyped) != 0
}

func isSliceType(t types.Type) bool {
	if t == nil {
		return false
	}
	_, ok := t.Underlying().(*types.Slice)
	return ok
}

func arrayLenOf(t types.Type) (bool, int64) {
	if t == nil {
		return false, 0
	}
	u := t.Underlying()
	if ptr, isPtr := u.(*types.Pointer); isPtr {
		u = ptr.Elem().Underlying()
	}
	if arr, isArr := u.(*types.Array); isArr {
		return true, arr.Len()
	}
	return false, 0
}

func fieldTypeByName(st *types.Struct, name string) types.Type {
	for f := range st.Fields() {
		if f.Name() == name {
			return f.Type()
		}
	}
	return nil
}

func evalConstInt(info *types.Info, e ast.Expr) (int64, bool) {
	if tv, ok := info.Types[e]; ok && tv.Value != nil && tv.Value.Kind() == constant.Int {
		return constant.Int64Val(tv.Value)
	}
	return 0, false
}

func unparenExpr(e ast.Expr) ast.Expr {
	for {
		p, ok := e.(*ast.ParenExpr)
		if !ok {
			return e
		}
		e = p.X
	}
}
