package checker

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"

	"gosuda.org/pqc/tools/go2lean/internal/ir"
	"gosuda.org/pqc/tools/go2lean/internal/loader"
)

type mutCallChecker struct {
	unit          *ir.UnitIR
	exprStmtCalls map[*ast.CallExpr]bool
	valStmtCalls  map[*ast.CallExpr]bool
	summaries     map[*types.Func]*ir.FuncSummary
}

// CheckMutCallPositions verifies that copy/clear/binary.PutUint* only appear as
// standalone expression statements, that mutating user calls never appear inside
// compound expressions or compound conditions, and that all mutating writeback
// targets are single-layer writable lvalues (no nested sub-slice writebacks).
func CheckMutCallPositions(unit *ir.UnitIR, summaries map[*types.Func]*ir.FuncSummary) error {
	for _, fn := range unit.Funcs {
		if err := checkFuncMutCalls(unit, fn, summaries); err != nil {
			return err
		}
	}
	return nil
}

func checkFuncMutCalls(unit *ir.UnitIR, fn *ir.FuncDecl, summaries map[*types.Func]*ir.FuncSummary) error {
	if fn.Decl == nil || fn.Decl.Body == nil {
		return nil
	}
	mc := mutCallChecker{
		unit:          unit,
		exprStmtCalls: make(map[*ast.CallExpr]bool),
		valStmtCalls:  make(map[*ast.CallExpr]bool),
		summaries:     summaries,
	}
	ast.Inspect(fn.Decl.Body, func(n ast.Node) bool {
		mc.recordAllowedSite(n)
		return true
	})
	var firstErr error
	ast.Inspect(fn.Decl.Body, func(n ast.Node) bool {
		if firstErr != nil {
			return false
		}
		if call, ok := n.(*ast.CallExpr); ok {
			firstErr = mc.checkCall(call)
		}
		return firstErr == nil
	})
	return firstErr
}

func (mc mutCallChecker) recordAllowedSite(n ast.Node) {
	switch s := n.(type) {
	case *ast.ExprStmt:
		markUnparenCall(mc.exprStmtCalls, s.X)
	case *ast.AssignStmt:
		if len(s.Rhs) == 1 {
			markUnparenCall(mc.valStmtCalls, s.Rhs[0])
		}
	case *ast.ReturnStmt:
		if len(s.Results) == 1 {
			markUnparenCall(mc.valStmtCalls, s.Results[0])
		}
	case *ast.IfStmt:
		mc.recordIfCondCall(s.Cond)
	}
}

func (mc mutCallChecker) recordIfCondCall(cond ast.Expr) {
	c := unparen(cond)
	if u, ok := c.(*ast.UnaryExpr); ok && u.Op == token.NOT {
		c = unparen(u.X)
	}
	markUnparenCall(mc.valStmtCalls, c)
}

func markUnparenCall(dst map[*ast.CallExpr]bool, e ast.Expr) {
	if call, ok := unparen(e).(*ast.CallExpr); ok {
		dst[call] = true
	}
}

func (mc mutCallChecker) checkCall(call *ast.CallExpr) error {
	pos := loader.FileForPos(mc.unit.Pkg, mc.unit.RepoRoot, call)
	if handled, err := mc.checkMutBuiltinCall(pos, call); handled || err != nil {
		return err
	}
	return mc.checkUserMutCall(pos, call)
}

func (mc mutCallChecker) checkMutBuiltinCall(pos string, call *ast.CallExpr) (bool, error) {
	switch {
	case isBuiltinCall(mc.unit.Pkg, call, "copy"):
		return true, mc.verifyExprStmtTarget(pos, call, "copy(...) used in expression context rejected (must be standalone statement)")
	case isBuiltinCall(mc.unit.Pkg, call, "clear"):
		return true, mc.verifyExprStmtTarget(pos, call, "clear(...) must be standalone statement")
	case isBinaryPutCall(mc.unit.Pkg, call):
		return true, mc.verifyExprStmtTarget(pos, call, "binary PutUint* must be standalone statement")
	default:
		return false, nil
	}
}

func (mc mutCallChecker) verifyExprStmtTarget(pos string, call *ast.CallExpr, msg string) error {
	if !mc.exprStmtCalls[call] {
		return fmt.Errorf("go2lean: %s: %s", pos, msg)
	}
	if len(call.Args) == 0 {
		return nil
	}
	return validateMutWritebackTarget(mc.unit, call.Args[0])
}

func (mc mutCallChecker) checkUserMutCall(pos string, call *ast.CallExpr) error {
	callee, args := ResolveCallTarget(mc.unit.Pkg, call)
	if callee == nil {
		return nil
	}
	calleeMut := lookupCalleeMut(callee, mc.unit.FuncByObj, mc.summaries)
	if len(calleeMut) == 0 {
		return nil
	}
	if !mc.exprStmtCalls[call] && !mc.valStmtCalls[call] {
		return fmt.Errorf("go2lean: %s: mutating call %s(...) rejected in compound expression or condition", pos, callee.Name())
	}
	for idx := range calleeMut {
		if idx < len(args) {
			if err := validateMutWritebackTarget(mc.unit, args[idx]); err != nil {
				return err
			}
		}
	}
	return nil
}

func validateMutWritebackTarget(unit *ir.UnitIR, arg ast.Expr) error {
	pos := loader.FileForPos(unit.Pkg, unit.RepoRoot, arg)
	cur := peelWritebackWrappers(unit, arg)
	if sl, isSl := cur.(*ast.SliceExpr); isSl {
		return validateSliceExprWriteback(pos, sl)
	}
	if call, isCall := cur.(*ast.CallExpr); isCall && isSliceRangeHelper(call) && len(call.Args) == 3 {
		return validateSubSliceBase(pos, call.Args[0])
	}
	if !isPlainWritableLValue(cur) {
		return fmt.Errorf("go2lean: %s: non-lvalue mutating argument rejected", pos)
	}
	return nil
}

func validateSliceExprWriteback(pos string, sl *ast.SliceExpr) error {
	if sl.Slice3 {
		return fmt.Errorf("go2lean: %s: 3-index slice writeback rejected in Go2Lean-Pure", pos)
	}
	return validateSubSliceBase(pos, sl.X)
}

func validateSubSliceBase(pos string, base ast.Expr) error {
	if isSubSliceExpr(base) {
		return fmt.Errorf("go2lean: %s: nested sub-slice writeback rejected in Go2Lean-Pure", pos)
	}
	if !isPlainWritableLValue(base) {
		return fmt.Errorf("go2lean: %s: non-lvalue slice writeback target rejected", pos)
	}
	return nil
}

func peelWritebackWrappers(unit *ir.UnitIR, e ast.Expr) ast.Expr {
	cur := unparen(e)
	for {
		if un, ok := cur.(*ast.UnaryExpr); ok && un.Op == token.AND {
			cur = unparen(un.X)
			continue
		}
		if call, ok := cur.(*ast.CallExpr); ok && len(call.Args) == 1 {
			if tv, okT := unit.Pkg.TypesInfo.Types[call.Fun]; okT && tv.IsType() {
				cur = unparen(call.Args[0])
				continue
			}
		}
		return cur
	}
}

func isPlainWritableLValue(e ast.Expr) bool {
	switch x := unparen(e).(type) {
	case *ast.Ident:
		return true
	case *ast.StarExpr:
		return isPlainWritableLValue(x.X)
	case *ast.IndexExpr:
		return isPlainWritableLValue(x.X)
	case *ast.SelectorExpr:
		return isPlainWritableLValue(x.X)
	default:
		return false
	}
}
