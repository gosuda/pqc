package checker

import (
	"go/ast"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/packages"

	"gosuda.org/pqc/tools/go2lean/internal/ir"
)

func matchGeometricFor(pkg *packages.Package, fs *ast.ForStmt, posInits map[*types.Var]bool) (*ir.LoopInfo, bool) {
	if fs.Cond == nil {
		return nil, false
	}
	if info, ok := matchInitGeometricFor(pkg, fs); ok {
		return info, true
	}
	return matchBareGeometricFor(pkg, fs, posInits)
}

func matchInitGeometricFor(pkg *packages.Package, fs *ast.ForStmt) (*ir.LoopInfo, bool) {
	varID, loExpr, ok := extractForInit(fs.Init)
	if !ok || fs.Post == nil {
		return nil, false
	}
	varName := varID.Name
	if assignsVar(pkg, fs.Body.List, varName) {
		return nil, false
	}
	if isShiftStep(pkg, fs.Post, varName, token.SHL) && isPositiveConst(pkg, loExpr) && isUpperBoundCond(fs.Cond, varName) {
		return buildFuelForInit(fs, varName, loExpr, 64), true
	}
	if isShiftStep(pkg, fs.Post, varName, token.SHR) && isPositiveLowerCond(pkg, fs.Cond, varName) {
		return buildFuelForInit(fs, varName, loExpr, 64), true
	}
	return nil, false
}

func matchBareGeometricFor(pkg *packages.Package, fs *ast.ForStmt, posInits map[*types.Var]bool) (*ir.LoopInfo, bool) {
	if fs.Init != nil || fs.Post != nil || bodyHasTopLevelContinue(fs.Body.List) {
		return nil, false
	}
	if v, ok := matchBodyDoublingLoop(pkg, fs, posInits); ok {
		info := buildFuelLoop(fs, 64)
		info.VarName = v
		return info, true
	}
	if v, ok := matchBodyRightShiftLoop(pkg, fs); ok {
		info := buildFuelLoop(fs, 64)
		info.VarName = v
		return info, true
	}
	return nil, false
}

func buildFuelForInit(fs *ast.ForStmt, varName string, loExpr ast.Expr, fuel int) *ir.LoopInfo {
	info := buildFuelLoop(fs, fuel)
	info.VarName = varName
	info.LoExpr = loExpr
	return info
}

func matchBodyDoublingLoop(pkg *packages.Package, fs *ast.ForStmt, posInits map[*types.Var]bool) (string, bool) {
	id, ok := upperBoundIdent(fs.Cond)
	if !ok {
		return "", false
	}
	obj, okObj := pkg.TypesInfo.Uses[id].(*types.Var)
	if !okObj || !posInits[obj] || countVarWrites(pkg, fs.Body.List, id.Name) != 1 {
		return "", false
	}
	for _, st := range fs.Body.List {
		if isDoublingStmt(pkg, st, id.Name) {
			return id.Name, true
		}
	}
	return "", false
}

func upperBoundIdent(cond ast.Expr) (*ast.Ident, bool) {
	bin, ok := cond.(*ast.BinaryExpr)
	if !ok || (bin.Op != token.LSS && bin.Op != token.LEQ) {
		return nil, false
	}
	id, ok := bin.X.(*ast.Ident)
	return id, ok
}

func matchBodyRightShiftLoop(pkg *packages.Package, fs *ast.ForStmt) (string, bool) {
	bin, ok := fs.Cond.(*ast.BinaryExpr)
	if !ok {
		return "", false
	}
	id, ok := bin.X.(*ast.Ident)
	if !ok || !isPositiveLowerCond(pkg, fs.Cond, id.Name) || countVarWrites(pkg, fs.Body.List, id.Name) != 1 {
		return "", false
	}
	for _, st := range fs.Body.List {
		if isShiftStep(pkg, st, id.Name, token.SHR) {
			return id.Name, true
		}
	}
	return "", false
}

func isUpperBoundCond(cond ast.Expr, varName string) bool {
	id, ok := upperBoundIdent(cond)
	return ok && id.Name == varName
}

func isPositiveLowerCond(pkg *packages.Package, cond ast.Expr, varName string) bool {
	bin, ok := cond.(*ast.BinaryExpr)
	if !ok {
		return false
	}
	id, okID := bin.X.(*ast.Ident)
	if !okID || id.Name != varName {
		return false
	}
	if bin.Op == token.GTR {
		return isNonNegConst(pkg, bin.Y)
	}
	if bin.Op == token.GEQ {
		return isPositiveConst(pkg, bin.Y)
	}
	return false
}

func isDoublingStmt(pkg *packages.Package, st ast.Stmt, varName string) bool {
	as, ok := st.(*ast.AssignStmt)
	if !ok || !isSingleIdentAssign(as, varName) {
		return false
	}
	return isDoublingOp(pkg, as.Tok, as.Rhs[0], varName)
}

func isSingleIdentAssign(as *ast.AssignStmt, varName string) bool {
	if len(as.Lhs) != 1 || len(as.Rhs) != 1 {
		return false
	}
	lhs, ok := as.Lhs[0].(*ast.Ident)
	return ok && lhs.Name == varName
}

func isDoublingOp(pkg *packages.Package, tok token.Token, rhs ast.Expr, varName string) bool {
	switch tok {
	case token.SHL_ASSIGN:
		return isPositiveConst(pkg, rhs)
	case token.MUL_ASSIGN:
		return isAtLeastTwoConst(pkg, rhs)
	case token.ADD_ASSIGN:
		id, ok := unparen(rhs).(*ast.Ident)
		return ok && id.Name == varName
	case token.ASSIGN:
		return isVarMulByTwo(pkg, rhs, varName)
	default:
		return false
	}
}

func isVarMulByTwo(pkg *packages.Package, expr ast.Expr, varName string) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok {
		return false
	}
	if bin.Op == token.ADD {
		return isSameIdent(bin.X, varName) && isSameIdent(bin.Y, varName)
	}
	if bin.Op != token.MUL {
		return false
	}
	return (isSameIdent(bin.X, varName) && isAtLeastTwoConst(pkg, bin.Y)) ||
		(isSameIdent(bin.Y, varName) && isAtLeastTwoConst(pkg, bin.X))
}

func isSameIdent(e ast.Expr, name string) bool {
	id, ok := e.(*ast.Ident)
	return ok && id.Name == name
}

func isShiftStep(pkg *packages.Package, post ast.Stmt, varName string, wantOp token.Token) bool {
	as, ok := post.(*ast.AssignStmt)
	if !ok || !isSingleIdentAssign(as, varName) {
		return false
	}
	wantTok := token.SHL_ASSIGN
	if wantOp == token.SHR {
		wantTok = token.SHR_ASSIGN
	}
	return as.Tok == wantTok && isPositiveConst(pkg, as.Rhs[0])
}
