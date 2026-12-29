package checker

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/packages"

	"gosuda.org/pqc/tools/go2lean/internal/ir"
	"gosuda.org/pqc/tools/go2lean/internal/loader"
)

type globalWriteChecker struct {
	unit      *ir.UnitIR
	globals   map[*types.Var]bool
	aliases   map[*types.Var]bool
	summaries map[*types.Func]*ir.FuncSummary
}

// checkTablesReadOnlyHardened verifies that no file in unit.Pkg mutates any
// package-level table global directly, via address-of, via sliced mutating calls,
// or via a mutated local slice alias.
func checkTablesReadOnlyHardened(unit *ir.UnitIR, summaries map[*types.Func]*ir.FuncSummary) error {
	if len(unit.Tables) == 0 {
		return nil
	}
	refGlobals := make(map[*types.Var]bool, len(unit.Tables))
	for _, tb := range unit.Tables {
		refGlobals[tb.Obj] = true
	}
	for _, f := range unit.Pkg.Syntax {
		gc := globalWriteChecker{
			unit:      unit,
			globals:   refGlobals,
			aliases:   collectFileGlobalAliases(unit.Pkg, f, refGlobals),
			summaries: summaries,
		}
		if err := gc.scanFile(f); err != nil {
			return err
		}
	}
	return nil
}

func (g *globalWriteChecker) scanFile(f *ast.File) error {
	var foundErr error
	ast.Inspect(f, func(n ast.Node) bool {
		if foundErr != nil {
			return false
		}
		foundErr = g.checkNode(n)
		return foundErr == nil
	})
	return foundErr
}

func collectFileGlobalAliases(pkg *packages.Package, f *ast.File, globals map[*types.Var]bool) map[*types.Var]bool {
	aliases := make(map[*types.Var]bool)
	changed := true
	for changed {
		changed = false
		ast.Inspect(f, func(n ast.Node) bool {
			if scanGlobalAliasNode(pkg, n, globals, aliases) {
				changed = true
			}
			return true
		})
	}
	return aliases
}

func scanGlobalAliasNode(pkg *packages.Package, n ast.Node, globals, aliases map[*types.Var]bool) bool {
	switch x := n.(type) {
	case *ast.ValueSpec:
		return scanGlobalValueSpec(pkg, x, globals, aliases)
	case *ast.AssignStmt:
		return scanGlobalAssignStmt(pkg, x, globals, aliases)
	}
	return false
}

func scanGlobalValueSpec(pkg *packages.Package, vs *ast.ValueSpec, globals, aliases map[*types.Var]bool) bool {
	changed := false
	for i, id := range vs.Names {
		v, ok := pkg.TypesInfo.Defs[id].(*types.Var)
		if !ok || i >= len(vs.Values) || aliases[v] {
			continue
		}
		if exprAliasesGlobal(pkg, vs.Values[i], globals, aliases) && isMutObservableParamType(v.Type()) {
			aliases[v] = true
			changed = true
		}
	}
	return changed
}

func scanGlobalAssignStmt(pkg *packages.Package, as *ast.AssignStmt, globals, aliases map[*types.Var]bool) bool {
	changed := false
	for i, lhs := range as.Lhs {
		v := assignedIdentVar(pkg, lhs)
		if v == nil || aliases[v] || !isMutObservableParamType(v.Type()) {
			continue
		}
		rhs := assignRHSForIndex(as, i)
		if rhs != nil && exprAliasesGlobal(pkg, rhs, globals, aliases) {
			aliases[v] = true
			changed = true
		}
	}
	return changed
}

func assignRHSForIndex(as *ast.AssignStmt, idx int) ast.Expr {
	if len(as.Rhs) == len(as.Lhs) {
		return as.Rhs[idx]
	}
	if len(as.Rhs) == 1 {
		return as.Rhs[0]
	}
	return nil
}

func exprAliasesGlobal(pkg *packages.Package, rhs ast.Expr, globals, aliases map[*types.Var]bool) bool {
	for src := range collectAliasSourceVars(pkg, rhs) {
		if globals[src] || aliases[src] {
			return true
		}
	}
	return false
}

func (g *globalWriteChecker) checkNode(n ast.Node) error {
	switch s := n.(type) {
	case *ast.AssignStmt:
		return g.checkAssign(s)
	case *ast.IncDecStmt:
		return g.rejectGlobalOrAliasWrite(s.X)
	case *ast.UnaryExpr:
		if s.Op == token.AND {
			return g.rejectIfGlobalOrAlias(s.X)
		}
	case *ast.CallExpr:
		return g.checkCall(s)
	}
	return nil
}

func (g *globalWriteChecker) checkAssign(as *ast.AssignStmt) error {
	for _, lhs := range as.Lhs {
		if err := g.rejectGlobalOrAliasWrite(lhs); err != nil {
			return err
		}
	}
	return nil
}

func (g *globalWriteChecker) rejectGlobalOrAliasWrite(expr ast.Expr) error {
	root, indirect := RootVarOfExpr(g.unit.Pkg, expr)
	if root == nil {
		return nil
	}
	if g.globals[root] || (g.aliases[root] && indirect) {
		return fmt.Errorf("go2lean: %s: write to mutable package global %q rejected",
			loader.FileForPos(g.unit.Pkg, g.unit.RepoRoot, expr), root.Name())
	}
	return nil
}

func (g *globalWriteChecker) rejectIfGlobalOrAlias(expr ast.Expr) error {
	root, _ := RootVarOfExpr(g.unit.Pkg, expr)
	if root != nil && (g.globals[root] || g.aliases[root]) {
		return fmt.Errorf("go2lean: %s: write or address-of mutable package global %q rejected",
			loader.FileForPos(g.unit.Pkg, g.unit.RepoRoot, expr), root.Name())
	}
	return nil
}

func (g *globalWriteChecker) checkCall(call *ast.CallExpr) error {
	if isMutatingBuiltinOrBinary(g.unit.Pkg, call) {
		return g.rejectIfGlobalOrAlias(call.Args[0])
	}
	if isReadOnlyBuiltinOrBinary(g.unit.Pkg, call) {
		return nil
	}
	callee, args := ResolveCallTarget(g.unit.Pkg, call)
	if callee == nil {
		return g.rejectAnySlicedGlobalArg(call.Args)
	}
	if callee.Pkg() != nil && (callee.Pkg().Path() == "runtime" || callee.Pkg().Path() == "math/bits") {
		return nil
	}
	calleeMut, known := lookupCalleeMutKnown(callee, g.unit.FuncByObj, g.summaries)
	if !known {
		return g.rejectAnySlicedGlobalArg(args)
	}
	return g.checkCalleeMutPositions(calleeMut, args)
}

func (g *globalWriteChecker) checkCalleeMutPositions(calleeMut map[int]bool, args []ast.Expr) error {
	for pos := range calleeMut {
		if pos >= len(args) {
			continue
		}
		if err := g.rejectIfGlobalOrAlias(args[pos]); err != nil {
			return err
		}
	}
	return nil
}

func isReadOnlyBuiltinOrBinary(pkg *packages.Package, call *ast.CallExpr) bool {
	if tv, ok := pkg.TypesInfo.Types[call.Fun]; ok && tv.IsType() {
		return true
	}
	if id, ok := unparen(call.Fun).(*ast.Ident); ok {
		if _, isB := pkg.TypesInfo.Uses[id].(*types.Builtin); isB {
			return true
		}
	}
	return isAllowedBinaryCall(pkg, call) && !isBinaryPutCall(pkg, call)
}

func (g *globalWriteChecker) rejectAnySlicedGlobalArg(args []ast.Expr) error {
	for _, arg := range args {
		if !isMutObservableParamType(g.unit.Pkg.TypesInfo.TypeOf(arg)) {
			continue
		}
		if err := g.rejectIfGlobalOrAlias(arg); err != nil {
			return err
		}
	}
	return nil
}
