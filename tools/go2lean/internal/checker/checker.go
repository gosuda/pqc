package checker

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"

	"gosuda.org/pqc/tools/go2lean/internal/ir"
	"gosuda.org/pqc/tools/go2lean/internal/loader"
	"gosuda.org/pqc/tools/go2lean/internal/sanitize"
)

// CheckUnit validates every declaration in unit against the strict Go2Lean-Pure subset:
// fixed-width integer/bool/string/array/slice/struct types only, zero floats/unsafe/
// concurrency/defer/panic/recover, strictly read-only package globals, structural loops,
// sound call-site and local aliasing, and verified required_core_symbols.
func CheckUnit(unit *ir.UnitIR, summaries map[*types.Func]*ir.FuncSummary) error {
	if err := checkUnitDecls(unit); err != nil {
		return err
	}
	fc := funcChecker{
		unit:      unit,
		fuelMap:   ExtractFuelAnnotations(unit.Pkg),
		summaries: summaries,
	}
	if err := fc.checkAll(); err != nil {
		return err
	}
	return runUnitPostChecks(unit, summaries)
}

func checkUnitDecls(unit *ir.UnitIR) error {
	for _, td := range unit.Types {
		if err := validatePureType(td.Type, false); err != nil {
			return fmt.Errorf("go2lean: unit %s type %s: %w", unit.Spec.Name, td.GoName, err)
		}
	}
	for _, tb := range unit.Tables {
		if err := validatePureType(tb.Obj.Type(), false); err != nil {
			return fmt.Errorf("go2lean: unit %s table %s: %w", unit.Spec.Name, tb.GoName, err)
		}
	}
	return nil
}

func runUnitPostChecks(unit *ir.UnitIR, summaries map[*types.Func]*ir.FuncSummary) error {
	ComputeMutParams(unit, summaries)
	if err := CheckMutCallPositions(unit, summaries); err != nil {
		return err
	}
	if err := CheckRangeArrayMutation(unit, summaries); err != nil {
		return err
	}
	if err := CheckLocalAliases(unit, summaries); err != nil {
		return err
	}
	if err := CheckAliases(unit, summaries); err != nil {
		return err
	}
	if err := checkTablesReadOnlyHardened(unit, summaries); err != nil {
		return err
	}
	return checkRequiredSymbols(unit)
}

type funcChecker struct {
	unit      *ir.UnitIR
	fuelMap   map[FuelKey]int
	summaries map[*types.Func]*ir.FuncSummary
}

func (fc funcChecker) checkAll() error {
	for _, fn := range fc.unit.Funcs {
		if err := fc.check(fn); err != nil {
			return err
		}
	}
	return nil
}

type walkState struct {
	fc       funcChecker
	fn       *ir.FuncDecl
	scope    map[string]*types.Var
	posInits map[*types.Var]bool
	inSwitch bool
}

func (ws walkState) childScope() walkState {
	nextScope := make(map[string]*types.Var, len(ws.scope))
	maps.Copy(nextScope, ws.scope)
	nextPos := make(map[*types.Var]bool, len(ws.posInits))
	maps.Copy(nextPos, ws.posInits)
	ws.scope = nextScope
	ws.posInits = nextPos
	return ws
}

func (fc funcChecker) check(fn *ir.FuncDecl) error {
	if fn.Decl == nil || fn.Decl.Body == nil {
		return fmt.Errorf("go2lean: unit %s function %s has no body", fc.unit.Spec.Name, fn.GoKey)
	}
	if err := checkFuncSignature(fc.unit, fn); err != nil {
		return err
	}
	fn.Loops = make(map[ast.Node]*ir.LoopInfo)
	ws := walkState{
		fc:       fc,
		fn:       fn,
		scope:    initFuncScope(fn),
		posInits: make(map[*types.Var]bool),
	}
	return ws.checkStmts(fn.Decl.Body.List)
}

func initFuncScope(fn *ir.FuncDecl) map[string]*types.Var {
	scope := make(map[string]*types.Var, len(fn.Params)+len(fn.Returns))
	for _, p := range fn.Params {
		if p.Obj != nil && p.GoName != "" && p.GoName != "_" {
			scope[sanitize.Ident(p.Obj.Name())] = p.Obj
		}
	}
	for _, r := range fn.Returns {
		if r.Obj != nil && r.GoName != "" && r.GoName != "_" {
			scope[sanitize.Ident(r.Obj.Name())] = r.Obj
		}
	}
	return scope
}

func checkFuncSignature(unit *ir.UnitIR, fn *ir.FuncDecl) error {
	for _, p := range fn.Params {
		if err := validatePureType(p.Type, true); err != nil {
			return fmt.Errorf("go2lean: %s: param %s: %w", loader.FileForPos(unit.Pkg, unit.RepoRoot, fn.Decl), p.GoName, err)
		}
	}
	for _, r := range fn.Returns {
		if err := validatePureType(r.Type, false); err != nil {
			return fmt.Errorf("go2lean: %s: return %s: %w", loader.FileForPos(unit.Pkg, unit.RepoRoot, fn.Decl), r.GoName, err)
		}
	}
	return nil
}

func (ws *walkState) checkStmts(stmts []ast.Stmt) error {
	for _, st := range stmts {
		if err := ws.checkStmt(st); err != nil {
			return err
		}
	}
	return nil
}

func (ws *walkState) checkStmt(st ast.Stmt) error {
	if st == nil {
		return nil
	}
	if err := checkForbiddenStmt(ws.fc.unit, st, ws.inSwitch); err != nil {
		return err
	}
	switch s := st.(type) {
	case *ast.EmptyStmt, *ast.BranchStmt:
		return nil
	case *ast.DeclStmt:
		return ws.checkDeclStmt(s)
	case *ast.AssignStmt:
		return ws.checkAssignStmt(s)
	case *ast.IncDecStmt:
		return ws.checkIncDecStmt(s)
	case *ast.ExprStmt:
		return ws.checkExprTree(s.X)
	case *ast.ReturnStmt:
		return ws.checkExprSlice(s.Results)
	default:
		return ws.checkControlStmt(st)
	}
}

func (ws *walkState) checkControlStmt(st ast.Stmt) error {
	switch s := st.(type) {
	case *ast.BlockStmt:
		child := ws.childScope()
		err := child.checkStmts(s.List)
		ws.invalidatePosInitsFrom(s)
		return err
	case *ast.IfStmt:
		return ws.checkIfStmt(s)
	case *ast.SwitchStmt:
		return ws.checkSwitchStmt(s)
	case *ast.ForStmt:
		return ws.checkForStmt(s)
	case *ast.RangeStmt:
		return ws.checkRangeStmt(s)
	default:
		pos := loader.FileForPos(ws.fc.unit.Pkg, ws.fc.unit.RepoRoot, st)
		return fmt.Errorf("go2lean: %s: unsupported statement %T rejected in Go2Lean-Pure", pos, st)
	}
}

func (ws *walkState) checkDeclStmt(ds *ast.DeclStmt) error {
	gd, ok := ds.Decl.(*ast.GenDecl)
	if !ok {
		return nil
	}
	for _, sp := range gd.Specs {
		vs, okV := sp.(*ast.ValueSpec)
		if !okV {
			continue
		}
		if err := ws.checkValueSpec(vs); err != nil {
			return err
		}
	}
	return nil
}

func (ws *walkState) checkValueSpec(vs *ast.ValueSpec) error {
	if err := ws.checkExprSlice(vs.Values); err != nil {
		return err
	}
	for i, id := range vs.Names {
		if err := ws.defineVar(id); err != nil {
			return err
		}
		if i < len(vs.Values) {
			ws.trackPosInit(id, vs.Values[i])
		}
	}
	return nil
}

func (ws *walkState) checkAssignStmt(as *ast.AssignStmt) error {
	if err := ws.checkExprSlice(as.Rhs); err != nil {
		return err
	}
	for _, lhs := range as.Lhs {
		if err := ws.checkAssignLHS(lhs); err != nil {
			return err
		}
	}
	if err := checkMultiAssignOverlap(ws.fc.unit, as); err != nil {
		return err
	}
	ws.invalidatePosInitsFrom(as)
	return ws.defineAssignLHS(as)
}

func (ws *walkState) defineAssignLHS(as *ast.AssignStmt) error {
	for i, lhs := range as.Lhs {
		id, ok := unparen(lhs).(*ast.Ident)
		if !ok || id.Name == "_" {
			continue
		}
		if err := ws.defineVar(id); err != nil {
			return err
		}
		ws.updateAssignPosInit(as, id, i)
	}
	return nil
}

func (ws *walkState) checkAssignLHS(lhs ast.Expr) error {
	if err := ws.checkExprTree(lhs); err != nil {
		return err
	}
	if id, ok := unparen(lhs).(*ast.Ident); ok && id.Name == "_" {
		return nil
	}
	if !isPlainWritableLValue(lhs) {
		return fmt.Errorf("go2lean: %s: non-lvalue assignment target rejected in Go2Lean-Pure",
			loader.FileForPos(ws.fc.unit.Pkg, ws.fc.unit.RepoRoot, lhs))
	}
	return rejectAnyPackageGlobalWrite(ws.fc.unit, lhs)
}

func (ws *walkState) checkIncDecStmt(s *ast.IncDecStmt) error {
	if err := ws.checkExprTree(s.X); err != nil {
		return err
	}
	if !isPlainWritableLValue(s.X) {
		return fmt.Errorf("go2lean: %s: non-lvalue inc/dec target rejected",
			loader.FileForPos(ws.fc.unit.Pkg, ws.fc.unit.RepoRoot, s.X))
	}
	ws.invalidatePosInitsFrom(s)
	return rejectAnyPackageGlobalWrite(ws.fc.unit, s.X)
}

func (ws *walkState) checkOptAssignInit(initStmt ast.Stmt, kind string) error {
	if initStmt == nil {
		return nil
	}
	if _, isAs := initStmt.(*ast.AssignStmt); !isAs {
		return fmt.Errorf("go2lean: %s: non-assignment %s-init statement rejected",
			loader.FileForPos(ws.fc.unit.Pkg, ws.fc.unit.RepoRoot, initStmt), kind)
	}
	return ws.checkStmt(initStmt)
}

func (ws *walkState) checkIfStmt(s *ast.IfStmt) error {
	child := ws.childScope()
	if err := child.checkOptAssignInit(s.Init, "if"); err != nil {
		return err
	}
	if err := child.checkExprTree(s.Cond); err != nil {
		return err
	}
	thenWS := child.childScope()
	if err := thenWS.checkStmts(s.Body.List); err != nil {
		return err
	}
	if s.Else != nil {
		elseWS := child.childScope()
		if err := elseWS.checkStmt(s.Else); err != nil {
			return err
		}
	}
	ws.invalidatePosInitsFrom(s)
	return nil
}

func (ws *walkState) checkSwitchStmt(s *ast.SwitchStmt) error {
	child := ws.childScope()
	if err := child.checkOptAssignInit(s.Init, "switch"); err != nil {
		return err
	}
	if err := child.checkExprTree(s.Tag); err != nil {
		return err
	}
	for _, item := range s.Body.List {
		if err := child.checkSwitchCase(item); err != nil {
			return err
		}
	}
	ws.invalidatePosInitsFrom(s)
	return nil
}

func (ws *walkState) checkSwitchCase(item ast.Stmt) error {
	cc, ok := item.(*ast.CaseClause)
	if !ok {
		return nil
	}
	if err := ws.checkExprSlice(cc.List); err != nil {
		return err
	}
	caseWS := ws.childScope()
	caseWS.inSwitch = true
	return caseWS.checkStmts(cc.Body)
}

func (ws *walkState) checkForStmt(s *ast.ForStmt) error {
	env := ForCheckEnv{
		Pkg:      ws.fc.unit.Pkg,
		RepoRoot: ws.fc.unit.RepoRoot,
		FuelMap:  ws.fc.fuelMap,
		PosInits: ws.posInits,
	}
	info, err := ClassifyFor(env, s)
	if err != nil {
		return err
	}
	ws.fn.Loops[s] = info

	child := ws.childScope()
	child.inSwitch = false
	if err := child.checkForHeader(s); err != nil {
		return err
	}
	bodyWS := child.childScope()
	bodyWS.invalidatePosInitsFrom(s)
	if err := bodyWS.checkStmts(s.Body.List); err != nil {
		return err
	}
	ws.invalidatePosInitsFrom(s)
	return nil
}

func (ws *walkState) checkForHeader(s *ast.ForStmt) error {
	if s.Init != nil {
		if err := ws.checkStmt(s.Init); err != nil {
			return err
		}
	}
	if err := ws.checkExprTree(s.Cond); err != nil {
		return err
	}
	if s.Post != nil {
		return ws.checkStmt(s.Post)
	}
	return nil
}

func (ws *walkState) checkRangeStmt(s *ast.RangeStmt) error {
	info, err := ClassifyRange(ws.fc.unit.Pkg, ws.fc.unit.RepoRoot, s)
	if err != nil {
		return err
	}
	ws.fn.Loops[s] = info
	if err := ws.checkExprTree(s.X); err != nil {
		return err
	}
	child := ws.childScope()
	child.inSwitch = false
	if err := child.defineRangeVars(s); err != nil {
		return err
	}
	child.invalidatePosInitsFrom(s)
	if err := child.checkStmts(s.Body.List); err != nil {
		return err
	}
	ws.invalidatePosInitsFrom(s)
	return nil
}

func (ws *walkState) defineRangeVars(s *ast.RangeStmt) error {
	if id, ok := s.Key.(*ast.Ident); ok {
		if err := ws.defineVar(id); err != nil {
			return err
		}
	}
	if id, ok := s.Value.(*ast.Ident); ok {
		return ws.defineVar(id)
	}
	return nil
}

func (ws *walkState) defineVar(id *ast.Ident) error {
	if id == nil || id.Name == "_" {
		return nil
	}
	obj, ok := ws.fc.unit.Pkg.TypesInfo.Defs[id].(*types.Var)
	if !ok || obj == nil {
		return nil
	}
	leanName := sanitize.Ident(obj.Name())
	if prev, exists := ws.scope[leanName]; exists && prev != obj {
		return fmt.Errorf("go2lean: %s: variable %q shadows enclosing variable %q (rejected)",
			loader.FileForPos(ws.fc.unit.Pkg, ws.fc.unit.RepoRoot, id), obj.Name(), prev.Name())
	}
	ws.scope[leanName] = obj
	return nil
}

func (ws *walkState) trackPosInit(id *ast.Ident, val ast.Expr) {
	if id == nil || id.Name == "_" {
		return
	}
	obj, ok := ws.fc.unit.Pkg.TypesInfo.Defs[id].(*types.Var)
	if ok && obj != nil && isPositiveConst(ws.fc.unit.Pkg, val) {
		ws.posInits[obj] = true
	}
}

func (ws *walkState) updateAssignPosInit(as *ast.AssignStmt, id *ast.Ident, idx int) {
	if (as.Tok != token.DEFINE && as.Tok != token.ASSIGN) || len(as.Rhs) != len(as.Lhs) {
		return
	}
	if !isPositiveConst(ws.fc.unit.Pkg, as.Rhs[idx]) {
		return
	}
	if obj := assignedIdentVar(ws.fc.unit.Pkg, id); obj != nil {
		ws.posInits[obj] = true
	}
}

func (ws *walkState) invalidatePosInitsFrom(node ast.Node) {
	if len(ws.posInits) == 0 {
		return
	}
	ast.Inspect(node, func(n ast.Node) bool {
		ws.invalidatePosNode(n)
		return true
	})
}

func (ws *walkState) invalidatePosNode(n ast.Node) {
	switch x := n.(type) {
	case *ast.AssignStmt:
		for _, lhs := range x.Lhs {
			ws.deletePosRoot(lhs)
		}
	case *ast.IncDecStmt:
		ws.deletePosRoot(x.X)
	case *ast.UnaryExpr:
		if x.Op == token.AND {
			ws.deletePosRoot(x.X)
		}
	}
}

func (ws *walkState) deletePosRoot(expr ast.Expr) {
	if r, _ := RootVarOfExpr(ws.fc.unit.Pkg, expr); r != nil {
		delete(ws.posInits, r)
	}
}

func (ws *walkState) checkExprSlice(exprs []ast.Expr) error {
	for _, e := range exprs {
		if err := ws.checkExprTree(e); err != nil {
			return err
		}
	}
	return nil
}

func (ws *walkState) checkExprTree(root ast.Expr) error {
	if root == nil {
		return nil
	}
	var firstErr error
	ast.Inspect(root, func(n ast.Node) bool {
		if firstErr != nil || n == nil {
			return false
		}
		firstErr = ws.checkExprNode(n)
		return firstErr == nil
	})
	return firstErr
}
