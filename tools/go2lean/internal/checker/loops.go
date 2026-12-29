// Package checker enforces the Go2Lean-Pure soundness subset on extracted Go units.
package checker

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/packages"

	"gosuda.org/pqc/tools/go2lean/internal/ir"
	"gosuda.org/pqc/tools/go2lean/internal/loader"
)

// FuelKey identifies a //go2lean:fuel directive site by file path and line number.
type FuelKey struct {
	File string
	Line int
}

// ForCheckEnv carries package metadata and pre-loop positive-init facts into ClassifyFor.
type ForCheckEnv struct {
	Pkg      *packages.Package
	RepoRoot string
	FuelMap  map[FuelKey]int
	PosInits map[*types.Var]bool
}

// ClassifyRange validates and classifies a Go for-range statement into a structural LoopInfo.
func ClassifyRange(pkg *packages.Package, repoRoot string, rs *ast.RangeStmt) (*ir.LoopInfo, error) {
	pos := loader.FileForPos(pkg, repoRoot, rs)
	if rs.X == nil {
		return nil, fmt.Errorf("go2lean: %s: range loop missing target", pos)
	}
	if err := rejectOuterRangeAssign(pos, rs); err != nil {
		return nil, err
	}
	xt := pkg.TypesInfo.TypeOf(rs.X)
	if xt == nil {
		return nil, fmt.Errorf("go2lean: %s: untyped range expression", pos)
	}
	info := &ir.LoopInfo{
		Kind:      ir.LoopRangeInt,
		VarName:   identOrBlank(rs.Key),
		VarObj:    defVarOfExpr(pkg, rs.Key),
		VarType:   rangeKeyType(pkg, rs, xt),
		ValName:   identOrBlank(rs.Value),
		ValObj:    defVarOfExpr(pkg, rs.Value),
		BodyStmts: rs.Body.List,
		NeedsCtl:  bodyNeedsCtl(rs.Body.List, true),
	}
	if isIntLike(xt) {
		if rs.Value != nil {
			return nil, fmt.Errorf("go2lean: %s: integer range cannot bind value", pos)
		}
		info.LoExpr = zeroIntLit()
		info.HiExpr = rs.X
		return info, nil
	}
	if isSliceOrArray(xt) {
		info.RangeSliceExpr = rs.X
		info.RangeSliceType = xt
		if err := checkRangeArrayNotDirectlyMutated(pkg, pos, rs, info); err != nil {
			return nil, err
		}
		return info, nil
	}
	return nil, fmt.Errorf("go2lean: %s: unsupported range target type %s", pos, xt)
}

func rejectOuterRangeAssign(pos string, rs *ast.RangeStmt) error {
	if rs.Tok != token.ASSIGN {
		return nil
	}
	if identOrBlank(rs.Key) != "_" || identOrBlank(rs.Value) != "_" {
		return fmt.Errorf("go2lean: %s: range loop reusing outer variable with '=' rejected", pos)
	}
	return nil
}

func rangeKeyType(pkg *packages.Package, rs *ast.RangeStmt, xt types.Type) types.Type {
	if rs.Key != nil {
		if kt := pkg.TypesInfo.TypeOf(rs.Key); kt != nil {
			return kt
		}
	}
	if isIntLike(xt) {
		return xt
	}
	return types.Typ[types.Int]
}

func checkRangeArrayNotDirectlyMutated(pkg *packages.Package, pos string, rs *ast.RangeStmt, info *ir.LoopInfo) error {
	if info.ValName == "_" || info.ValName == "" {
		return nil
	}
	if _, isValArr := info.RangeSliceType.Underlying().(*types.Array); !isValArr {
		return nil
	}
	root, _ := RootVarOfExpr(pkg, rs.X)
	if root != nil && bodyDirectlyWritesVar(pkg, rs.Body.List, root) {
		return fmt.Errorf("go2lean: %s: mutating array %q while ranging over it by value rejected", pos, root.Name())
	}
	return nil
}

func bodyDirectlyWritesVar(pkg *packages.Package, stmts []ast.Stmt, target *types.Var) bool {
	found := false
	for _, st := range stmts {
		ast.Inspect(st, func(n ast.Node) bool {
			if found {
				return false
			}
			if nodeDirectlyWritesVar(pkg, n, target) {
				found = true
				return false
			}
			return true
		})
	}
	return found
}

func nodeDirectlyWritesVar(pkg *packages.Package, n ast.Node, target *types.Var) bool {
	switch s := n.(type) {
	case *ast.AssignStmt:
		for _, lhs := range s.Lhs {
			if r, _ := RootVarOfExpr(pkg, lhs); r == target {
				return true
			}
		}
	case *ast.IncDecStmt:
		r, _ := RootVarOfExpr(pkg, s.X)
		return r == target
	case *ast.CallExpr:
		return isMutBuiltinWriteTarget(pkg, s, target)
	}
	return false
}

func isMutBuiltinWriteTarget(pkg *packages.Package, call *ast.CallExpr, target *types.Var) bool {
	if isBuiltinCall(pkg, call, "copy") && len(call.Args) == 2 {
		r, _ := RootVarOfExpr(pkg, call.Args[0])
		return r == target
	}
	if isBuiltinCall(pkg, call, "clear") && len(call.Args) == 1 {
		r, _ := RootVarOfExpr(pkg, call.Args[0])
		return r == target
	}
	if isBinaryPutCall(pkg, call) && len(call.Args) == 2 {
		r, _ := RootVarOfExpr(pkg, call.Args[0])
		return r == target
	}
	return false
}

// ClassifyFor validates and classifies a Go for statement into a structural LoopInfo,
// failing closed on unbounded loops without recognized termination measures or fuel.
func ClassifyFor(env ForCheckEnv, fs *ast.ForStmt) (*ir.LoopInfo, error) {
	pos := loader.FileForPos(env.Pkg, env.RepoRoot, fs)
	if fuel, ok := lookupFuel(env.Pkg, fs, env.FuelMap); ok {
		if fs.Init != nil {
			if _, isAs := fs.Init.(*ast.AssignStmt); !isAs {
				return nil, fmt.Errorf("go2lean: %s: non-assignment for-loop init rejected", pos)
			}
		}
		return buildFuelLoop(fs, fuel), nil
	}
	if info, ok := matchNumericFor(env.Pkg, fs); ok {
		return info, nil
	}
	if info, ok := matchGeometricFor(env.Pkg, fs, env.PosInits); ok {
		return info, nil
	}
	return nil, fmt.Errorf("go2lean: %s: unbounded or non-structural loop rejected (no structural bound or //go2lean:fuel N)", pos)
}

// ExtractFuelAnnotations scans file comment groups for //go2lean:fuel N directives
// indexed by (filePath, line) of the immediately following statement.
func ExtractFuelAnnotations(pkg *packages.Package) map[FuelKey]int {
	out := make(map[FuelKey]int)
	if pkg == nil || pkg.Fset == nil {
		return out
	}
	for _, f := range pkg.Syntax {
		for _, cg := range f.Comments {
			scanCommentGroupFuel(pkg.Fset, cg, out)
		}
	}
	return out
}

func scanCommentGroupFuel(fset *token.FileSet, cg *ast.CommentGroup, out map[FuelKey]int) {
	for _, c := range cg.List {
		n, ok := parseFuelDirective(c.Text)
		if !ok {
			continue
		}
		p := fset.Position(c.Pos())
		out[FuelKey{File: p.Filename, Line: p.Line}] = n
		out[FuelKey{File: p.Filename, Line: p.Line + 1}] = n
	}
}

func parseFuelDirective(text string) (int, bool) {
	trimmed := strings.TrimSpace(strings.TrimPrefix(text, "//"))
	rest, ok := strings.CutPrefix(trimmed, "go2lean:fuel")
	if !ok {
		return 0, false
	}
	n, err := strconv.Atoi(strings.TrimSpace(rest))
	if err != nil || n <= 0 {
		return 0, false
	}
	return n, true
}

func lookupFuel(pkg *packages.Package, fs *ast.ForStmt, fuelMap map[FuelKey]int) (int, bool) {
	if pkg == nil || pkg.Fset == nil || len(fuelMap) == 0 {
		return 0, false
	}
	p := pkg.Fset.Position(fs.Pos())
	n, ok := fuelMap[FuelKey{File: p.Filename, Line: p.Line}]
	return n, ok
}

func buildFuelLoop(fs *ast.ForStmt, fuel int) *ir.LoopInfo {
	return &ir.LoopInfo{
		Kind:      ir.LoopFuel,
		Fuel:      fuel,
		CondExpr:  fs.Cond,
		PostStmt:  fs.Post,
		BodyStmts: fs.Body.List,
		NeedsCtl:  bodyNeedsCtl(fs.Body.List, true),
	}
}

type numericForParts struct {
	pkg     *packages.Package
	varName string
	varObj  *types.Var
	varType types.Type
	loExpr  ast.Expr
	cond    ast.Expr
	delta   int64
	body    []ast.Stmt
}

func matchNumericFor(pkg *packages.Package, fs *ast.ForStmt) (*ir.LoopInfo, bool) {
	varID, loExpr, ok := extractForInit(fs.Init)
	if !ok || fs.Cond == nil {
		return nil, false
	}
	varName := varID.Name
	stepStmt, body, hasStep := extractLoopStep(fs.Post, fs.Body.List, varName)
	if !hasStep {
		return nil, false
	}
	delta, ok := parseStepDelta(pkg, stepStmt, varName)
	if !ok || delta == 0 || assignsVar(pkg, body, varName) {
		return nil, false
	}
	parts := numericForParts{
		pkg:     pkg,
		varName: varName,
		varObj:  defVarOfExpr(pkg, varID),
		varType: pkg.TypesInfo.TypeOf(varID),
		loExpr:  loExpr,
		cond:    fs.Cond,
		delta:   delta,
		body:    body,
	}
	if delta > 0 {
		return matchAscendingFor(parts)
	}
	if delta == -1 {
		return matchDescendingFor(parts)
	}
	return nil, false
}

func matchAscendingFor(p numericForParts) (*ir.LoopInfo, bool) {
	hi, altHi, inclusive, ok := parseUpperBound(p.cond, p.varName)
	if !ok || !validFixedWidthAsc(p, hi, inclusive) {
		return nil, false
	}
	kind := ir.LoopRangeInt
	if p.delta > 1 {
		kind = ir.LoopRangeStep
	}
	return &ir.LoopInfo{
		Kind:        kind,
		VarName:     p.varName,
		VarObj:      p.varObj,
		VarType:     p.varType,
		LoExpr:      p.loExpr,
		HiExpr:      hi,
		HiInclusive: inclusive,
		AltHiExpr:   altHi,
		Step:        p.delta,
		BodyStmts:   p.body,
		NeedsCtl:    bodyNeedsCtl(p.body, true),
	}, true
}

func matchDescendingFor(p numericForParts) (*ir.LoopInfo, bool) {
	lo, inclusive, ok := parseLowerBound(p.cond, p.varName)
	if !ok {
		return nil, false
	}
	loStrict := !inclusive
	if !validFixedWidthDesc(p.pkg, p.varType, lo, loStrict) {
		return nil, false
	}
	return &ir.LoopInfo{
		Kind:      ir.LoopDown,
		VarName:   p.varName,
		VarObj:    p.varObj,
		VarType:   p.varType,
		LoExpr:    lo,
		LoStrict:  loStrict,
		HiExpr:    p.loExpr,
		Step:      -1,
		BodyStmts: p.body,
		NeedsCtl:  bodyNeedsCtl(p.body, true),
	}, true
}

func validFixedWidthAsc(p numericForParts, hi ast.Expr, inclusive bool) bool {
	if isGoIntType(p.varType) || (!inclusive && p.delta == 1) {
		return true
	}
	maxVal, okMax := fixedWidthMaxInt64(p.varType)
	if !okMax {
		return false
	}
	hiVal, okHi := evalIntConst(p.pkg, hi)
	if !okHi {
		return false
	}
	lastIter := hiVal
	if !inclusive {
		lastIter = hiVal - 1
	}
	return lastIter <= maxVal-p.delta
}

func validFixedWidthDesc(pkg *packages.Package, varType types.Type, lo ast.Expr, loStrict bool) bool {
	if isGoIntType(varType) || loStrict {
		return true
	}
	minVal, okMin := fixedWidthMinInt64(varType)
	if !okMin {
		return false
	}
	loVal, okLo := evalIntConst(pkg, lo)
	return okLo && loVal > minVal
}

func isGoIntType(t types.Type) bool {
	if t == nil {
		return true
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && (b.Kind() == types.Int || b.Kind() == types.UntypedInt)
}

func fixedWidthMaxInt64(t types.Type) (int64, bool) {
	b, ok := t.Underlying().(*types.Basic)
	if !ok {
		return 0, false
	}
	switch b.Kind() {
	case types.Int8:
		return math.MaxInt8, true
	case types.Int16:
		return math.MaxInt16, true
	case types.Int32:
		return math.MaxInt32, true
	case types.Int64:
		return math.MaxInt64, true
	case types.Uint8:
		return math.MaxUint8, true
	case types.Uint16:
		return math.MaxUint16, true
	case types.Uint32:
		return math.MaxUint32, true
	default:
		return 0, false
	}
}

func fixedWidthMinInt64(t types.Type) (int64, bool) {
	b, ok := t.Underlying().(*types.Basic)
	if !ok {
		return 0, false
	}
	switch b.Kind() {
	case types.Int8:
		return math.MinInt8, true
	case types.Int16:
		return math.MinInt16, true
	case types.Int32:
		return math.MinInt32, true
	case types.Int64:
		return math.MinInt64, true
	case types.Uint8, types.Uint16, types.Uint32, types.Uint64, types.Uint:
		return 0, true
	default:
		return 0, false
	}
}

func extractForInit(init ast.Stmt) (*ast.Ident, ast.Expr, bool) {
	as, ok := init.(*ast.AssignStmt)
	if !ok || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
		return nil, nil, false
	}
	if as.Tok != token.DEFINE {
		return nil, nil, false
	}
	id, ok := as.Lhs[0].(*ast.Ident)
	if !ok || id.Name == "_" {
		return nil, nil, false
	}
	return id, as.Rhs[0], true
}

func extractLoopStep(post ast.Stmt, body []ast.Stmt, varName string) (ast.Stmt, []ast.Stmt, bool) {
	if post != nil {
		return post, body, true
	}
	if len(body) == 0 {
		return nil, nil, false
	}
	last := body[len(body)-1]
	prefix := body[:len(body)-1]
	if isStepForVar(last, varName) && !bodyHasTopLevelContinue(prefix) {
		return last, prefix, true
	}
	return nil, nil, false
}

func bodyHasTopLevelContinue(stmts []ast.Stmt) bool {
	return slices.ContainsFunc(stmts, stmtHasTopLevelContinue)
}

func stmtHasTopLevelContinue(st ast.Stmt) bool {
	switch s := st.(type) {
	case *ast.BranchStmt:
		return s.Tok == token.CONTINUE
	case *ast.IfStmt:
		if bodyHasTopLevelContinue(s.Body.List) {
			return true
		}
		return s.Else != nil && stmtHasTopLevelContinue(s.Else)
	case *ast.SwitchStmt:
		return bodyHasTopLevelContinue(s.Body.List)
	case *ast.CaseClause:
		return bodyHasTopLevelContinue(s.Body)
	case *ast.BlockStmt:
		return bodyHasTopLevelContinue(s.List)
	case *ast.ForStmt, *ast.RangeStmt:
		return false
	default:
		return false
	}
}

func isStepForVar(st ast.Stmt, varName string) bool {
	switch s := st.(type) {
	case *ast.IncDecStmt:
		id, ok := s.X.(*ast.Ident)
		return ok && id.Name == varName
	case *ast.AssignStmt:
		return isSingleIdentAssign(s, varName) && (s.Tok == token.ADD_ASSIGN || s.Tok == token.SUB_ASSIGN)
	default:
		return false
	}
}

func parseStepDelta(pkg *packages.Package, st ast.Stmt, varName string) (int64, bool) {
	switch s := st.(type) {
	case *ast.IncDecStmt:
		id, ok := s.X.(*ast.Ident)
		if !ok || id.Name != varName {
			return 0, false
		}
		if s.Tok == token.INC {
			return 1, true
		}
		return -1, true
	case *ast.AssignStmt:
		return parseAssignDelta(pkg, s, varName)
	default:
		return 0, false
	}
}

func parseAssignDelta(pkg *packages.Package, s *ast.AssignStmt, varName string) (int64, bool) {
	if !isSingleIdentAssign(s, varName) {
		return 0, false
	}
	val, ok := evalIntConst(pkg, s.Rhs[0])
	if !ok || val <= 0 {
		return 0, false
	}
	if s.Tok == token.ADD_ASSIGN {
		return val, true
	}
	if s.Tok == token.SUB_ASSIGN {
		return -val, true
	}
	return 0, false
}

func parseUpperBound(cond ast.Expr, varName string) (hi, altHi ast.Expr, inclusive, ok bool) {
	bin, isBin := cond.(*ast.BinaryExpr)
	if !isBin {
		return nil, nil, false, false
	}
	if bin.Op == token.LAND {
		h1, _, inc1, ok1 := parseSingleUpper(bin.X, varName)
		h2, _, inc2, ok2 := parseSingleUpper(bin.Y, varName)
		if ok1 && ok2 && !inc1 && !inc2 {
			return h1, h2, false, true
		}
		return nil, nil, false, false
	}
	return parseSingleUpper(cond, varName)
}

func parseSingleUpper(cond ast.Expr, varName string) (hi, altHi ast.Expr, inclusive, ok bool) {
	bin, isBin := cond.(*ast.BinaryExpr)
	if !isBin {
		return nil, nil, false, false
	}
	id, isID := bin.X.(*ast.Ident)
	if !isID || id.Name != varName {
		return nil, nil, false, false
	}
	if bin.Op == token.LSS {
		return bin.Y, nil, false, true
	}
	if bin.Op == token.LEQ {
		return bin.Y, nil, true, true
	}
	return nil, nil, false, false
}

func parseLowerBound(cond ast.Expr, varName string) (lo ast.Expr, inclusive, ok bool) {
	bin, isBin := cond.(*ast.BinaryExpr)
	if !isBin {
		return nil, false, false
	}
	id, isID := bin.X.(*ast.Ident)
	if !isID || id.Name != varName {
		return nil, false, false
	}
	if bin.Op == token.GEQ {
		return bin.Y, true, true
	}
	if bin.Op == token.GTR {
		return bin.Y, false, true
	}
	return nil, false, false
}

func bodyNeedsCtl(stmts []ast.Stmt, topLevel bool) bool {
	for _, st := range stmts {
		if stmtNeedsCtl(st, topLevel) {
			return true
		}
	}
	return false
}

func stmtNeedsCtl(st ast.Stmt, topLevel bool) bool {
	if isDirectCtlStmt(st, topLevel) {
		return true
	}
	return nestedStmtNeedsCtl(st, topLevel)
}

func isDirectCtlStmt(st ast.Stmt, topLevel bool) bool {
	if _, isRet := st.(*ast.ReturnStmt); isRet {
		return true
	}
	br, isBr := st.(*ast.BranchStmt)
	return isBr && topLevel && (br.Tok == token.BREAK || br.Tok == token.CONTINUE)
}

func nestedStmtNeedsCtl(st ast.Stmt, topLevel bool) bool {
	switch s := st.(type) {
	case *ast.IfStmt:
		return ifNeedsCtl(s, topLevel)
	case *ast.SwitchStmt:
		return bodyNeedsCtl(s.Body.List, topLevel)
	case *ast.CaseClause:
		return bodyNeedsCtl(s.Body, topLevel)
	case *ast.BlockStmt:
		return bodyNeedsCtl(s.List, topLevel)
	case *ast.ForStmt:
		return bodyNeedsCtl(s.Body.List, false)
	case *ast.RangeStmt:
		return bodyNeedsCtl(s.Body.List, false)
	default:
		return false
	}
}

func ifNeedsCtl(s *ast.IfStmt, topLevel bool) bool {
	if bodyNeedsCtl(s.Body.List, topLevel) {
		return true
	}
	if s.Else != nil {
		return stmtNeedsCtl(s.Else, topLevel)
	}
	return false
}

func assignsVar(pkg *packages.Package, stmts []ast.Stmt, varName string) bool {
	return countVarWrites(pkg, stmts, varName) > 0
}

func countVarWrites(pkg *packages.Package, stmts []ast.Stmt, varName string) int {
	count := 0
	for _, st := range stmts {
		ast.Inspect(st, func(n ast.Node) bool {
			if isVarWriteNode(pkg, n, varName) {
				count++
			}
			return true
		})
	}
	return count
}

func isVarWriteNode(pkg *packages.Package, n ast.Node, varName string) bool {
	switch s := n.(type) {
	case *ast.IncDecStmt:
		id, ok := s.X.(*ast.Ident)
		return ok && id.Name == varName
	case *ast.AssignStmt:
		return assignWritesName(s, varName)
	case *ast.UnaryExpr:
		return addrOfName(pkg, s, varName)
	}
	return false
}

func assignWritesName(s *ast.AssignStmt, varName string) bool {
	for _, lhs := range s.Lhs {
		if id, ok := lhs.(*ast.Ident); ok && id.Name == varName {
			return true
		}
	}
	return false
}

func addrOfName(pkg *packages.Package, u *ast.UnaryExpr, varName string) bool {
	if u.Op != token.AND {
		return false
	}
	r, _ := RootVarOfExpr(pkg, u.X)
	return r != nil && r.Name() == varName
}

func evalIntConst(pkg *packages.Package, e ast.Expr) (int64, bool) {
	if pkg != nil && pkg.TypesInfo != nil {
		if tv, ok := pkg.TypesInfo.Types[e]; ok && tv.Value != nil && tv.Value.Kind() == constant.Int {
			if v, exact := constant.Int64Val(tv.Value); exact {
				return v, true
			}
		}
	}
	lit, ok := e.(*ast.BasicLit)
	if !ok || lit.Kind != token.INT {
		return 0, false
	}
	v, err := strconv.ParseInt(lit.Value, 0, 64)
	return v, err == nil
}

func isPositiveConst(pkg *packages.Package, e ast.Expr) bool {
	v, ok := evalIntConst(pkg, e)
	return ok && v > 0
}

func isNonNegConst(pkg *packages.Package, e ast.Expr) bool {
	v, ok := evalIntConst(pkg, e)
	return ok && v >= 0
}

func isAtLeastTwoConst(pkg *packages.Package, e ast.Expr) bool {
	v, ok := evalIntConst(pkg, e)
	return ok && v >= 2
}

func identOrBlank(e ast.Expr) string {
	if id, ok := e.(*ast.Ident); ok && id.Name != "_" {
		return id.Name
	}
	return "_"
}

func defVarOfExpr(pkg *packages.Package, e ast.Expr) *types.Var {
	id, ok := e.(*ast.Ident)
	if !ok || id.Name == "_" || pkg == nil || pkg.TypesInfo == nil {
		return nil
	}
	v, _ := pkg.TypesInfo.Defs[id].(*types.Var)
	return v
}

func isIntLike(t types.Type) bool {
	basic, ok := t.Underlying().(*types.Basic)
	return ok && (basic.Info()&types.IsInteger) != 0
}

func isSliceOrArray(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Slice, *types.Array:
		return true
	case *types.Pointer:
		_, isArr := u.Elem().Underlying().(*types.Array)
		return isArr
	default:
		return false
	}
}

func zeroIntLit() ast.Expr {
	return &ast.BasicLit{Kind: token.INT, Value: "0"}
}
