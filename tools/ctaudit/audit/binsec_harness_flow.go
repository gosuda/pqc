package audit

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/packages"
)

// A bit per manifest parameter keeps distinct secrets distinct through local copies.
type binsecSecrets uint16

type binsecFlow struct {
	pkg      *packages.Package
	decl     *ast.FuncDecl
	live     map[*types.Var]binsecSecrets
	consumed binsecSecrets
	returned binsecSecrets
	found    bool
	dynamic  *ast.CallExpr
}

func validateBinsecWiring(e binsecManifestEntry, pkg *packages.Package, decl *ast.FuncDecl, params *types.Tuple) error {
	f := binsecFlow{pkg: pkg, decl: decl, live: make(map[*types.Var]binsecSecrets)}
	var want, returnExempt binsecSecrets
	for i, arg := range strings.Split(e.argSpec, ",") {
		if binsecSecretArg(arg) {
			param := params.At(i)
			bit := binsecSecrets(1) << i
			want |= bit
			f.live[param] = bit
			// This wrapper adds the s2 term directly to the returned norm.
			// Keep the exception specific to that declaration and parameter.
			if e.symbol == "gosuda.org/pqc/sign/exp/internal/fndsaint.binsecFNDSAIntVerifyNormStep" && param.Name() == "s2Ptr" {
				returnExempt |= bit
			}
		}
	}
	f.scanPrefix()
	if !f.found {
		return fmt.Errorf("zero-duplication violation (must call an unconditional non-zeroizing production function or method defined in %s)", pkg.PkgPath)
	}
	if err := f.checkHygiene(); err != nil {
		return err
	}
	if f.dynamic != nil {
		return fmt.Errorf("dynamic or interface call in unconditional prefix at %s", pkg.Fset.PositionFor(f.dynamic.Pos(), false))
	}
	return checkBinsecConsumption(params, want&^(f.consumed|f.returned&returnExempt))
}

func checkBinsecConsumption(params *types.Tuple, missing binsecSecrets) error {
	for i := range params.Len() {
		if missing&(1<<i) != 0 {
			return fmt.Errorf("secret parameter %d (%s) does not reach an unconditional non-zeroizing production call", i+1, params.At(i).Name())
		}
	}
	return nil
}

// Only credit calls reached unconditionally. An if initializer and condition
// run before the branch; neither branch body nor a loop body qualifies.
func (f *binsecFlow) scanPrefix() {
	for _, stmt := range f.decl.Body.List {
		switch s := stmt.(type) {
		case *ast.ReturnStmt:
			for _, expr := range s.Results {
				f.scanExpr(expr)
				f.returned |= f.read(expr)
			}
			return
		case *ast.IfStmt:
			f.scanStraight(s.Init)
			f.scanExpr(s.Cond)
			return
		default:
			if !f.scanStraight(stmt) {
				return
			}
		}
	}
}

func (f *binsecFlow) scanStraight(stmt ast.Stmt) bool {
	switch s := stmt.(type) {
	case *ast.AssignStmt:
		f.assign(binsecAssignment{lhs: s.Lhs, rhs: s.Rhs, tok: s.Tok})
	case *ast.DeclStmt:
		if decl, ok := s.Decl.(*ast.GenDecl); ok {
			f.scanDecl(decl)
		}
	case *ast.ExprStmt:
		f.scanExpr(s.X)
	case *ast.IncDecStmt:
		f.scanExpr(s.X)
	default:
		return false
	}
	return true
}

func (f *binsecFlow) scanDecl(decl *ast.GenDecl) {
	if decl.Tok != token.VAR {
		return
	}
	for _, spec := range decl.Specs {
		if v, ok := spec.(*ast.ValueSpec); ok {
			f.assign(binsecAssignment{names: v.Names, rhs: v.Values, tok: token.DEFINE})
		}
	}
}

func (f *binsecFlow) scanExpr(expr ast.Expr) {
	ast.Inspect(expr, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.BinaryExpr:
			if binsecShortCircuit(x.Op) {
				f.scanExpr(x.X)
				return false
			}
		case *ast.CallExpr:
			f.scanCall(x)
			return false
		}
		return true
	})
}

func (f *binsecFlow) scanCall(expr *ast.CallExpr) {
	info := f.pkg.TypesInfo
	call := resolveBinsecCall(info, expr.Fun)
	if call.unevaluated() || call.metadataOnly() && info.Types[expr].Value != nil {
		return
	}
	f.scanExpr(expr.Fun)
	for _, arg := range expr.Args {
		f.scanExpr(arg)
	}
	switch {
	case !call.static():
		if f.dynamic == nil {
			f.dynamic = expr
		}
	case call.zeroizer():
		f.zeroize(call, expr.Args)
	case f.localProduction(call):
		f.found = true
		// Nested calls are evaluated before checking this call's inputs.
		f.consumed |= f.callReads(call, expr.Args)
	}
}

func (f *binsecFlow) zeroize(call binsecCall, args []ast.Expr) {
	if call.recv != nil {
		delete(f.live, f.rootVar(call.recv))
		return
	}
	if call.sel != nil && call.sel.Kind() == types.MethodExpr {
		args = args[:1]
	}
	for _, arg := range args {
		delete(f.live, f.rootVar(arg))
	}
}

func binsecShortCircuit(op token.Token) bool {
	return op == token.LAND || op == token.LOR
}

func (f *binsecFlow) read(expr ast.Expr) binsecSecrets {
	if expr == nil {
		return 0
	}
	var result binsecSecrets
	ast.Inspect(expr, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.Ident:
			v, _ := f.pkg.TypesInfo.Uses[x].(*types.Var)
			result |= f.live[v]
		case *ast.BinaryExpr:
			if binsecShortCircuit(x.Op) {
				result |= f.read(x.X)
				return false
			}
		case *ast.CallExpr:
			call := resolveBinsecCall(f.pkg.TypesInfo, x.Fun)
			if !call.zeroizer() && !call.metadataOnly() {
				result |= f.callReads(call, x.Args)
			}
			return false
		case *ast.FuncLit:
			return false
		}
		return true
	})
	return result
}

func (f *binsecFlow) callReads(call binsecCall, args []ast.Expr) binsecSecrets {
	reads := f.read(call.recv)
	for _, arg := range args {
		reads |= f.read(arg)
	}
	return reads
}

// RHS provenance is collected before changing any LHS. Equal-length assignments
// pair inputs and outputs; a single tuple-producing expression feeds each result.
type binsecAssignment struct {
	lhs   []ast.Expr
	names []*ast.Ident
	rhs   []ast.Expr
	tok   token.Token
}

func (f *binsecFlow) assign(a binsecAssignment) {
	for _, expr := range a.lhs {
		f.scanExpr(expr)
	}
	var fixed [maxBinsecArgs]binsecSecrets
	reads := fixed[:]
	if len(a.rhs) > len(fixed) {
		reads = make([]binsecSecrets, len(a.rhs))
	}
	reads = reads[:len(a.rhs)]
	for i, expr := range a.rhs {
		f.scanExpr(expr)
		reads[i] = f.read(expr)
	}
	for i, expr := range a.lhs {
		f.write(expr, a.tok, binsecRHS(reads, i))
	}
	for i, name := range a.names {
		f.write(name, a.tok, binsecRHS(reads, i))
	}
}

func binsecRHS(reads []binsecSecrets, i int) binsecSecrets {
	if len(reads) == 1 {
		return reads[0]
	}
	if i < len(reads) {
		return reads[i]
	}
	return 0
}

func (f *binsecFlow) write(lhs ast.Expr, tok token.Token, reads binsecSecrets) {
	v := f.rootVar(lhs)
	if v == nil || v.Name() == "_" || !f.local(v) {
		return
	}
	if !binsecReplace(lhs, tok) {
		reads |= f.live[v]
	}
	if reads == 0 {
		delete(f.live, v)
	} else {
		f.live[v] = reads
	}
}

func binsecReplace(lhs ast.Expr, tok token.Token) bool {
	if tok != token.DEFINE && tok != token.ASSIGN {
		return false
	}
	switch x := ast.Unparen(lhs).(type) {
	case *ast.Ident:
		return true
	case *ast.StarExpr:
		switch base := ast.Unparen(x.X).(type) {
		case *ast.Ident:
			return tok == token.ASSIGN
		case *ast.UnaryExpr:
			return base.Op == token.AND && binsecReplace(base.X, tok)
		}
	}
	return false
}

func (f *binsecFlow) rootVar(expr ast.Expr) *types.Var {
	switch x := ast.Unparen(expr).(type) {
	case *ast.Ident:
		v, _ := f.pkg.TypesInfo.ObjectOf(x).(*types.Var)
		return v
	case *ast.StarExpr:
		return f.rootVar(x.X)
	case *ast.UnaryExpr:
		if x.Op == token.AND {
			return f.rootVar(x.X)
		}
	case *ast.IndexExpr:
		return f.rootVar(x.X)
	case *ast.SelectorExpr:
		return f.rootVar(x.X)
	case *ast.SliceExpr:
		return f.rootVar(x.X)
	}
	return nil
}

func (f *binsecFlow) local(v *types.Var) bool {
	return v.Pos() >= f.decl.Pos() && v.Pos() < f.decl.End()
}
