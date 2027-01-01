// Command wirecheck lowers the selected Wire cores to the independent Lean IR.
package main

import (
	"flag"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"os"
	"strings"

	"golang.org/x/tools/go/packages"
)

var entries = [...]string{"decodeU16BE", "decodeU32BE", "validateStreamHeaderBounds"}

func main() {
	root := flag.String("repo-root", ".", "PQC module root")
	flag.Parse()
	if err := run(*root); err != nil {
		fmt.Fprintln(os.Stderr, "wirecheck:", err)
		os.Exit(1)
	}
}

func run(root string) error {
	x86, err := extract(root, "386")
	if err != nil {
		return err
	}
	x64, err := extract(root, "amd64")
	if err != nil {
		return err
	}
	if x86 != x64 {
		return fmt.Errorf("typed Wire IR differs between linux/386 and linux/amd64")
	}
	_, err = fmt.Print(x86)
	return err
}

func extract(root, arch string) (string, error) {
	pkgs, err := packages.Load(&packages.Config{
		Dir:  root,
		Env:  append(os.Environ(), "GOOS=linux", "GOARCH="+arch, "CGO_ENABLED=0"),
		Mode: packages.LoadSyntax,
	}, "./internal/wire")
	if err != nil {
		return "", err
	}
	if len(pkgs) != 1 || packages.PrintErrors(pkgs) != 0 {
		return "", fmt.Errorf("cannot type-check Wire for linux/%s", arch)
	}
	return lowerPackage(pkgs[0])
}

func lowerPackage(pkg *packages.Package) (string, error) {
	t := translator{
		pkg: pkg, decls: make(map[*types.Func]*ast.FuncDecl), names: make(map[types.Object]string),
		active: make(map[*types.Func]bool), done: make(map[*types.Func]bool),
	}
	for _, file := range pkg.Syntax {
		for _, decl := range file.Decls {
			t.record(decl)
		}
	}
	for _, name := range entries {
		fn, ok := pkg.Types.Scope().Lookup(name).(*types.Func)
		if !ok {
			return "", fmt.Errorf("missing Wire function %s", name)
		}
		if err := t.function(fn); err != nil {
			return "", fmt.Errorf("%s: %w", name, err)
		}
	}
	return t.out.String(), nil
}

func (t *translator) record(decl ast.Decl) {
	fn, ok := decl.(*ast.FuncDecl)
	if !ok || fn.Recv != nil {
		return
	}
	if obj, ok := t.pkg.TypesInfo.Defs[fn.Name].(*types.Func); ok {
		t.decls[obj] = fn
	}
}

// The target is a typed, shallow IR: bind, strict operators, short-circuit
// operators, checked read, branch probe and direct calls. Go types select the
// operators, and types.Object identity selects locals, fields and callees.
type translator struct {
	pkg    *packages.Package
	decls  map[*types.Func]*ast.FuncDecl
	names  map[types.Object]string
	active map[*types.Func]bool
	done   map[*types.Func]bool
	out    strings.Builder
}

type body struct {
	t        *translator
	next     int
	branch   int
	wordSize bool
	result   *types.Tuple
}

func irName(fn *types.Func) string { return "ir_" + fn.Name() }

func (t *translator) function(fn *types.Func) error {
	if t.done[fn] {
		return nil
	}
	decl := t.decls[fn]
	if decl == nil || decl.Body == nil || t.active[fn] {
		return fmt.Errorf("not a closed nonrecursive Wire call: %s", fn)
	}
	t.active[fn] = true
	sig := fn.Signature()
	if sig.Variadic() || sig.TypeParams().Len() != 0 || sig.Results().Len() == 0 {
		return fmt.Errorf("unsupported Wire signature: %s", sig)
	}
	b := body{t: t, result: sig.Results()}
	if err := b.emitFunction(fn, sig, decl); err != nil {
		return err
	}
	delete(t.active, fn)
	t.done[fn] = true
	return nil
}

func (b *body) emitFunction(fn *types.Func, sig *types.Signature, decl *ast.FuncDecl) error {
	params, err := b.t.tupleTypes(sig.Params())
	if err != nil {
		return err
	}
	results, err := b.t.tupleTypes(sig.Results())
	if err != nil {
		return err
	}
	var args strings.Builder
	for i, p := range params {
		fmt.Fprintf(&args, " (%s : %s)", b.local(sig.Params().At(i)), p)
	}
	code, err := b.block(decl.Body.List, "  ")
	if err != nil {
		return err
	}
	fmt.Fprintf(&b.t.out, "def %s (%s : Width) (%s : Probe)%s : Eval (%s) := do\n%s\n",
		irName(fn), param("w", b.wordSize), param("probe", b.branch > 0), args.String(), strings.Join(results, " × "), code)
	return nil
}

func param(name string, used bool) string {
	if used {
		return name
	}
	return "_" + name
}

func (t *translator) tupleTypes(tuple *types.Tuple) ([]string, error) {
	result := make([]string, 0, tuple.Len())
	for v := range tuple.Variables() {
		lean, err := t.leanType(v.Type())
		if err != nil {
			return nil, err
		}
		result = append(result, lean)
	}
	return result, nil
}

func (b *body) local(obj types.Object) string {
	name := fmt.Sprintf("v%d", b.next)
	b.next++
	b.t.names[obj] = name
	return name
}

var scalarTypes = map[types.BasicKind]string{
	types.Bool: "Bool", types.Int: "Int", types.Uint8: "UInt8", types.Uint16: "UInt16", types.Uint32: "UInt32",
}

func (t *translator) leanType(typ types.Type) (string, error) {
	switch x := types.Unalias(typ).(type) {
	case *types.Basic:
		if lean, ok := scalarTypes[x.Kind()]; ok {
			return lean, nil
		}
	case *types.Slice:
		if types.Identical(x.Elem(), types.Typ[types.Uint8]) {
			return "Bytes", nil
		}
	case *types.Named:
		if x.Obj().Pkg() == t.pkg.Types && x.Obj().Name() == "streamHeaderParams" {
			return paramsType(x.Underlying())
		}
	}
	return "", fmt.Errorf("unsupported Wire type %s", typ)
}

func paramsType(typ types.Type) (string, error) {
	expected := map[string]types.BasicKind{
		"family": types.Uint8, "hdrMode": types.Uint8,
		"modeSupported": types.Bool, "isAuthStream": types.Bool, "encOrSaltSize": types.Int,
	}
	s, ok := typ.(*types.Struct)
	if !ok || s.NumFields() != len(expected) {
		return "", fmt.Errorf("unsupported Wire fields: %s", typ)
	}
	for field := range s.Fields() {
		kind, present := expected[field.Name()]
		if !present || field.Embedded() || !types.Identical(field.Type(), types.Typ[kind]) {
			return "", fmt.Errorf("unsupported Wire field %s", field)
		}
	}
	return "Params", nil
}

func (b *body) fail(node ast.Node, message string) error {
	return fmt.Errorf("%s: %s (%T)", b.t.pkg.Fset.Position(node.Pos()), message, node)
}

func (b *body) block(stmts []ast.Stmt, indent string) (string, error) {
	if len(stmts) == 0 {
		return "", fmt.Errorf("Wire body falls through without returning")
	}
	stmt, rest := stmts[0], stmts[1:]
	switch s := stmt.(type) {
	case *ast.ReturnStmt:
		if len(rest) != 0 {
			return "", b.fail(s, "expected tail return")
		}
		return b.returnStmt(s, indent)
	case *ast.AssignStmt:
		return b.assignStmt(s, rest, indent)
	case *ast.IfStmt:
		return b.guardStmt(s, rest, indent)
	default:
		return "", b.fail(stmt, "unsupported Wire statement")
	}
}

func (b *body) returnStmt(s *ast.ReturnStmt, indent string) (string, error) {
	if len(s.Results) != b.result.Len() {
		return "", b.fail(s, "expected explicit return values")
	}
	vals, err := b.operands(s.Results, b.result)
	return indent + "pure (" + strings.Join(vals, ", ") + ")\n", err
}

func (b *body) assignStmt(s *ast.AssignStmt, rest []ast.Stmt, indent string) (string, error) {
	if s.Tok != token.DEFINE || len(s.Rhs) != 1 {
		return "", b.fail(s, "expected fresh locals with one right hand side")
	}
	v, err := b.expr(s.Rhs[0], nil)
	if err != nil {
		return "", err
	}
	lhs, err := b.localPattern(s.Lhs)
	if err != nil {
		return "", err
	}
	tail, err := b.block(rest, indent)
	return indent + "let " + lhs + " ← " + v + "\n" + tail, err
}

func (b *body) localPattern(targets []ast.Expr) (string, error) {
	lhs := make([]string, 0, len(targets))
	for _, target := range targets {
		id, ok := target.(*ast.Ident)
		if !ok || id.Name == "_" || b.t.pkg.TypesInfo.Defs[id] == nil {
			return "", b.fail(target, "assignment is not to a fresh named local")
		}
		lhs = append(lhs, b.local(b.t.pkg.TypesInfo.Defs[id]))
	}
	if len(lhs) == 1 {
		return lhs[0], nil
	}
	return "(" + strings.Join(lhs, ", ") + ")", nil
}

func (b *body) guardStmt(s *ast.IfStmt, rest []ast.Stmt, indent string) (string, error) {
	if s.Init != nil || s.Else != nil || len(s.Body.List) != 1 {
		return "", b.fail(s, "expected guard with only an early return")
	}
	ret, ok := s.Body.List[0].(*ast.ReturnStmt)
	if !ok {
		return "", b.fail(s, "expected early return as guard body")
	}
	cond, err := b.expr(s.Cond, types.Typ[types.Bool])
	if err != nil {
		return "", err
	}
	id := b.branch
	b.branch++
	yes, err := b.returnStmt(ret, indent+"  ")
	if err != nil {
		return "", err
	}
	no, err := b.block(rest, indent+"  ")
	return fmt.Sprintf("%sif ← branch probe %d %s then\n%s%selse\n%s", indent, id, cond, yes, indent, no), err
}

func app(op string, args ...string) string {
	return "(" + op + " " + strings.Join(args, " ") + ")"
}

func (b *body) expr(node ast.Expr, want types.Type) (string, error) {
	info := b.t.pkg.TypesInfo
	if tv := info.Types[node]; tv.Value != nil {
		return b.constantExpr(node, tv, want)
	}
	switch e := node.(type) {
	case *ast.ParenExpr:
		return b.expr(e.X, want)
	case *ast.Ident:
		return b.reference(e)
	case *ast.SelectorExpr:
		return b.field(e)
	case *ast.IndexExpr:
		return b.index(e)
	case *ast.UnaryExpr:
		return b.unary(e)
	case *ast.BinaryExpr:
		return b.binary(e)
	case *ast.CallExpr:
		return b.call(e)
	default:
		return "", b.fail(node, "unsupported Wire expression")
	}
}

func (b *body) constantExpr(node ast.Node, tv types.TypeAndValue, want types.Type) (string, error) {
	typ := tv.Type
	if isUntyped(typ) {
		typ = want
		if typ == nil {
			typ = types.Default(tv.Type)
		}
	}
	lean, err := b.t.leanType(typ)
	if err != nil {
		return "", err
	}
	if tv.Value.Kind() != constant.Int && tv.Value.Kind() != constant.Bool {
		return "", b.fail(node, "unsupported Wire constant")
	}
	return app("pure", "("+tv.Value.ExactString()+" : "+lean+")"), nil
}

func isUntyped(typ types.Type) bool {
	basic, ok := typ.(*types.Basic)
	return ok && basic.Info()&types.IsUntyped != 0
}

func (b *body) reference(e *ast.Ident) (string, error) {
	if name, ok := b.t.names[b.t.pkg.TypesInfo.Uses[e]]; ok {
		return app("pure", name), nil
	}
	return "", b.fail(e, "expected a bound local")
}

func (b *body) field(e *ast.SelectorExpr) (string, error) {
	s := b.t.pkg.TypesInfo.Selections[e]
	if s == nil || s.Kind() != types.FieldVal || s.Indirect() || len(s.Index()) != 1 {
		return "", b.fail(e, "expected direct Wire field")
	}
	if lean, err := b.t.leanType(s.Recv()); err != nil || lean != "Params" {
		return "", b.fail(e, "expected streamHeaderParams field")
	}
	x, err := b.expr(e.X, nil)
	return app("mapE", "(fun p : Params => p."+s.Obj().Name()+")", x), err
}

func (b *body) index(e *ast.IndexExpr) (string, error) {
	info := b.t.pkg.TypesInfo
	lean, err := b.t.leanType(info.TypeOf(e.X))
	if err != nil || lean != "Bytes" || !types.Identical(types.Default(info.TypeOf(e.Index)), types.Typ[types.Int]) {
		return "", b.fail(e, "expected Go int index into a byte slice")
	}
	x, err := b.expr(e.X, nil)
	if err != nil {
		return "", err
	}
	i, err := b.expr(e.Index, types.Typ[types.Int])
	return app("readE", x, i), err
}

func (b *body) unary(e *ast.UnaryExpr) (string, error) {
	if e.Op != token.NOT {
		return "", b.fail(e, "unsupported Wire unary operator")
	}
	x, err := b.expr(e.X, types.Typ[types.Bool])
	return app("mapE", "Bool.not", x), err
}

func (b *body) binary(e *ast.BinaryExpr) (string, error) {
	info := b.t.pkg.TypesInfo
	typ := info.TypeOf(e.X)
	if isUntyped(typ) {
		typ = types.Default(info.TypeOf(e.Y))
	}
	lean, err := b.t.leanType(typ)
	if err != nil {
		return "", err
	}
	x, err := b.expr(e.X, typ)
	if err != nil {
		return "", err
	}
	y, err := b.expr(e.Y, typ)
	if err != nil {
		return "", err
	}
	if ir, ok := shortCircuit[e.Op]; ok {
		return app(ir, x, y), nil
	}
	op, err := b.strictOp(e, lean)
	return app("zipE", op, x, y), err
}

var (
	shortCircuit = map[token.Token]string{token.LAND: "andE", token.LOR: "orE"}
	comparison   = map[token.Token]string{
		token.EQL: "(· == ·)",
		token.LSS: "(fun x y => decide (x < y))",
		token.GTR: "(fun x y => decide (y < x))",
		token.GEQ: "(fun x y => decide (y ≤ x))",
		token.LEQ: "(fun x y => decide (x ≤ y))",
	}
)

func (b *body) strictOp(e *ast.BinaryExpr, lean string) (string, error) {
	if op, ok := comparison[e.Op]; ok {
		return op, nil
	}
	switch e.Op {
	case token.ADD, token.SUB, token.MUL:
		if lean == "Int" {
			b.wordSize = true
			return "(fun x y => signed w (x " + e.Op.String() + " y))", nil
		}
		return "(· " + e.Op.String() + " ·)", nil
	default:
		return "", b.fail(e, "unsupported Wire operator")
	}
}

func (b *body) call(e *ast.CallExpr) (string, error) {
	info := b.t.pkg.TypesInfo
	id, ok := e.Fun.(*ast.Ident)
	if !ok || e.Ellipsis.IsValid() {
		return "", b.fail(e, "expected direct nonvariadic Wire call")
	}
	switch callee := info.Uses[id].(type) {
	case *types.Builtin:
		return b.builtin(e, callee)
	case *types.TypeName:
		return b.convert(e, callee)
	case *types.Func:
		return b.invoke(e, callee)
	default:
		return "", b.fail(e, "unsupported Wire call or conversion")
	}
}

func (b *body) builtin(e *ast.CallExpr, callee *types.Builtin) (string, error) {
	if callee.Name() != "len" || len(e.Args) != 1 {
		return "", b.fail(e, "unsupported Wire builtin")
	}
	if lean, err := b.t.leanType(b.t.pkg.TypesInfo.TypeOf(e.Args[0])); err != nil || lean != "Bytes" {
		return "", b.fail(e, "expected len of a byte slice")
	}
	x, err := b.expr(e.Args[0], nil)
	return app("mapE", "(fun b : Bytes => (b.len : Int))", x), err
}

func (b *body) convert(e *ast.CallExpr, target *types.TypeName) (string, error) {
	if len(e.Args) != 1 || !types.Identical(b.t.pkg.TypesInfo.TypeOf(e.Args[0]), types.Typ[types.Uint8]) {
		return "", b.fail(e, "expected conversion from a byte")
	}
	lean, err := b.t.leanType(target.Type())
	if err != nil || (lean != "UInt16" && lean != "UInt32") {
		return "", b.fail(e, "expected UInt16 or UInt32 conversion target")
	}
	x, err := b.expr(e.Args[0], nil)
	return app("mapE", "UInt8.to"+lean, x), err
}

func (b *body) invoke(e *ast.CallExpr, callee *types.Func) (string, error) {
	params := callee.Signature().Params()
	if params.Len() != len(e.Args) {
		return "", b.fail(e, "unsupported Wire call argument tuple")
	}
	if err := b.t.function(callee); err != nil {
		return "", err
	}
	b.wordSize = true
	if len(e.Args) == 0 {
		return app(irName(callee), "w", "none"), nil
	}
	args, err := b.operands(e.Args, params)
	return "(do " + irName(callee) + " w none " + strings.Join(args, " ") + ")", err
}

func (b *body) operands(exprs []ast.Expr, params *types.Tuple) ([]string, error) {
	args := make([]string, 0, len(exprs))
	for i, expr := range exprs {
		x, err := b.expr(expr, params.At(i).Type())
		if err != nil {
			return nil, err
		}
		args = append(args, "(← "+x+")")
	}
	return args, nil
}
