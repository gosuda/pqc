package audit

import (
	"fmt"
	"go/ast"
	"go/types"
	"strings"
)

type binsecCall struct {
	fn        *types.Func
	builtin   *types.Builtin
	sel       *types.Selection
	recv      ast.Expr
	isConvert bool
}

func resolveBinsecCall(info *types.Info, expr ast.Expr) binsecCall {
	if info.Types[expr].IsType() {
		return binsecCall{isConvert: true}
	}
	fun := ast.Unparen(expr)
	switch indexed := fun.(type) {
	case *ast.IndexExpr:
		fun = binsecInstantiatedFunc(info, indexed.X)
	case *ast.IndexListExpr:
		fun = binsecInstantiatedFunc(info, indexed.X)
	}
	var call binsecCall
	var obj types.Object
	switch x := fun.(type) {
	case *ast.Ident:
		obj = info.Uses[x]
	case *ast.SelectorExpr:
		call.sel = info.Selections[x]
		if call.sel != nil {
			obj = call.sel.Obj()
			if call.sel.Kind() == types.MethodVal {
				call.recv = x.X
			}
		} else {
			obj = info.Uses[x.Sel]
		}
	}
	call.fn, _ = obj.(*types.Func)
	call.builtin, _ = obj.(*types.Builtin)
	return call
}

func binsecInstantiatedFunc(info *types.Info, expr ast.Expr) ast.Expr {
	fun := ast.Unparen(expr)
	var ident *ast.Ident
	switch x := fun.(type) {
	case *ast.Ident:
		ident = x
	case *ast.SelectorExpr:
		ident = x.Sel
	}
	if _, ok := info.Instances[ident]; !ok {
		return nil
	}
	if _, ok := info.Uses[ident].(*types.Func); !ok {
		return nil
	}
	return fun
}

func (c binsecCall) static() bool {
	if c.fn == nil {
		return c.builtin != nil || c.isConvert
	}
	recv := c.fn.Signature().Recv()
	return recv == nil || !types.IsInterface(recv.Type()) && c.concreteSelection()
}

func (c binsecCall) concreteSelection() bool {
	return c.sel == nil || !types.IsInterface(c.sel.Recv())
}

func (c binsecCall) zeroizer() bool {
	if c.builtin != nil {
		return c.builtin.Name() == "clear"
	}
	if c.fn == nil {
		return false
	}
	name := c.fn.Name()
	for _, prefix := range [...]string{"clear", "Clear", "zeroize", "Zeroize", "wipe", "Wipe", "destroy", "Destroy"} {
		if strings.HasPrefix(name, prefix) {
			return true
		}
	}
	return false
}

func (c binsecCall) unevaluated() bool {
	if c.builtin == nil || c.builtin.Pkg() != types.Unsafe {
		return false
	}
	switch c.builtin.Name() {
	case "Sizeof", "Alignof", "Offsetof":
		return true
	default:
		return false
	}
}

func (c binsecCall) metadataOnly() bool {
	return c.builtin != nil && (c.builtin.Name() == "len" || c.builtin.Name() == "cap" || c.unevaluated())
}

func (f *binsecFlow) localProduction(c binsecCall) bool {
	return c.fn != nil && c.static() && c.fn.Pkg() != nil && c.fn.Pkg().Path() == f.pkg.PkgPath &&
		!f.fromTest(c.fn) && !c.zeroizer()
}

func (f *binsecFlow) fromTest(obj types.Object) bool {
	return binsecTestPosition(f.pkg.Fset, obj.Pos())
}

func (f *binsecFlow) checkHygiene() error {
	var err error
	ast.Inspect(f.decl.Body, func(n ast.Node) bool {
		if err != nil {
			return false
		}
		switch x := n.(type) {
		case *ast.CallExpr:
			err = f.checkCallHygiene(resolveBinsecCall(f.pkg.TypesInfo, x.Fun))
		case *ast.FuncLit:
			err = fmt.Errorf("function literals are not allowed in Binsec wrappers")
		case *ast.Ident:
			err = f.checkVarHygiene(x)
		}
		return err == nil
	})
	return err
}

func (f *binsecFlow) checkVarHygiene(id *ast.Ident) error {
	v, ok := f.pkg.TypesInfo.Uses[id].(*types.Var)
	// Test-defined struct fields describe memory in a wrapper argument, not
	// state stored outside the wrapper.
	if ok && !v.IsField() && !f.local(v) && f.fromTest(v) {
		return fmt.Errorf("reference to test variable %s outside the wrapper", v.Name())
	}
	return nil
}

func (f *binsecFlow) checkCallHygiene(call binsecCall) error {
	if call.fn != nil && f.fromTest(call.fn) {
		return fmt.Errorf("call to test helper %s", call.fn.Name())
	}
	if call.builtin != nil {
		switch name := call.builtin.Name(); name {
		case "copy", "append":
			return fmt.Errorf("builtin %s is not allowed in Binsec wrappers", name)
		}
	}
	return nil
}
