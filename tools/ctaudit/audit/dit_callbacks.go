package audit

import (
	"context"
	"fmt"
	"go/ast"
	"go/token"
	"os"
	"path/filepath"
)

var ditRequiredPkgs = []string{
	"curve/x448",
	"curve/ed448",
	"curve/decaf448",
	"aead/aegis256",
	"aead/aesgcmsiv",
	"aead/xaes256gcm",
	"internal/ctxaead",
	"internal/boxaead",
	"internal/cascade",
	"kem/mlkem",
	"kem/sntrup",
	"kem/hqc",
	"kem/frodo",
	"kem/mceliece",
	"kem/hybrid/xwing",
	"kem/hybrid/mlkemecdh",
	"kem/hybrid/openssh",
	"sign/mldsa",
	"sign/slhdsa",
	"sign/hybrid/mldsaed25519",
	"sign/hybrid/mldsaed448",
	"sign/stateful/lms",
	"sign/stateful/xmss",
	"hpke",
	"authbox",
	"cascade",
	"cascade/cookie",
	"sign/exp/fndsa",
	"sign/exp/faest",
	"sign/exp/mayo",
	"sign/exp/uov",
	"sign/exp/sdith",
}

func checkDITRequiredPackages(ctx context.Context, repoRoot, secretmemImp string) error {
	for _, relPkg := range ditRequiredPkgs {
		if err := ctx.Err(); err != nil {
			return err
		}
		pkgDir := filepath.Join(repoRoot, filepath.FromSlash(relPkg))
		files, err := ditCallFiles(pkgDir, secretmemImp)
		if err != nil {
			return fmt.Errorf("package %s: %w", relPkg, err)
		}
		for _, tgt := range zeroizeTargets {
			found, err := ditCallSelected(pkgDir, files, tgt)
			if err != nil {
				return err
			}
			if !found {
				return fmt.Errorf("required secret-key package %s has 0 non-test calls to secretmem.Do in %s", relPkg, tgt.label())
			}
		}
	}
	return nil
}

func ditCallSelected(dir string, files []string, tgt auditTarget) (bool, error) {
	buildCtx := ditBuildContext(tgt)
	for _, name := range files {
		match, err := buildCtx.MatchFile(dir, name)
		if err != nil {
			return false, fmt.Errorf("MatchFile %s (%s): %w", filepath.Join(dir, name), tgt.label(), err)
		}
		if match {
			return true, nil
		}
	}
	return false, nil
}

func ditCallFiles(pkgDir, secretmemImp string) ([]string, error) {
	entries, err := os.ReadDir(pkgDir)
	if err != nil {
		return nil, fmt.Errorf("read directory: %w", err)
	}
	var files []string
	for _, ent := range entries {
		if ent.IsDir() || !isNonTestGoFile(ent.Name()) {
			continue
		}
		fset := token.NewFileSet()
		parsed, err := parseDITGoFile(fset, filepath.Join(pkgDir, ent.Name()), 0)
		if err != nil {
			return nil, err
		}
		// MatchFile checks filename and build tags, not implicit cgo exclusion.
		if _, _, cgo := inspectImport(parsed, "C"); cgo {
			continue
		}
		found, err := checkDITCallbacks(fset, parsed, secretmemImp)
		if err != nil {
			return nil, err
		}
		if found {
			files = append(files, ent.Name())
		}
	}
	return files, nil
}

func checkDITCallbacks(fset *token.FileSet, file *ast.File, secretmemImp string) (bool, error) {
	alias := findImportAlias(file, secretmemImp)
	if alias == "" {
		return false, nil
	}
	unsafeAlias := findImportAlias(file, "unsafe")
	var found bool
	var stub token.Pos
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Body == nil {
			continue
		}
		ast.Inspect(fn.Body, func(n ast.Node) bool {
			if stub.IsValid() {
				return false
			}
			call, ok := n.(*ast.CallExpr)
			if !ok || !isIdentSelectorCall(call, alias, "Do") {
				return true
			}
			if len(call.Args) != 1 || !hasDITCallbackWork(ditCallbackBody(call.Args[0]), alias, unsafeAlias) {
				stub = call.Pos()
				return false
			}
			found = true
			return true
		})
		if stub.IsValid() {
			return false, fmt.Errorf("%s: secretmem.Do has a stub or uninspectable callback", fset.Position(stub))
		}
	}
	return found, nil
}

func ditCallbackBody(expr ast.Expr) *ast.BlockStmt {
	expr = ast.Unparen(expr)
	arg, ok := expr.(*ast.Ident)
	if !ok {
		return ditFuncLitBody(expr)
	}
	// Resolve declarations using the parser's syntactic scope, not data flow.
	if arg.Obj == nil {
		return nil
	}
	return ditDeclaredCallbackBody(arg.Obj.Decl)
}

func ditDeclaredCallbackBody(decl any) *ast.BlockStmt {
	switch decl := decl.(type) {
	case *ast.FuncDecl:
		return decl.Body
	case *ast.AssignStmt:
		if decl.Tok == token.DEFINE && len(decl.Lhs) == 1 && len(decl.Rhs) == 1 {
			return ditFuncLitBody(decl.Rhs[0])
		}
	case *ast.ValueSpec:
		if len(decl.Names) == 1 && len(decl.Values) == 1 {
			return ditFuncLitBody(decl.Values[0])
		}
	}
	return nil
}

func ditFuncLitBody(expr ast.Expr) *ast.BlockStmt {
	if lit, ok := ast.Unparen(expr).(*ast.FuncLit); ok {
		return lit.Body
	}
	return nil
}

func hasDITCallbackWork(body *ast.BlockStmt, secretmemAlias, unsafeAlias string) bool {
	if body == nil {
		return false
	}
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if found {
			return false
		}
		switch item := n.(type) {
		case *ast.FuncLit, *ast.GoStmt:
			return false
		case *ast.CallExpr:
			found = isDITWorkCall(item.Fun, secretmemAlias, unsafeAlias)
		}
		return !found
	})
	return found
}

func isDITWorkCall(fun ast.Expr, secretmemAlias, unsafeAlias string) bool {
	switch expr := ast.Unparen(fun).(type) {
	case *ast.Ident:
		switch expr.Name {
		case "append", "cap", "clear", "close", "complex", "copy", "delete", "imag",
			"len", "make", "max", "min", "new", "panic", "print", "println", "real", "recover",
			"bool", "byte", "complex64", "complex128", "float32", "float64",
			"int", "int8", "int16", "int32", "int64", "rune", "string",
			"uint", "uint8", "uint16", "uint32", "uint64", "uintptr":
			return false
		}
		return true
	case *ast.SelectorExpr:
		id, ok := ast.Unparen(expr.X).(*ast.Ident)
		return !ok || (id.Name != secretmemAlias && id.Name != unsafeAlias)
	case *ast.IndexExpr:
		return isDITWorkCall(expr.X, secretmemAlias, unsafeAlias)
	case *ast.IndexListExpr:
		return isDITWorkCall(expr.X, secretmemAlias, unsafeAlias)
	default:
		return false
	}
}
