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
	"secretbox",
	"sealbox",
	"rng/drbg",
	"x509key",
}

var ditRequiredEntrypoints = map[string][]string{
	"secretbox": {"(*Key).AppendSeal", "(*Key).AppendOpen", "(*DeterministicKey).AppendSeal", "(*DeterministicKey).AppendOpen"},
	"sealbox":   {"(*PrivateKey).appendOpen", "(*PrivateKey).openStreamHeader"},
	"rng/drbg":  {"newGenerator", "(*Generator).GenerateRandom", "(*Generator).Reseed"},
	"x509key":   {"(Codec).MarshalPKCS8WithOptions", "(Codec).ParsePKCS8"},
}

type ditFileInfo struct {
	name  string
	funcs map[string]bool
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
		if err := checkDITPackageTargets(relPkg, pkgDir, files); err != nil {
			return err
		}
	}
	return nil
}

func checkDITPackageTargets(relPkg, pkgDir string, files []ditFileInfo) error {
	reqEntries := ditRequiredEntrypoints[relPkg]
	for _, tgt := range zeroizeTargets {
		selectedFuncs, found, err := ditCallSelected(pkgDir, files, tgt)
		if err != nil {
			return err
		}
		if !found {
			return fmt.Errorf("required secret-key package %s has 0 non-test calls to secretmem.Do in %s", relPkg, tgt.label())
		}
		for _, ep := range reqEntries {
			if !selectedFuncs[ep] {
				return fmt.Errorf("required secret-key entrypoint %s.%s missing secretmem.Do call in %s", relPkg, ep, tgt.label())
			}
		}
	}
	return nil
}

func ditCallSelected(dir string, files []ditFileInfo, tgt auditTarget) (map[string]bool, bool, error) {
	buildCtx := ditBuildContext(tgt)
	var funcs map[string]bool
	var found bool
	for _, f := range files {
		match, err := buildCtx.MatchFile(dir, f.name)
		if err != nil {
			return nil, false, fmt.Errorf("MatchFile %s (%s): %w", filepath.Join(dir, f.name), tgt.label(), err)
		}
		if !match {
			continue
		}
		found = true
		if funcs == nil {
			funcs = make(map[string]bool, len(f.funcs))
		}
		for fn := range f.funcs {
			funcs[fn] = true
		}
	}
	return funcs, found, nil
}

func ditCallFiles(pkgDir, secretmemImp string) ([]ditFileInfo, error) {
	entries, err := os.ReadDir(pkgDir)
	if err != nil {
		return nil, fmt.Errorf("read directory: %w", err)
	}
	var files []ditFileInfo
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
		funcs, err := checkDITCallbacks(fset, parsed, secretmemImp)
		if err != nil {
			return nil, err
		}
		if len(funcs) > 0 {
			files = append(files, ditFileInfo{name: ent.Name(), funcs: funcs})
		}
	}
	return files, nil
}

func checkDITCallbacks(fset *token.FileSet, file *ast.File, secretmemImp string) (map[string]bool, error) {
	alias := findImportAlias(file, secretmemImp)
	if alias == "" {
		return nil, nil
	}
	unsafeAlias := findImportAlias(file, "unsafe")
	funcs := make(map[string]bool)
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Body == nil {
			continue
		}
		hasCall, stub := inspectFuncDITCallbacks(fn.Body, alias, unsafeAlias)
		if stub.IsValid() {
			return nil, fmt.Errorf("%s: secretmem.Do has a stub or uninspectable callback", fset.Position(stub))
		}
		if hasCall {
			funcs[astFuncKey(fn)] = true
		}
	}
	return funcs, nil
}

func inspectFuncDITCallbacks(body *ast.BlockStmt, alias, unsafeAlias string) (bool, token.Pos) {
	var found bool
	var stub token.Pos
	ast.Inspect(body, func(n ast.Node) bool {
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
	return found, stub
}

func astFuncKey(fn *ast.FuncDecl) string {
	if fn.Recv == nil || len(fn.Recv.List) == 0 {
		return fn.Name.Name
	}
	recv := astReceiverTypeString(fn.Recv.List[0].Type)
	if recv == "" {
		return fn.Name.Name
	}
	return "(" + recv + ")." + fn.Name.Name
}

func astReceiverTypeString(expr ast.Expr) string {
	switch t := ast.Unparen(expr).(type) {
	case *ast.StarExpr:
		base := astReceiverTypeString(t.X)
		if base == "" {
			return ""
		}
		return "*" + base
	case *ast.IndexExpr:
		return astReceiverTypeString(t.X)
	case *ast.IndexListExpr:
		return astReceiverTypeString(t.X)
	case *ast.Ident:
		return t.Name
	default:
		return ""
	}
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
