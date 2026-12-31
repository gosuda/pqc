package audit

import (
	"context"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"os"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/packages"
)

type binsecPackageSet struct {
	prod map[string]*packages.Package
	test map[string]*packages.Package
}

func checkBinsecTypedEntries(ctx context.Context, root string, entries []binsecManifestEntry) error {
	for _, mode := range []string{"purego", "default"} {
		patterns := binsecPackagePatterns(entries, mode)
		if len(patterns) == 0 {
			continue
		}
		pkgs, err := loadBinsecTypedPackages(ctx, root, mode, patterns)
		if err != nil {
			return fmt.Errorf("ctaudit binsec-harness: %s load: %w", mode, err)
		}
		for _, e := range entries {
			if e.buildMode != mode {
				continue
			}
			if err := pkgs.checkEntry(e); err != nil {
				return fmt.Errorf("ctaudit binsec-harness: verify/binsec/shards/%s.txt:%d (%s): %w", e.shard, e.line, e.symbol, err)
			}
		}
	}
	return nil
}

func binsecPackagePatterns(entries []binsecManifestEntry, mode string) []string {
	patterns := make(map[string]struct{})
	for _, e := range entries {
		if e.buildMode == mode {
			imp, _, _ := splitBinsecSymbol(e.symbol) // validated by the manifest parser
			patterns[e.pkg] = struct{}{}
			patterns["./"+strings.TrimPrefix(imp, binsecModulePrefix+"/")] = struct{}{}
		}
	}
	return slices.Sorted(maps.Keys(patterns))
}

func loadBinsecTypedPackages(ctx context.Context, root, mode string, patterns []string) (binsecPackageSet, error) {
	cfg := &packages.Config{
		Context: ctx,
		Dir:     root,
		Mode:    packages.NeedName | packages.NeedFiles | packages.NeedTypes | packages.NeedTypesInfo | packages.NeedSyntax,
		Tests:   true,
		Env:     append(os.Environ(), "GOOS=linux", "GOARCH=amd64", "CGO_ENABLED=0", "GOEXPERIMENT=", "GOFLAGS=", resolveGoWorkEnv(root)),
	}
	if mode == "purego" {
		cfg.BuildFlags = []string{"-tags=purego"}
	}
	loaded, err := packages.Load(cfg, patterns...) //nolint:contextcheck // ctx passed via packages.Config.Context
	if err != nil {
		return binsecPackageSet{}, err
	}
	out := binsecPackageSet{prod: make(map[string]*packages.Package), test: make(map[string]*packages.Package)}
	for _, p := range loaded {
		if p.ID == p.PkgPath {
			out.prod[p.PkgPath] = p
		} else if strings.HasSuffix(p.ID, " ["+p.PkgPath+".test]") {
			out.test[p.PkgPath] = p
		}
	}
	return out, nil
}

func (pkgs binsecPackageSet) checkEntry(e binsecManifestEntry) error {
	imp, name, err := splitBinsecSymbol(e.symbol)
	if err != nil {
		return err
	}
	buildPkg := binsecModulePrefix + "/" + strings.TrimPrefix(e.pkg, "./")
	if err := checkBinsecPackage(pkgs.prod[buildPkg], buildPkg); err != nil {
		return err
	}
	wrapper := strings.HasPrefix(name, "binsec")
	pkg := pkgs.prod[imp]
	if wrapper {
		pkg = pkgs.test[imp]
	}
	if err := checkBinsecPackage(pkg, imp); err != nil {
		return err
	}
	decl, fn := findBinsecDecl(pkg, name, wrapper)
	if decl == nil {
		return fmt.Errorf("symbol %s not found in %s source for build mode %q", e.symbol, imp, e.buildMode)
	}
	params := fn.Signature().Params()
	if err := validateBinsecABI(e, decl, params); err != nil {
		return err
	}
	if wrapper {
		return validateBinsecWiring(e, pkg, decl, params)
	}
	return nil
}

func checkBinsecPackage(pkg *packages.Package, imp string) error {
	if pkg == nil {
		return fmt.Errorf("package %s not loaded", imp)
	}
	if len(pkg.Errors) != 0 {
		return fmt.Errorf("package %s: %w", imp, pkg.Errors[0])
	}
	return nil
}

func findBinsecDecl(pkg *packages.Package, name string, test bool) (*ast.FuncDecl, *types.Func) {
	fn, ok := pkg.Types.Scope().Lookup(name).(*types.Func)
	if !ok || binsecTestPosition(pkg.Fset, fn.Pos()) != test {
		return nil, nil
	}
	for _, file := range pkg.Syntax {
		if file.FileStart <= fn.Pos() && fn.Pos() < file.FileEnd {
			return binsecDeclInFile(pkg.TypesInfo, file, fn), fn
		}
	}
	return nil, nil
}

func binsecDeclInFile(info *types.Info, file *ast.File, fn *types.Func) *ast.FuncDecl {
	for _, decl := range file.Decls {
		if d, ok := decl.(*ast.FuncDecl); ok && info.Defs[d.Name] == fn {
			return d
		}
	}
	return nil
}

func binsecTestPosition(fset *token.FileSet, pos token.Pos) bool {
	return strings.HasSuffix(fset.PositionFor(pos, false).Filename, "_test.go")
}

func validateBinsecABI(e binsecManifestEntry, decl *ast.FuncDecl, params *types.Tuple) error {
	if err := checkBinsecCallingConvention(e.targetMode, decl); err != nil {
		return err
	}
	if params.Len() > maxBinsecArgs {
		return fmt.Errorf("declares %d parameter(s), exceeding the %d-argument ABI limit", params.Len(), maxBinsecArgs)
	}
	args := strings.Split(e.argSpec, ",")
	if params.Len() != len(args) {
		return fmt.Errorf("arg_spec %q has %d arg(s), but %s declares %d parameter(s)", e.argSpec, len(args), e.symbol, params.Len())
	}
	for i, arg := range args {
		if err := validateBinsecParam(e.targetMode, params.At(i).Type(), arg); err != nil {
			return fmt.Errorf("parameter %d: %w", i+1, err)
		}
	}
	return nil
}

func checkBinsecCallingConvention(mode string, decl *ast.FuncDecl) error {
	switch {
	case decl.Type.TypeParams != nil:
		return fmt.Errorf("generic targets do not have a fixed Binsec ABI")
	case mode == "abi0_ptr" && decl.Body != nil:
		return fmt.Errorf("target_mode %q requires a bodyless assembly declaration", mode)
	case mode != "abi0_ptr" && decl.Body == nil:
		return fmt.Errorf("target_mode %q requires a Go body", mode)
	default:
		return nil
	}
}

func validateBinsecParam(mode string, typ types.Type, arg string) error {
	if mode == "scalar" {
		if !isBinsecScalar(typ) {
			return fmt.Errorf("target_mode %q requires non-pointer scalar parameters of fixed width, got %s", mode, typ)
		}
		return nil
	}
	ptr, ok := typ.Underlying().(*types.Pointer)
	if !ok {
		return fmt.Errorf("target_mode %q requires pointer parameters, got %s", mode, typ)
	}
	elem := ptr.Elem()
	if !isBinsecFlat(elem) {
		return fmt.Errorf("pointer element %s is not flat fixed-width memory", elem)
	}
	_, width, _ := strings.Cut(arg, ":")
	want, _ := strconv.Atoi(width) // validated by the manifest parser
	if got := types.SizesFor("gc", "amd64").Sizeof(elem); got != int64(want) {
		return fmt.Errorf("pointer width %d does not match gc/amd64 size %d of %s", want, got, elem)
	}
	return nil
}

func isBinsecScalar(typ types.Type) bool {
	basic, ok := typ.Underlying().(*types.Basic)
	if !ok {
		return false
	}
	switch basic.Kind() {
	case types.Bool, types.Int8, types.Int16, types.Int32, types.Int64,
		types.Uint8, types.Uint16, types.Uint32, types.Uint64:
		return true
	default:
		return false
	}
}

func isBinsecFlat(typ types.Type) bool {
	switch t := typ.Underlying().(type) {
	case *types.Array:
		return isBinsecFlat(t.Elem())
	case *types.Struct:
		for field := range t.Fields() {
			if !isBinsecFlat(field.Type()) {
				return false
			}
		}
		return true
	default:
		return isBinsecScalar(t)
	}
}
