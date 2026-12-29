// Package ir defines the typed intermediate representation extracted from Go2Lean-Pure
// packages and provides call-graph closure and topological ordering.
package ir

import (
	"go/ast"
	"go/types"

	"golang.org/x/tools/go/packages"

	"gosuda.org/pqc/tools/go2lean/internal/loader"
	"gosuda.org/pqc/tools/go2lean/internal/manifest"
	"gosuda.org/pqc/tools/go2lean/internal/sanitize"
)

// LoopKind classifies a structurally terminating Go loop.
type LoopKind int

const (
	// LoopRangeInt is `for i := range N` or `for i := lo; i < hi; i++` (step 1).
	LoopRangeInt LoopKind = iota + 1
	// LoopRangeStep is `for i := lo; i < hi; i += step` with constant positive step.
	LoopRangeStep
	// LoopDown is `for i := hi; i >= lo; i--` (inclusive descending by 1).
	LoopDown
	// LoopFuel is a bounded geometric or fuel-annotated loop lowered via forFuel/forFuelCtl.
	LoopFuel
)

// LoopInfo holds verified structural loop metadata for a single *ast.ForStmt or *ast.RangeStmt.
type LoopInfo struct {
	Kind           LoopKind
	VarName        string
	VarObj         *types.Var
	VarType        types.Type
	ValName        string
	ValObj         *types.Var
	LoExpr         ast.Expr
	LoStrict       bool
	HiExpr         ast.Expr
	HiInclusive    bool
	AltHiExpr      ast.Expr
	Step           int64
	Fuel           int
	CondExpr       ast.Expr
	PostStmt       ast.Stmt
	BodyStmts      []ast.Stmt
	RangeSliceExpr ast.Expr
	RangeSliceType types.Type
	NeedsCtl       bool
}

// TypeDecl represents a named Go struct or type alias/definition lowered to Lean.
type TypeDecl struct {
	GoName   string
	LeanName string
	Obj      *types.TypeName
	IsStruct bool
	IsAlias  bool
	Type     types.Type
	Struct   *types.Struct
}

// ConstDecl represents a package-level Go constant referenced by extracted code.
type ConstDecl struct {
	GoName   string
	LeanName string
	Obj      *types.Const
}

// TableDecl represents a strictly read-only package-level Go lookup table var.
type TableDecl struct {
	GoName   string
	LeanName string
	Obj      *types.Var
	InitExpr ast.Expr
}

// ParamSpec describes one parameter (or method receiver) of an extracted Go function.
type ParamSpec struct {
	GoName   string
	LeanName string
	Obj      *types.Var
	Type     types.Type
	IsPtr    bool
	Mutated  bool
}

// RetSpec describes one Go return value of an extracted function.
type RetSpec struct {
	GoName   string
	LeanName string
	Obj      *types.Var
	Type     types.Type
}

// FuncSummary stores cross-unit mutation and read-before-write metadata for a function.
type FuncSummary struct {
	UnitName      string
	LeanName      string
	MutParamIdx   []int
	MutParamSet   map[int]bool
	ReadBeforeMut map[[2]int]bool
	NumParams     int
	NumReturns    int
	HasReceiver   bool
}

// FuncDecl represents one verified Go2Lean-Pure function or method.
type FuncDecl struct {
	GoKey          string
	GoName         string
	LeanName       string
	Obj            *types.Func
	Decl           *ast.FuncDecl
	Params         []ParamSpec
	Returns        []RetSpec
	MutParamIdx    []int
	MutParamSet    map[int]bool
	ReadBeforeMut  map[[2]int]bool
	Loops          map[ast.Node]*LoopInfo
	SelfRecursive  bool
	DecreasesParam string
	DecreasesType  types.Type
	Calls          []*types.Func
}

// UnitIR holds the fully checked, topologically sorted declarations for one Lean module.
type UnitIR struct {
	Spec       manifest.UnitSpec
	Namespace  string
	Pkg        *packages.Package
	RepoRoot   string
	Provenance []loader.FileProvenance
	Deps       []string
	Types      []*TypeDecl
	Consts     []*ConstDecl
	Tables     []*TableDecl
	Funcs      []*FuncDecl
	FuncByObj  map[*types.Func]*FuncDecl
	TypeByObj  map[*types.TypeName]*TypeDecl
	ConstByObj map[*types.Const]*ConstDecl
	TableByObj map[*types.Var]*TableDecl
	PkgToUnit  map[string]string
}

// WorkspaceIR holds all translated units and cross-unit summaries.
type WorkspaceIR struct {
	Manifest  manifest.Manifest
	Units     []*UnitIR
	UnitByPkg map[string]*UnitIR
	Summaries map[*types.Func]*FuncSummary
}

// FuncKey returns a deterministic Go-level key for a function or method.
func FuncKey(fn *types.Func) string {
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() == nil {
		return fn.Name()
	}
	recvType := sig.Recv().Type()
	if ptr, isPtr := recvType.(*types.Pointer); isPtr {
		recvType = ptr.Elem()
	}
	if named, isNamed := recvType.(*types.Named); isNamed {
		return named.Obj().Name() + "_" + fn.Name()
	}
	return fn.Name()
}

// LeanFuncName returns the sanitized Lean identifier for a Go function or method.
func LeanFuncName(fn *types.Func) string {
	return sanitize.Ident(FuncKey(fn))
}

// MatchesSymbol reports whether a manifest symbol name refers to fn.
func MatchesSymbol(fn *types.Func, sym string) bool {
	if fn.Name() == sym || FuncKey(fn) == sym {
		return true
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() == nil {
		return false
	}
	recvType := sig.Recv().Type()
	if ptr, isPtr := recvType.(*types.Pointer); isPtr {
		recvType = ptr.Elem()
	}
	if named, isNamed := recvType.(*types.Named); isNamed {
		name := named.Obj().Name()
		if sym == name+"."+fn.Name() || sym == "(*"+name+")."+fn.Name() {
			return true
		}
	}
	return false
}
