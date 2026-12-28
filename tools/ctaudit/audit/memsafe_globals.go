package audit

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

type globalTableInfo struct {
	elemScalar   intDomain
	structFields map[string]fieldSummary
	structRows   map[int64]map[string]fieldSummary
	exactElems   map[int64]int64
	sliceLen     intDomain
	hasSliceLen  bool
}

func indexGlobalTables(db *summaryDB, prog *ssa.Program, loadedPkgs []*packages.Package) {
	pkgMap := make(map[string]*packages.Package, len(loadedPkgs))
	for _, p := range loadedPkgs {
		pkgMap[p.PkgPath] = p
	}
	for _, ssaPkg := range prog.AllPackages() {
		if ssaPkg == nil || ssaPkg.Pkg == nil {
			continue
		}
		if lp := pkgMap[ssaPkg.Pkg.Path()]; lp != nil {
			indexPkgGlobals(db, ssaPkg, lp)
		}
	}
}

func indexPkgGlobals(db *summaryDB, ssaPkg *ssa.Package, lp *packages.Package) {
	varDecls := collectPkgVarDecls(lp)
	for name, mem := range ssaPkg.Members {
		g, ok := mem.(*ssa.Global)
		if !ok {
			continue
		}
		expr, ok := varDecls[name]
		if !ok {
			continue
		}
		if info := evalGlobalLiteral(expr, lp.TypesInfo); info != nil {
			db.globals[g] = info
		}
	}
}

func collectPkgVarDecls(lp *packages.Package) map[string]ast.Expr {
	varDecls := make(map[string]ast.Expr)
	for _, f := range lp.Syntax {
		collectFileVarDecls(f, varDecls)
	}
	return varDecls
}

func collectFileVarDecls(f *ast.File, out map[string]ast.Expr) {
	for _, decl := range f.Decls {
		gd, ok := decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			continue
		}
		collectGenDeclVars(gd, out)
	}
}

func collectGenDeclVars(gd *ast.GenDecl, out map[string]ast.Expr) {
	for _, spec := range gd.Specs {
		vs, ok := spec.(*ast.ValueSpec)
		if !ok {
			continue
		}
		for i, name := range vs.Names {
			if i < len(vs.Values) {
				out[name.Name] = vs.Values[i]
			}
		}
	}
}

func evalGlobalLiteral(expr ast.Expr, info *types.Info) *globalTableInfo {
	cl, ok := expr.(*ast.CompositeLit)
	if !ok {
		return nil
	}
	t := info.TypeOf(cl)
	if t == nil {
		return nil
	}
	switch u := t.Underlying().(type) {
	case *types.Array:
		return evalSeqComposite(cl, info, u.Elem(), u.Len())
	case *types.Slice:
		return evalSeqComposite(cl, info, u.Elem(), int64(len(cl.Elts)))
	case *types.Struct:
		fs := evalStructLit(cl, info, u)
		if len(fs) == 0 {
			return nil
		}
		return &globalTableInfo{structFields: fs}
	default:
		return nil
	}
}

func evalSeqComposite(cl *ast.CompositeLit, info *types.Info, elemType types.Type, seqLen int64) *globalTableInfo {
	gi := &globalTableInfo{
		exactElems:   make(map[int64]int64),
		structFields: make(map[string]fieldSummary),
		sliceLen:     domainConst(seqLen),
		hasSliceLen:  true,
	}
	if isIntType(elemType) {
		return evalIntSeqComposite(cl, info, gi)
	}
	if st, ok := elemType.Underlying().(*types.Struct); ok {
		return evalStructSeqComposite(cl, info, st, gi)
	}
	return gi
}

func evalIntSeqComposite(cl *ast.CompositeLit, info *types.Info, gi *globalTableInfo) *globalTableInfo {
	var acc *intDomain
	idx := int64(0)
	for _, elt := range cl.Elts {
		valExpr, nextIdx := extractSeqElem(elt, idx, info)
		v, ok := evalConstExprInt64(valExpr, info)
		if !ok {
			return gi
		}
		gi.exactElems[nextIdx] = v
		acc = joinOptDomain(acc, domainConst(v))
		idx = nextIdx + 1
	}
	if acc != nil {
		gi.elemScalar = *acc
	}
	return gi
}

func evalStructSeqComposite(cl *ast.CompositeLit, info *types.Info, st *types.Struct, gi *globalTableInfo) *globalTableInfo {
	gi.structRows = make(map[int64]map[string]fieldSummary, len(cl.Elts))
	first := true
	idx := int64(0)
	for _, elt := range cl.Elts {
		valExpr, nextIdx := extractSeqElem(elt, idx, info)
		sub, ok := valExpr.(*ast.CompositeLit)
		if !ok {
			return gi
		}
		row := evalStructLit(sub, info, st)
		gi.structRows[nextIdx] = row
		if first {
			gi.structFields = row
			first = false
		} else {
			gi.structFields = joinFieldSummaryMap(gi.structFields, row)
		}
		idx = nextIdx + 1
	}
	return gi
}

func extractSeqElem(elt ast.Expr, idx int64, info *types.Info) (ast.Expr, int64) {
	if kv, ok := elt.(*ast.KeyValueExpr); ok {
		if k, okK := evalConstExprInt64(kv.Key, info); okK {
			idx = k
		}
		return kv.Value, idx
	}
	return elt, idx
}

func evalStructLit(cl *ast.CompositeLit, info *types.Info, st *types.Struct) map[string]fieldSummary {
	out := make(map[string]fieldSummary, st.NumFields())
	for f := range st.Fields() {
		if isIntType(f.Type()) {
			out[f.Name()] = fieldSummary{scalar: domainConst(0)}
		}
	}
	for i, elt := range cl.Elts {
		fname, valExpr, ok := resolveStructLitElem(i, elt, st)
		if !ok {
			continue
		}
		evalStructLitField(fname, valExpr, info, out)
	}
	return out
}

func resolveStructLitElem(i int, elt ast.Expr, st *types.Struct) (string, ast.Expr, bool) {
	if kv, ok := elt.(*ast.KeyValueExpr); ok {
		id, okID := kv.Key.(*ast.Ident)
		if !okID {
			return "", nil, false
		}
		return id.Name, kv.Value, true
	}
	if i < st.NumFields() {
		return st.Field(i).Name(), elt, true
	}
	return "", nil, false
}

func evalStructLitField(fname string, valExpr ast.Expr, info *types.Info, out map[string]fieldSummary) {
	if v, ok := evalConstExprInt64(valExpr, info); ok {
		out[fname] = fieldSummary{scalar: domainConst(v)}
		return
	}
	if evalNestedStructLit(fname, valExpr, info, out) {
		return
	}
	if isNonNilASTExpr(valExpr, info) {
		out[fname] = fieldSummary{nonNil: true}
		return
	}
	if t := info.TypeOf(valExpr); t != nil && isIntType(t) {
		out[fname] = fieldSummary{scalar: domainFromType(t)}
	}
}

func evalNestedStructLit(fname string, valExpr ast.Expr, info *types.Info, out map[string]fieldSummary) bool {
	subCL, ok := valExpr.(*ast.CompositeLit)
	if !ok {
		return false
	}
	subT := info.TypeOf(subCL)
	if subT == nil {
		return false
	}
	subSt, okS := subT.Underlying().(*types.Struct)
	if !okS {
		return false
	}
	for subName, subFS := range evalStructLit(subCL, info, subSt) {
		out[fname+"."+subName] = subFS
	}
	return true
}

func isNonNilASTExpr(expr ast.Expr, info *types.Info) bool {
	if expr == nil {
		return false
	}
	switch e := expr.(type) {
	case *ast.FuncLit:
		return true
	case *ast.UnaryExpr:
		return e.Op == token.AND
	case *ast.Ident:
		return e.Name != "nil" && isFuncUse(info, e)
	case *ast.SelectorExpr:
		return isFuncUse(info, e.Sel)
	default:
		return false
	}
}

func isFuncUse(info *types.Info, id *ast.Ident) bool {
	obj := info.Uses[id]
	if obj == nil {
		return false
	}
	_, isFunc := obj.(*types.Func)
	return isFunc
}

func evalConstExprInt64(expr ast.Expr, info *types.Info) (int64, bool) {
	tv, ok := info.Types[expr]
	if !ok || tv.Value == nil || tv.Value.Kind() != constant.Int {
		return 0, false
	}
	if n, exact := constant.Int64Val(tv.Value); exact {
		return n, true
	}
	return 0, false
}

func (db *summaryDB) lookupGlobalElemDomain(base ssa.Value, idxDom intDomain) (intDomain, bool) {
	g, ok := base.(*ssa.Global)
	if !ok {
		return domainTop(), false
	}
	gi := db.globals[g]
	if gi == nil {
		return domainTop(), false
	}
	if c, okC := idxDom.exact(); okC {
		if v, exists := gi.exactElems[c]; exists {
			return domainConst(v), true
		}
	}
	if gi.elemScalar.hasMin || gi.elemScalar.hasMax {
		return gi.elemScalar, true
	}
	return domainTop(), false
}

func (db *summaryDB) applyGlobalLoadFacts(g *ssa.Global, dst ssa.Value, st *blockState) {
	if isKnownNonNilGlobal(g) {
		st.nonNil[dst] = true
	}
	gi := db.globals[g]
	if gi == nil {
		return
	}
	if gi.hasSliceLen {
		st.sliceLens[dst] = gi.sliceLen
		st.nonNil[dst] = true
	}
	for fname, fs := range gi.structFields {
		applyFieldSummaryToState(dst, fname, fs, st)
	}
}

func (db *summaryDB) applyGlobalStructElemFacts(base ssa.Value, idxDom intDomain, dst ssa.Value, st *blockState) {
	g, ok := base.(*ssa.Global)
	if !ok {
		return
	}
	gi := db.globals[g]
	if gi == nil {
		return
	}
	fields := selectGlobalStructRows(gi, idxDom)
	for fname, fs := range fields {
		applyFieldSummaryToState(dst, fname, fs, st)
	}
}

func selectGlobalStructRows(gi *globalTableInfo, idxDom intDomain) map[string]fieldSummary {
	if len(gi.structRows) == 0 || !idxDom.hasMin || !idxDom.hasMax || idxDom.maxVal-idxDom.minVal > 32 {
		return gi.structFields
	}
	var matched map[string]fieldSummary
	for i := idxDom.minVal; i <= idxDom.maxVal; i++ {
		row, exists := gi.structRows[i]
		if !exists {
			return gi.structFields
		}
		if matched == nil {
			matched = row
		} else {
			matched = joinFieldSummaryMap(matched, row)
		}
	}
	if len(matched) == 0 {
		return gi.structFields
	}
	return matched
}

func applyFieldSummaryToState(base ssa.Value, fname string, fs fieldSummary, st *blockState) {
	fk := fieldKey{base: base, field: fname}
	if fs.nonNil {
		st.fieldNonNil[fk] = true
	}
	if hasDomainConstraint(fs.scalar) {
		st.fieldScalars[fk] = meetOrSetDomain(st.fieldScalars, fk, fs.scalar)
	}
	if fs.hasLen {
		st.fieldLens[fk] = meetOrSetDomain(st.fieldLens, fk, fs.lenDom)
	}
}

func (db *summaryDB) applyCallReturnFacts(call *ssa.Call, callee *ssa.Function, st *blockState) {
	if applyStdlibReturnFacts(call, callee, st) {
		return
	}
	sum := db.get(callee)
	if sum == nil {
		return
	}
	applyBucketSlotToVal(call, 0, &sum.retAll, st)
	st.applyTriSummaryToVal(call, call, 0, sum)
}

func (db *summaryDB) applyCallExtractFacts(call *ssa.Call, callee *ssa.Function, ext *ssa.Extract, st *blockState) {
	sum := db.get(callee)
	if sum == nil {
		return
	}
	applyBucketSlotToVal(ext, ext.Index, &sum.retAll, st)
	st.applyTriSummaryToVal(call, ext, ext.Index, sum)
}

func applyBucketSlotToVal(dst ssa.Value, idx int, bucket *returnBucket, st *blockState) {
	if bucket.nonNil[idx] {
		st.nonNil[dst] = true
	}
	if d, ok := bucket.scalar[idx]; ok {
		st.scalars[dst] = d.meet(domainFromType(dst.Type()))
	}
	if d, ok := bucket.lens[idx]; ok {
		st.sliceLens[dst] = d
	}
	for fname, fs := range bucket.fields[idx] {
		applyFieldSummaryToState(dst, fname, fs, st)
	}
}

func (st *blockState) applyTriSummaryToVal(call *ssa.Call, dst ssa.Value, idx int, sum *funcSummary) {
	if pIdx, ok := sum.returnTriOfParam[idx]; ok && pIdx < len(call.Call.Args) {
		st.triOf[dst] = call.Call.Args[pIdx]
	}
	if pIdx, ok := sum.returnTriBoundParam[idx]; ok && pIdx < len(call.Call.Args) {
		st.triBound[dst] = call.Call.Args[pIdx]
	}
}

func (db *summaryDB) applyCallErrNilFacts(call *ssa.Call, callee *ssa.Function, st *blockState) {
	applyStdlibErrNilFacts(call, callee, st)
	sum := db.get(callee)
	if sum == nil {
		return
	}
	applyCondBucketToExtracts(call, &sum.retErrNil, st)
	applyParamGuardsToCall(call, sum.errNilParamGuards, st)
	applyReturnRelParamsToCall(call, sum.returnRelErrNil, st)
}

func (db *summaryDB) applyCallOkTrueFacts(call *ssa.Call, callee *ssa.Function, st *blockState) {
	sum := db.get(callee)
	if sum == nil {
		return
	}
	applyCondBucketToExtracts(call, &sum.retOkTrue, st)
	applyParamGuardsToCall(call, sum.okTrueParamGuards, st)
	applyReturnRelParamsToCall(call, sum.returnRelOkTrue, st)
}

func applyReturnRelParamsToCall(call *ssa.Call, rels []returnRelParam, st *blockState) {
	for _, rr := range rels {
		if rr.paramIdx < 0 || rr.paramIdx >= len(call.Call.Args) {
			continue
		}
		arg := call.Call.Args[rr.paramIdx]
		for val, ts := range st.env.tupleSources {
			if ts.call == call && ts.index == rr.retIdx {
				st.rels.addDiff(relKey{val: val, kind: relVal}, relKey{val: arg, kind: relLen}, rr.diff)
			}
		}
	}
}

func applyCondBucketToExtracts(call *ssa.Call, bucket *returnBucket, st *blockState) {
	for val, ts := range st.env.tupleSources {
		if ts.call != call {
			continue
		}
		i := ts.index
		if bucket.nonNil[i] {
			st.nonNil[val] = true
		}
		if d, ok := bucket.scalar[i]; ok {
			st.scalars[val] = st.scalarDomain(val).meet(d)
		}
		if d, ok := bucket.lens[i]; ok {
			st.sliceLens[val] = st.sliceLenDomain(val).meet(d)
		}
		for fname, fs := range bucket.fields[i] {
			applyFieldSummaryToState(val, fname, fs, st)
		}
	}
}

func applyParamGuardsToCall(call *ssa.Call, guards []paramGuard, st *blockState) {
	for _, g := range guards {
		if g.paramIdx < 0 || g.paramIdx >= len(call.Call.Args) {
			continue
		}
		arg := call.Call.Args[g.paramIdx]
		if applyRelationalParamGuard(call, arg, g, st) {
			continue
		}
		applyUnaryParamGuard(arg, g, st)
	}
}

func applyRelationalParamGuard(call *ssa.Call, arg ssa.Value, g paramGuard, st *blockState) bool {
	if g.relKind == 0 || g.otherIdx < 0 || g.otherIdx >= len(call.Call.Args) {
		return g.relKind != 0
	}
	other := call.Call.Args[g.otherIdx]
	switch g.relKind {
	case 1:
		st.rels.addEq(relKey{val: arg, kind: relLen}, relKey{val: other, kind: relLen}, 0)
	case 2:
		st.disjointPairs[makeValPair(arg, other)] = true
	case 3:
		st.rels.addDiff(relKey{val: other, kind: relVal}, relKey{val: arg, kind: relLen}, 0)
		if dOther := st.scalarDomain(other); dOther.hasMin {
			st.sliceLens[arg] = st.sliceLenDomain(arg).meet(domainGe(dOther.minVal))
		}
	default:
	}
	return true
}

func applyUnaryParamGuard(arg ssa.Value, g paramGuard, st *blockState) {
	if g.nonNil {
		st.nonNil[arg] = true
	}
	if g.nonZeroStr {
		propagateNonZeroToSource(arg, st)
	}
	if hasDomainConstraint(g.scalar) {
		st.setScalar(arg, st.scalarDomain(arg).meet(g.scalar))
	}
	if g.hasLen {
		st.sliceLens[arg] = st.sliceLenDomain(arg).meet(g.lenDom)
	}
	for fname, fs := range g.fields {
		propagateFieldGuardToSource(arg, fname, fs, st)
	}
}

func propagateNonZeroToSource(arg ssa.Value, st *blockState) {
	st.markStructNonZero(arg)
	un, okU := arg.(*ssa.UnOp)
	if !okU || un.Op != token.MUL {
		return
	}
	if fa, okF := un.X.(*ssa.FieldAddr); okF {
		if base, path := resolveFieldAddrPath(fa); path != "" {
			st.copySubFieldFactsTo(arg, base, path+".")
			if isUnexportedFieldPath(path) {
				st.markStructNonZero(base)
			}
		}
		return
	}
	if alloc, okA := un.X.(*ssa.Alloc); okA {
		st.copyFieldFacts(arg, alloc)
		st.markStructNonZero(alloc)
	}
}

func propagateFieldGuardToSource(arg ssa.Value, fname string, fs fieldSummary, st *blockState) {
	applyFieldSummaryToState(arg, fname, fs, st)
	un, okU := arg.(*ssa.UnOp)
	if !okU || un.Op != token.MUL {
		return
	}
	if fa, okF := un.X.(*ssa.FieldAddr); okF {
		if base, path := resolveFieldAddrPath(fa); path != "" {
			applyFieldSummaryToState(base, path+"."+fname, fs, st)
		}
		return
	}
	if alloc, okA := un.X.(*ssa.Alloc); okA {
		applyFieldSummaryToState(alloc, fname, fs, st)
		if held, okH := st.allocSlotVal[alloc]; okH && held != nil {
			applyFieldSummaryToState(held, fname, fs, st)
		}
	}
}

func isKnownNonNilGlobal(g *ssa.Global) bool {
	if g == nil || g.Pkg == nil || g.Pkg.Pkg == nil {
		return false
	}
	full := g.Pkg.Pkg.Path() + "." + g.Name()
	switch full {
	case "crypto/rand.Reader",
		"encoding/binary.BigEndian",
		"encoding/binary.LittleEndian",
		"io.Discard",
		"os.Stdout",
		"os.Stderr",
		"os.Stdin":
		return true
	default:
		return strings.HasPrefix(g.Name(), "Err")
	}
}

func applyStdlibReturnFacts(call *ssa.Call, callee *ssa.Function, st *blockState) bool {
	sym := ssaFuncSymbol(callee)
	switch sym {
	case "crypto/sha256.New", "crypto/sha256.New224",
		"crypto/sha512.New", "crypto/sha512.New384", "crypto/sha512.New512_256",
		"crypto/sha3.New256", "crypto/sha3.New384", "crypto/sha3.New512",
		"crypto/sha3.NewSHAKE128", "crypto/sha3.NewSHAKE256",
		"crypto/sha3.NewCSHAKE128", "crypto/sha3.NewCSHAKE256",
		"crypto/hmac.New",
		"crypto/ecdh.X25519", "crypto/ecdh.P256", "crypto/ecdh.P384", "crypto/ecdh.P521",
		"errors.New", "fmt.Errorf",
		"bytes.NewBuffer", "bytes.NewReader", "strings.NewReader",
		"io.LimitReader", "bufio.NewReader", "bufio.NewWriter",
		"context.Background", "context.TODO",
		"math/big.NewInt":
		st.nonNil[call] = true
		return true
	default:
		return false
	}
}

func applyStdlibErrNilFacts(call *ssa.Call, callee *ssa.Function, st *blockState) {
	sym := ssaFuncSymbol(callee)
	switch sym {
	case "crypto/aes.NewCipher",
		"crypto/cipher.NewGCM",
		"crypto/cipher.NewGCMWithNonceSize",
		"crypto/cipher.NewGCMWithTagSize",
		"golang.org/x/crypto/chacha20poly1305.New",
		"golang.org/x/crypto/chacha20poly1305.NewX",
		"crypto/mlkem.NewDecapsulationKey768",
		"crypto/mlkem.NewDecapsulationKey1024",
		"crypto/mlkem.NewEncapsulationKey768",
		"crypto/mlkem.NewEncapsulationKey1024",
		"crypto/mlkem.GenerateKey768",
		"crypto/mlkem.GenerateKey1024",
		"crypto/ed25519.GenerateKey",
		"crypto/ecdh.(Curve).GenerateKey",
		"crypto/ecdh.(Curve).NewPrivateKey",
		"crypto/ecdh.(Curve).NewPublicKey",
		"crypto/x509.ParsePKIXPublicKey",
		"crypto/x509.ParsePKCS8PrivateKey":
		for val, ts := range st.env.tupleSources {
			if ts.call == call && ts.index == 0 {
				st.nonNil[val] = true
			}
		}
	default:
		// Fail-closed: do not assume non-nil for unlisted external functions.
	}
}

func isTrueConst(v ssa.Value) bool {
	c, ok := v.(*ssa.Const)
	if !ok {
		return false
	}
	b, okB := constBool(c)
	return okB && b
}

func isFalseConst(v ssa.Value) bool {
	c, ok := v.(*ssa.Const)
	if !ok {
		return false
	}
	b, okB := constBool(c)
	return okB && !b
}
