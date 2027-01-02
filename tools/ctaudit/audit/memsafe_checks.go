package audit

import (
	"fmt"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

type memSafeFinding struct {
	pkg    string
	pos    string
	fnName string
	kind   string
	detail string
}

func (f memSafeFinding) String() string {
	return fmt.Sprintf("%s: [%s] %s (%s)", f.pos, f.kind, f.detail, f.fnName)
}

type auditRunCtx struct {
	repoRoot     string
	modPath      string
	gobra        *gobraIndex
	summaries    *summaryDB
	pkgSyntax    map[string]*packages.Package
	auditedAnons map[closureAuditKey]bool
	stats        *memSafeStats
	findings     *[]memSafeFinding
}

type siteLoc struct {
	fset *token.FileSet
	pos  token.Pos
	fn   *ssa.Function
	pkg  string
}

// A synthetic bound-method wrapper can be shared by callers in different packages.
type closureAuditKey struct {
	fn  *ssa.Function
	pkg string
}

func (c *auditRunCtx) closureKey(fn *ssa.Function, fallbackPkg string) closureAuditKey {
	if fn != nil && fn.Pkg != nil && fn.Pkg.Pkg != nil {
		fallbackPkg = memSafePkgKey(fn.Pkg.Pkg.Path(), c.modPath)
	}
	return closureAuditKey{fn: fn, pkg: fallbackPkg}
}

func (c *auditRunCtx) addFinding(loc siteLoc, kind, detail string) {
	if !loc.pos.IsValid() && loc.fn != nil {
		loc.pos = loc.fn.Pos()
		detail = "synthetic instruction in function: " + detail
	}
	*c.findings = append(*c.findings, memSafeFinding{
		pkg:    loc.pkg,
		pos:    posString(loc.fset, loc.pos, c.repoRoot),
		fnName: ssaFuncSymbol(loc.fn),
		kind:   kind,
		detail: detail,
	})
}

func (c *auditRunCtx) auditFunction(fn *ssa.Function, closureSt *blockState, fvMap map[ssa.Value]ssa.Value, fallbackPkg string) {
	if fn == nil || len(fn.Blocks) == 0 {
		return
	}
	if c.gobra.isGobraFunc(fn) {
		c.stats.GobraSkippedFuncs++
		return
	}
	c.stats.Functions++
	env := analyzeFunction(fn, c.summaries, closureSt, fvMap)
	loc := siteLoc{fset: fn.Prog.Fset, fn: fn, pkg: c.closureKey(fn, fallbackPkg).pkg}
	for _, b := range fn.Blocks {
		inSt := env.blockIn[b]
		if inSt == nil || inSt.unreachable {
			continue
		}
		st := inSt.clone()
		for _, inst := range b.Instrs {
			loc.pos = inst.Pos()
			c.checkInstruction(loc, inst, st)
			st.transferInstr(inst, b)
		}
	}
}

func (c *auditRunCtx) checkInstruction(loc siteLoc, inst ssa.Instruction, st *blockState) {
	if c.checkMemOpInstruction(loc, inst, st) {
		return
	}
	if c.checkValueOpInstruction(loc, inst, st) {
		return
	}
	c.checkControlInstruction(loc, inst, st)
}

func (c *auditRunCtx) checkMemOpInstruction(loc siteLoc, inst ssa.Instruction, st *blockState) bool {
	switch x := inst.(type) {
	case *ssa.UnOp:
		c.checkUnOp(loc, x, st)
	case *ssa.Store:
		c.checkStore(loc, x, st)
	case *ssa.FieldAddr:
		c.checkFieldAddr(loc, x, st)
	case *ssa.MapUpdate:
		c.checkMapUpdate(loc, x, st)
	case *ssa.IndexAddr:
		c.checkIndexAddr(loc, x, st)
	case *ssa.Index:
		c.checkIndex(loc, x, st)
	case *ssa.Slice:
		c.checkSlice(loc, x, st)
	default:
		return false
	}
	return true
}

func (c *auditRunCtx) checkValueOpInstruction(loc siteLoc, inst ssa.Instruction, st *blockState) bool {
	switch x := inst.(type) {
	case *ssa.SliceToArrayPointer:
		c.checkSliceToArrayPtr(loc, x, st)
	case *ssa.TypeAssert:
		c.checkTypeAssert(loc, x, st)
	case *ssa.BinOp:
		c.checkBinOp(loc, x, st)
	case *ssa.MakeSlice:
		c.checkMakeSlice(loc, x, st)
	case *ssa.MakeChan:
		c.checkMakeChan(loc, x, st)
	default:
		return false
	}
	return true
}

func (c *auditRunCtx) checkControlInstruction(loc siteLoc, inst ssa.Instruction, st *blockState) {
	switch x := inst.(type) {
	case *ssa.Call:
		c.checkCallCommon(loc, &x.Call, st)
	case *ssa.Defer:
		c.checkCallCommon(loc, &x.Call, st)
	case *ssa.Go:
		c.checkCallCommon(loc, &x.Call, st)
	case *ssa.Panic:
		c.checkPanic(loc, x)
	case *ssa.MakeClosure:
		c.auditClosureAtSite(x, st, loc.pkg)
	default:
	}
}

func (c *auditRunCtx) auditClosureAtSite(mc *ssa.MakeClosure, st *blockState, fallbackPkg string) {
	anon, ok := mc.Fn.(*ssa.Function)
	if !ok || anon == nil || len(anon.Blocks) == 0 {
		return
	}
	key := c.closureKey(anon, fallbackPkg)
	if c.auditedAnons[key] {
		return
	}
	c.auditedAnons[key] = true
	fvMap := buildClosureFreeVarMap(anon, mc.Bindings)
	c.auditFunction(anon, st.clone(), fvMap, fallbackPkg)
}

func (c *auditRunCtx) checkSliceToArrayPtr(loc siteLoc, x *ssa.SliceToArrayPointer, st *blockState) {
	c.stats.SitesChecked++
	arrLen, ok := arrayPtrLen(x.Type())
	if !ok || arrLen == 0 {
		return
	}
	if !st.proveLenGeConst(x.X, arrLen) {
		c.addFinding(loc, "slice-to-array-ptr", fmt.Sprintf("cannot prove len(%s) >= %d", x.X.Name(), arrLen))
	}
}

func (c *auditRunCtx) checkTypeAssert(loc siteLoc, x *ssa.TypeAssert, st *blockState) {
	if x.CommaOk {
		return
	}
	c.stats.SitesChecked++
	if x.AssertedType != nil && st.typeAsserted[typeAssertKey{val: x.X, typ: x.AssertedType.String()}] {
		return
	}
	c.addFinding(loc, "type-assert", fmt.Sprintf("unchecked type assertion to %s without comma-ok", x.AssertedType))
}

func (c *auditRunCtx) checkBinOp(loc siteLoc, x *ssa.BinOp, st *blockState) {
	if (x.Op != token.QUO && x.Op != token.REM) || !isIntType(x.Type()) {
		return
	}
	c.stats.SitesChecked++
	dy := st.scalarDomain(x.Y)
	if dy.isZeroPossible() {
		c.addFinding(loc, "div-by-zero", fmt.Sprintf("cannot prove divisor %s != 0", x.Y.Name()))
		return
	}
	if isSignedIntType(x.Type()) {
		dx := st.scalarDomain(x.X)
		if dy.isNegOnePossible() && dx.isMinIntPossible(x.Type()) {
			c.addFinding(loc, "signed-div-overflow", fmt.Sprintf("cannot prove signed %s / -1 cannot overflow", x.X.Name()))
		}
	}
}

func (c *auditRunCtx) checkMakeSlice(loc siteLoc, x *ssa.MakeSlice, st *blockState) {
	c.stats.SitesChecked++
	if !st.proveGeZero(x.Len) {
		c.addFinding(loc, "make-slice", fmt.Sprintf("cannot prove make slice len %s >= 0", x.Len.Name()))
		return
	}
	if !st.proveGeZero(x.Cap) {
		c.addFinding(loc, "make-slice", fmt.Sprintf("cannot prove make slice cap %s >= 0", x.Cap.Name()))
		return
	}
	if !st.proveLe(x.Len, x.Cap) {
		c.addFinding(loc, "make-slice", fmt.Sprintf("cannot prove make slice len %s <= cap %s", x.Len.Name(), x.Cap.Name()))
	}
}

func (c *auditRunCtx) checkMakeChan(loc siteLoc, x *ssa.MakeChan, st *blockState) {
	c.stats.SitesChecked++
	if !st.proveGeZero(x.Size) {
		c.addFinding(loc, "make-chan", fmt.Sprintf("cannot prove make chan size %s >= 0", x.Size.Name()))
	}
}

func (c *auditRunCtx) checkUnOp(loc siteLoc, x *ssa.UnOp, st *blockState) {
	if x.Op != token.MUL {
		return
	}
	c.stats.SitesChecked++
	if !st.isNonNil(x.X) {
		c.addFinding(loc, "nil-deref", fmt.Sprintf("cannot prove pointer %s is non-nil before dereference", x.X.Name()))
	}
}

func (c *auditRunCtx) checkStore(loc siteLoc, x *ssa.Store, st *blockState) {
	c.stats.SitesChecked++
	if !st.isNonNil(x.Addr) {
		c.addFinding(loc, "nil-store", fmt.Sprintf("cannot prove store target %s is non-nil", x.Addr.Name()))
	}
}

func (c *auditRunCtx) checkFieldAddr(loc siteLoc, x *ssa.FieldAddr, st *blockState) {
	c.stats.SitesChecked++
	if !st.isNonNil(x.X) {
		c.addFinding(loc, "nil-field", fmt.Sprintf("cannot prove struct pointer %s is non-nil", x.X.Name()))
	}
}

func (c *auditRunCtx) checkMapUpdate(loc siteLoc, x *ssa.MapUpdate, st *blockState) {
	c.stats.SitesChecked++
	if !st.isNonNil(x.Map) {
		c.addFinding(loc, "nil-map", fmt.Sprintf("cannot prove map %s is non-nil before write", x.Map.Name()))
	}
}

func (c *auditRunCtx) checkIndexAddr(loc siteLoc, x *ssa.IndexAddr, st *blockState) {
	c.stats.SitesChecked++
	if _, isPtr := x.X.Type().Underlying().(*types.Pointer); isPtr && !st.isNonNil(x.X) {
		c.addFinding(loc, "nil-array-index", fmt.Sprintf("cannot prove array pointer %s is non-nil", x.X.Name()))
		return
	}
	if !st.proveGeZero(x.Index) || !st.proveIndexLtLen(x.Index, x.X) {
		c.addFinding(loc, "oob-index", fmt.Sprintf("cannot prove 0 <= %s < len(%s)", x.Index.Name(), x.X.Name()))
	}
}

func (c *auditRunCtx) checkIndex(loc siteLoc, x *ssa.Index, st *blockState) {
	c.stats.SitesChecked++
	if !st.proveGeZero(x.Index) || !st.proveIndexLtLen(x.Index, x.X) {
		c.addFinding(loc, "oob-index", fmt.Sprintf("cannot prove 0 <= %s < len(%s)", x.Index.Name(), x.X.Name()))
	}
}

func (c *auditRunCtx) checkSlice(loc siteLoc, x *ssa.Slice, st *blockState) {
	c.stats.SitesChecked++
	if _, isPtr := x.X.Type().Underlying().(*types.Pointer); isPtr && !st.isNonNil(x.X) {
		c.addFinding(loc, "nil-array-slice", fmt.Sprintf("cannot prove array pointer %s is non-nil", x.X.Name()))
		return
	}
	if !c.checkSliceLoHi(loc, x, st) {
		return
	}
	c.checkSliceMax(loc, x, st)
}

func (c *auditRunCtx) checkSliceLoHi(loc siteLoc, x *ssa.Slice, st *blockState) bool {
	if x.Low != nil && !st.proveGeZero(x.Low) {
		c.addFinding(loc, "oob-slice", fmt.Sprintf("cannot prove slice low %s >= 0", x.Low.Name()))
		return false
	}
	if x.High != nil {
		if x.Low != nil && !st.proveLe(x.Low, x.High) {
			c.addFinding(loc, "oob-slice", fmt.Sprintf("cannot prove slice low %s <= high %s", x.Low.Name(), x.High.Name()))
			return false
		}
		if !st.proveSliceHiLeBound(x.High, x.X, !isStringType(x.X.Type())) {
			c.addFinding(loc, "oob-slice", fmt.Sprintf("cannot prove slice high %s <= bound(%s)", x.High.Name(), x.X.Name()))
			return false
		}
		return true
	}
	if x.Low != nil && !st.proveSliceHiLeBound(x.Low, x.X, false) {
		c.addFinding(loc, "oob-slice", fmt.Sprintf("cannot prove slice low %s <= len(%s)", x.Low.Name(), x.X.Name()))
		return false
	}
	return true
}

func (c *auditRunCtx) checkSliceMax(loc siteLoc, x *ssa.Slice, st *blockState) {
	if x.Max == nil {
		return
	}
	if x.High != nil && !st.proveLe(x.High, x.Max) {
		c.addFinding(loc, "oob-slice", fmt.Sprintf("cannot prove slice high %s <= max %s", x.High.Name(), x.Max.Name()))
		return
	}
	if x.High == nil && !st.proveLenLeVal(x.X, x.Max) {
		c.addFinding(loc, "oob-slice", fmt.Sprintf("cannot prove len(%s) <= slice max %s", x.X.Name(), x.Max.Name()))
		return
	}
	if !st.proveSliceHiLeBound(x.Max, x.X, true) {
		c.addFinding(loc, "oob-slice", fmt.Sprintf("cannot prove slice max %s <= cap(%s)", x.Max.Name(), x.X.Name()))
	}
}

func (c *auditRunCtx) checkCallCommon(loc siteLoc, cc *ssa.CallCommon, st *blockState) {
	if cc.IsInvoke() {
		c.stats.SitesChecked++
		if !st.isNonNil(cc.Value) {
			c.addFinding(loc, "nil-iface-call", fmt.Sprintf("cannot prove interface receiver %s is non-nil before %s", cc.Value.Name(), cc.Method.Name()))
		}
		return
	}
	if _, isBuiltin := cc.Value.(*ssa.Builtin); isBuiltin {
		return
	}
	callee := cc.StaticCallee()
	if callee == nil {
		c.stats.SitesChecked++
		if !st.isNonNil(cc.Value) {
			c.addFinding(loc, "nil-func-call", fmt.Sprintf("cannot prove function value %s is non-nil", cc.Value.Name()))
		}
		return
	}
	if c.gobra.isGobraFunc(callee) {
		c.checkGobraBoundaryCall(loc, callee, cc.Args, st)
	}
}

func (c *auditRunCtx) checkGobraBoundaryCall(loc siteLoc, callee *ssa.Function, args []ssa.Value, st *blockState) {
	c.stats.GobraBoundaryCalls++
	c.stats.SitesChecked++
	ep, ok := c.gobra.lookupEntrypoint(callee)
	if !ok {
		c.addFinding(loc, "unrecorded-gobra-call", fmt.Sprintf("call to Gobra-verified %s is not declared in manifest.json entrypoints", ssaFuncSymbol(callee)))
		return
	}
	for _, pc := range ep.CallerPreconds {
		if msg := checkSinglePrecond(pc, args, st); msg != "" {
			c.addFinding(loc, "gobra-precond", fmt.Sprintf("call to %s violates %s: %s", ep.Symbol, pc.Kind, msg))
		}
	}
}

func checkSinglePrecond(pc gobraPrecond, args []ssa.Value, st *blockState) string {
	switch pc.Kind {
	case "non_nil":
		return checkPrecondNonNil(pc, args, st)
	case "len_eq":
		return checkPrecondLenEq(pc, args, st)
	case "len_ge":
		return checkPrecondLenGe(pc, args, st)
	case "len_le":
		return checkPrecondLenLe(pc, args, st)
	case "len_eq_param":
		return checkPrecondLenEqParam(pc, args, st)
	case "disjoint":
		return checkPrecondDisjoint(pc, args, st)
	case "scalar_range":
		return checkPrecondScalarRange(pc, args, st)
	case "scalar_enum":
		return checkPrecondScalarEnum(pc, args, st)
	default:
		return fmt.Sprintf("unsupported precondition kind %q", pc.Kind)
	}
}

func checkPrecondNonNil(pc gobraPrecond, args []ssa.Value, st *blockState) string {
	if pc.Param >= len(args) {
		return fmt.Sprintf("param %d out of range", pc.Param)
	}
	arg := args[pc.Param]
	if pc.Field == "" {
		if st.isNonNil(arg) {
			return ""
		}
		return fmt.Sprintf("param %d (%s) not proved non-nil", pc.Param, arg.Name())
	}
	if st.fieldNonNil[fieldKey{base: arg, field: pc.Field}] {
		return ""
	}
	return fmt.Sprintf("param %d field %q not proved non-nil", pc.Param, pc.Field)
}

func checkPrecondLenEq(pc gobraPrecond, args []ssa.Value, st *blockState) string {
	want, ok := pc.exactLen()
	if !ok || pc.Param >= len(args) {
		return fmt.Sprintf("invalid len_eq spec on param %d", pc.Param)
	}
	d := argOrFieldLenDomain(args[pc.Param], pc.Field, st)
	if got, exact := d.exact(); exact && got == want {
		return ""
	}
	return fmt.Sprintf("param %d not proved len == %d", pc.Param, want)
}

func checkPrecondLenGe(pc gobraPrecond, args []ssa.Value, st *blockState) string {
	want, ok := pc.minBound()
	if !ok || pc.Param >= len(args) {
		return fmt.Sprintf("invalid len_ge spec on param %d", pc.Param)
	}
	d := argOrFieldLenDomain(args[pc.Param], pc.Field, st)
	if d.hasMin && d.minVal >= want {
		return ""
	}
	return fmt.Sprintf("param %d not proved len >= %d", pc.Param, want)
}

func checkPrecondLenLe(pc gobraPrecond, args []ssa.Value, st *blockState) string {
	want, ok := pc.maxBound()
	if !ok || pc.Param >= len(args) {
		return fmt.Sprintf("invalid len_le spec on param %d", pc.Param)
	}
	d := argOrFieldLenDomain(args[pc.Param], pc.Field, st)
	if d.hasMax && d.maxVal <= want {
		return ""
	}
	return fmt.Sprintf("param %d not proved len <= %d", pc.Param, want)
}

func checkPrecondLenEqParam(pc gobraPrecond, args []ssa.Value, st *blockState) string {
	if pc.Param >= len(args) || pc.Other < 0 || pc.Other >= len(args) {
		return fmt.Sprintf("param indices %d/%d out of range", pc.Param, pc.Other)
	}
	if st.proveLenEqual(args[pc.Param], args[pc.Other]) {
		return ""
	}
	return fmt.Sprintf("cannot prove len(param %d) == len(param %d)", pc.Param, pc.Other)
}

func checkPrecondDisjoint(pc gobraPrecond, args []ssa.Value, st *blockState) string {
	if len(pc.Params) != 2 || pc.Params[0] >= len(args) || pc.Params[1] >= len(args) {
		return fmt.Sprintf("invalid disjoint params %v", pc.Params)
	}
	a, b := args[pc.Params[0]], args[pc.Params[1]]
	if st.areDisjoint(a, b) {
		return ""
	}
	return fmt.Sprintf("cannot prove params %d (%s) and %d (%s) are disjoint", pc.Params[0], a.Name(), pc.Params[1], b.Name())
}

func checkPrecondScalarRange(pc gobraPrecond, args []ssa.Value, st *blockState) string {
	if pc.Min == nil || pc.Max == nil || pc.Param >= len(args) {
		return fmt.Sprintf("invalid scalar_range spec on param %d", pc.Param)
	}
	d := argOrFieldScalarOrLen(args[pc.Param], pc.Field, st)
	if d.inRange(*pc.Min, *pc.Max) {
		return ""
	}
	return fmt.Sprintf("param %d field %q not proved in [%d, %d]", pc.Param, pc.Field, *pc.Min, *pc.Max)
}

func checkPrecondScalarEnum(pc gobraPrecond, args []ssa.Value, st *blockState) string {
	if len(pc.Values) == 0 || pc.Param >= len(args) {
		return fmt.Sprintf("invalid scalar_enum spec on param %d", pc.Param)
	}
	d := argOrFieldScalarOrLen(args[pc.Param], pc.Field, st)
	if d.inEnum(pc.Values) {
		return ""
	}
	return fmt.Sprintf("param %d field %q not proved in enum %v", pc.Param, pc.Field, pc.Values)
}

func argOrFieldLenDomain(arg ssa.Value, field string, st *blockState) intDomain {
	if field == "" {
		return st.sliceLenDomain(arg)
	}
	if d, ok := st.fieldLens[fieldKey{base: arg, field: field}]; ok {
		return d.meet(domainGe(0))
	}
	return domainGe(0)
}

func argOrFieldScalarOrLen(arg ssa.Value, field string, st *blockState) intDomain {
	if field != "" {
		if d, ok := st.fieldScalars[fieldKey{base: arg, field: field}]; ok {
			return d
		}
		if d, ok := st.fieldLens[fieldKey{base: arg, field: field}]; ok {
			return d.meet(domainGe(0))
		}
		return domainTop()
	}
	if isSliceOrString(arg.Type()) {
		return st.sliceLenDomain(arg)
	}
	return st.scalarDomain(arg)
}

func (c *auditRunCtx) checkPanic(loc siteLoc, x *ssa.Panic) {
	if !x.Pos().IsValid() {
		return
	}
	c.stats.SitesChecked++
	if c.isAllowedPanic(loc) {
		return
	}
	c.addFinding(loc, "panic", "reachable unallowed panic() call")
}

func (c *auditRunCtx) isAllowedPanic(loc siteLoc) bool {
	if loc.fn == nil || loc.fn.Pkg == nil || loc.fn.Pkg.Pkg == nil {
		return false
	}
	pkgPath := loc.fn.Pkg.Pkg.Path()
	if isDocumentedInternalMisusePkg(pkgPath) {
		return true
	}
	lp := c.pkgSyntax[pkgPath]
	if lp == nil {
		return false
	}
	return hasAllowedPanicAnnotation(loc, lp, pkgPath)
}

func isDocumentedInternalMisusePkg(pkgPath string) bool {
	return strings.HasSuffix(pkgPath, "/aead/aegis256") ||
		strings.HasSuffix(pkgPath, "/aead/aesgcmsiv") ||
		strings.HasSuffix(pkgPath, "/internal/keccak")
}
