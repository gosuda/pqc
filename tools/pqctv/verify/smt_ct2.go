package verify

import (
	"bytes"
	"fmt"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// EmitKernel2HypersafetySMT emits a genuine 2-copy self-composition QF_BV SMT-LIB2 obligation
// over fn's single-block branch-free SSA instructions. Both copies share identical public inputs
// while secret inputs vary independently; every observable side-channel term (memory indices,
// unsafe.Add offsets, shift counts, rotate counts, and division/remainder operands) is
// symbolically lifted in both copies and asserted to diverge in at least one observation.
// Unsatisfiability proves 2-hypersafety (constant-time trace equivalence) over all inputs.
func EmitKernel2HypersafetySMT(fn *ssa.Function, ks KernelSpec, tgt ArchTarget) (string, error) {
	target, err := strictForwardingCallee(fn)
	if err != nil {
		return "", fmt.Errorf("2-hypersafety %s: %w", ks.Name, err)
	}
	if len(target.Blocks) != 1 {
		return "", fmt.Errorf("2-hypersafety SMT requires single-block SSA for %s", ks.Name)
	}
	var buf bytes.Buffer
	fmt.Fprintf(&buf, "; 2-hypersafety self-composition VC for %s (%s/%s, W=%d, BE=%v)\n",
		ks.Name, tgt.GOARCH, tgt.Tags, tgt.WordBits, tgt.BigEndian)
	buf.WriteString("(set-logic QF_BV)\n")

	c1, c2, err := initCT2Copies(&buf, target, ks, tgt)
	if err != nil {
		return "", err
	}
	obs1, err := c1.lowerBlock(target.Blocks[0])
	if err != nil {
		return "", fmt.Errorf("2-hypersafety copy1 %s: %w", ks.Name, err)
	}
	obs2, err := c2.lowerBlock(target.Blocks[0])
	if err != nil {
		return "", fmt.Errorf("2-hypersafety copy2 %s: %w", ks.Name, err)
	}
	if len(obs1) != len(obs2) {
		return "", fmt.Errorf("2-hypersafety observation count mismatch (%d vs %d)", len(obs1), len(obs2))
	}
	writeCT2DefsAndAssert(&buf, c1, c2)
	return buf.String(), nil
}

type ct2Obs struct {
	expr string
	bits int64
}

type ct2Copy struct {
	prefix    string
	wordBits  int64
	exprs     map[ssa.Value]string
	widths    map[ssa.Value]int64
	ptrs      map[ssa.Value]smtArrayPtr
	state     map[string][]string
	elemBytes map[string]int64
	defs      []string
	obs       []ct2Obs
	nextID    int
}

func initCT2Copies(buf *bytes.Buffer, fn *ssa.Function, ks KernelSpec, tgt ArchTarget) (*ct2Copy, *ct2Copy, error) {
	c1 := newCT2Copy("s1", int64(tgt.WordBits))
	c2 := newCT2Copy("s2", int64(tgt.WordBits))
	preMap, err := validateAndParseAllPreconds(fn, ks, tgt.WordBits)
	if err != nil {
		return nil, nil, err
	}
	pubSet := make(map[string]bool, len(ks.PublicArgs))
	for _, pub := range ks.PublicArgs {
		pubSet[pub] = true
	}
	for _, p := range fn.Params {
		if err := declareCT2Param(buf, c1, c2, ct2ParamSpec{p: p, isPub: pubSet[p.Name()], iv: preMap[p]}); err != nil {
			return nil, nil, err
		}
	}
	return c1, c2, nil
}

func newCT2Copy(prefix string, wordBits int64) *ct2Copy {
	return &ct2Copy{
		prefix:    prefix,
		wordBits:  wordBits,
		exprs:     make(map[ssa.Value]string),
		widths:    make(map[ssa.Value]int64),
		ptrs:      make(map[ssa.Value]smtArrayPtr),
		state:     make(map[string][]string),
		elemBytes: make(map[string]int64),
	}
}

type ct2ParamSpec struct {
	p     *ssa.Parameter
	isPub bool
	iv    bigInterval
}

func declareCT2Param(buf *bytes.Buffer, c1, c2 *ct2Copy, sp ct2ParamSpec) error {
	if arr, ok := derefArray(sp.p.Type()); ok {
		return declareCT2ArrParamChecked(buf, c1, c2, ct2ArrParam{sp: sp, arr: arr})
	}
	if arr, ok := sp.p.Type().Underlying().(*types.Array); ok {
		return declareCT2ArrParamChecked(buf, c1, c2, ct2ArrParam{sp: sp, arr: arr})
	}
	bw := typeBitWidth(sp.p.Type())
	if bw == 0 {
		bw = c1.wordBits
	}
	n1, n2 := c1.prefix+"_"+sp.p.Name(), c2.prefix+"_"+sp.p.Name()
	fmt.Fprintf(buf, "(declare-const %s (_ BitVec %d))\n(declare-const %s (_ BitVec %d))\n", n1, bw, n2, bw)
	if sp.isPub {
		fmt.Fprintf(buf, "(assert (= %s %s))\n", n1, n2)
	}
	writePrefixedPrecond(buf, ct2Precond{name: n1, t: sp.p.Type(), bw: bw, iv: sp.iv})
	writePrefixedPrecond(buf, ct2Precond{name: n2, t: sp.p.Type(), bw: bw, iv: sp.iv})
	c1.exprs[sp.p], c1.widths[sp.p] = n1, bw
	c2.exprs[sp.p], c2.widths[sp.p] = n2, bw
	return nil
}

type ct2ArrParam struct {
	sp  ct2ParamSpec
	arr *types.Array
}

func declareCT2ArrParamChecked(buf *bytes.Buffer, c1, c2 *ct2Copy, ap ct2ArrParam) error {
	ew := typeBitWidth(ap.arr.Elem())
	if ew == 0 || ew%8 != 0 {
		return fmt.Errorf("unsupported array element %s in 2-hypersafety", ap.arr.Elem())
	}
	declareCT2ArrayParam(buf, c1, c2, ct2ArrDecl{sp: ap.sp, n: ap.arr.Len(), ew: ew})
	return nil
}

type ct2ArrDecl struct {
	sp ct2ParamSpec
	n  int64
	ew int64
}

func declareCT2ArrayParam(buf *bytes.Buffer, c1, c2 *ct2Copy, d ct2ArrDecl) {
	s1 := make([]string, d.n)
	s2 := make([]string, d.n)
	for i := range d.n {
		s1[i] = fmt.Sprintf("%s_%s_%d", c1.prefix, d.sp.p.Name(), i)
		s2[i] = fmt.Sprintf("%s_%s_%d", c2.prefix, d.sp.p.Name(), i)
		fmt.Fprintf(buf, "(declare-const %s (_ BitVec %d))\n(declare-const %s (_ BitVec %d))\n", s1[i], d.ew, s2[i], d.ew)
		if d.sp.isPub {
			fmt.Fprintf(buf, "(assert (= %s %s))\n", s1[i], s2[i])
		}
	}
	c1.state[d.sp.p.Name()], c1.ptrs[d.sp.p] = s1, smtArrayPtr{paramName: d.sp.p.Name()}
	c2.state[d.sp.p.Name()], c2.ptrs[d.sp.p] = s2, smtArrayPtr{paramName: d.sp.p.Name()}
	c1.elemBytes[d.sp.p.Name()] = d.ew / 8
	c2.elemBytes[d.sp.p.Name()] = d.ew / 8
}

type ct2Precond struct {
	name string
	t    types.Type
	bw   int64
	iv   bigInterval
}

func writePrefixedPrecond(buf *bytes.Buffer, p ct2Precond) {
	if p.iv.lo == nil || p.iv.hi == nil {
		return
	}
	if isSignedBasic(p.t) {
		fmt.Fprintf(buf, "(assert (bvsle %s %s))\n(assert (bvsle %s %s))\n",
			formatBVConstBig(p.iv.lo, p.bw), p.name, p.name, formatBVConstBig(p.iv.hi, p.bw))
		return
	}
	fmt.Fprintf(buf, "(assert (bvule %s %s))\n(assert (bvule %s %s))\n",
		formatBVConstBig(p.iv.lo, p.bw), p.name, p.name, formatBVConstBig(p.iv.hi, p.bw))
}

func (c *ct2Copy) bind(v ssa.Value, bw int64, rhs string) {
	name := fmt.Sprintf("%s_v%d", c.prefix, c.nextID)
	c.nextID++
	c.defs = append(c.defs, fmt.Sprintf("(define-fun %s () (_ BitVec %d) %s)", name, bw, rhs))
	c.exprs[v] = name
	c.widths[v] = bw
}

func (c *ct2Copy) valOf(v ssa.Value) (string, int64, error) {
	if e, ok := c.exprs[v]; ok {
		return e, c.widths[v], nil
	}
	bw := typeBitWidth(v.Type())
	if bw == 0 {
		bw = c.wordBits
	}
	if val, ok := constBigInt(v); ok {
		return formatBVConstBig(val, bw), bw, nil
	}
	return "", 0, fmt.Errorf("unbound SSA value %s in 2-hypersafety copy %s", v.Name(), c.prefix)
}

func (c *ct2Copy) lowerBlock(blk *ssa.BasicBlock) ([]ct2Obs, error) {
	for _, instr := range blk.Instrs {
		if err := c.lowerInstr(instr); err != nil {
			return nil, err
		}
	}
	return c.obs, nil
}

func (c *ct2Copy) lowerInstr(instr ssa.Instruction) error {
	if handled, err := c.lowerMemOrCtrl(instr); handled {
		return err
	}
	return c.lowerExprOrCall(instr)
}

func (c *ct2Copy) lowerMemOrCtrl(instr ssa.Instruction) (bool, error) {
	switch ins := instr.(type) {
	case *ssa.Alloc:
		return true, c.lowerAlloc(ins)
	case *ssa.IndexAddr:
		return true, c.lowerIndexAddr(ins)
	case *ssa.Index:
		return true, c.lowerIndex(ins)
	case *ssa.Store:
		return true, c.lowerStore(ins)
	case *ssa.Return, *ssa.Jump, *ssa.DebugRef:
		return true, nil
	default:
		return false, nil
	}
}

func (c *ct2Copy) lowerAlloc(ins *ssa.Alloc) error {
	name := fmt.Sprintf("%s_loc%d", c.prefix, c.nextID)
	c.nextID++
	if arr, ok := derefArray(ins.Type()); ok {
		ew := typeBitWidth(arr.Elem())
		if ew == 0 || ew%8 != 0 {
			return fmt.Errorf("unsupported Alloc array element %s in 2-hypersafety", arr.Elem())
		}
		slots := make([]string, arr.Len())
		zero := fmt.Sprintf("(_ bv0 %d)", ew)
		for i := range slots {
			slots[i] = zero
		}
		c.state[name] = slots
		c.ptrs[ins] = smtArrayPtr{paramName: name}
		c.elemBytes[name] = ew / 8
		return nil
	}
	ptr, ok := ins.Type().Underlying().(*types.Pointer)
	if !ok {
		return fmt.Errorf("unsupported Alloc type %s in 2-hypersafety", ins.Type())
	}
	bw := typeBitWidth(ptr.Elem())
	if bw == 0 || bw%8 != 0 {
		return fmt.Errorf("unsupported Alloc element %s in 2-hypersafety", ptr.Elem())
	}
	c.state[name] = []string{fmt.Sprintf("(_ bv0 %d)", bw)}
	c.ptrs[ins] = smtArrayPtr{paramName: name}
	c.elemBytes[name] = bw / 8
	return nil
}

func (c *ct2Copy) lowerIndexAddr(ins *ssa.IndexAddr) error {
	idxExpr, idxW, err := c.valOf(ins.Index)
	if err != nil {
		return err
	}
	c.obs = append(c.obs, ct2Obs{expr: idxExpr, bits: idxW})
	loc, ok := c.ptrs[ins.X]
	if !ok {
		return fmt.Errorf("untracked IndexAddr base %s", ins.X.Name())
	}
	if idxC, ok := constInt64(ins.Index); ok {
		c.ptrs[ins] = smtArrayPtr{paramName: loc.paramName, idx: loc.idx + int(idxC)}
		return nil
	}
	return fmt.Errorf("non-constant IndexAddr %s[%s] in 2-hypersafety SMT", loc.paramName, ins.Index.Name())
}

func (c *ct2Copy) lowerIndex(ins *ssa.Index) error {
	idxExpr, idxW, err := c.valOf(ins.Index)
	if err != nil {
		return err
	}
	c.obs = append(c.obs, ct2Obs{expr: idxExpr, bits: idxW})
	loc, ok := c.ptrs[ins.X]
	if !ok {
		return fmt.Errorf("untracked Index base %s in 2-hypersafety SMT", ins.X.Name())
	}
	slots := c.state[loc.paramName]
	if len(slots) == 0 {
		return fmt.Errorf("empty array state %s in 2-hypersafety SMT", loc.paramName)
	}
	bw := typeBitWidth(ins.Type())
	if bw == 0 {
		bw = c.wordBits
	}
	if idxC, ok := constInt64(ins.Index); ok {
		pos := loc.idx + int(idxC)
		if pos < 0 || pos >= len(slots) {
			return fmt.Errorf("OOB Index %s[%d] in 2-hypersafety SMT", loc.paramName, pos)
		}
		c.exprs[ins] = slots[pos]
		c.widths[ins] = bw
		return nil
	}
	// Symbolic index read: build exact ITE chain across all slots of the array.
	res := slots[len(slots)-1]
	for i := len(slots) - 2; i >= 0; i-- {
		res = fmt.Sprintf("(ite (= %s (_ bv%d %d)) %s %s)", idxExpr, i, idxW, slots[i], res)
	}
	c.bind(ins, bw, res)
	return nil
}

func (c *ct2Copy) lowerStore(ins *ssa.Store) error {
	loc, ok := c.ptrs[ins.Addr]
	if !ok {
		return fmt.Errorf("untracked Store addr %s", ins.Addr.Name())
	}
	if _, isArr := ins.Val.Type().Underlying().(*types.Array); isArr {
		srcLoc, ok := c.ptrs[ins.Val]
		if !ok {
			return fmt.Errorf("untracked whole-array Store value %s", ins.Val.Name())
		}
		srcSlots := c.state[srcLoc.paramName]
		dstSlots := c.state[loc.paramName]
		if len(srcSlots) != len(dstSlots) {
			return fmt.Errorf("array Store length mismatch (%d vs %d)", len(srcSlots), len(dstSlots))
		}
		copy(dstSlots, srcSlots)
		return nil
	}
	val, _, err := c.valOf(ins.Val)
	if err != nil {
		return err
	}
	slots := c.state[loc.paramName]
	if loc.idx < 0 || loc.idx >= len(slots) {
		return fmt.Errorf("OOB Store %s[%d]", loc.paramName, loc.idx)
	}
	slots[loc.idx] = val
	return nil
}

func (c *ct2Copy) lowerExprOrCall(instr ssa.Instruction) error {
	switch ins := instr.(type) {
	case *ssa.Convert:
		return c.lowerConvert(ins)
	case *ssa.BinOp:
		return c.lowerBinOp(ins)
	case *ssa.UnOp:
		return c.lowerUnOp(ins)
	case *ssa.Call:
		return c.lowerCall(ins)
	case *ssa.Extract:
		return c.lowerExtract(ins)
	default:
		return fmt.Errorf("unsupported 2-hypersafety SSA instruction %T", instr)
	}
}

func (c *ct2Copy) lowerConvert(ins *ssa.Convert) error {
	if loc, ok := c.ptrs[ins.X]; ok {
		c.ptrs[ins] = loc
		return nil
	}
	src, srcW, err := c.valOf(ins.X)
	if err != nil {
		return err
	}
	dstW := typeBitWidth(ins.Type())
	if dstW == 0 {
		dstW = c.wordBits
	}
	expr := castBVWidth(src, srcW, dstW, isSignedBasic(ins.X.Type()))
	c.bind(ins, dstW, expr)
	return nil
}

func (c *ct2Copy) lowerBinOp(ins *ssa.BinOp) error {
	lx, lw, err := c.valOf(ins.X)
	if err != nil {
		return err
	}
	ly, rw, err := c.valOf(ins.Y)
	if err != nil {
		return err
	}
	if ins.Op == token.SHL || ins.Op == token.SHR {
		c.obs = append(c.obs, ct2Obs{expr: ly, bits: rw})
		ly = castBVWidth(ly, rw, lw, false)
	}
	if ins.Op == token.QUO || ins.Op == token.REM {
		c.obs = append(c.obs, ct2Obs{expr: lx, bits: lw}, ct2Obs{expr: ly, bits: rw})
		op := smtDivRemOpName(ins.Op, isSignedBasic(ins.Type()))
		c.bind(ins, lw, fmt.Sprintf("(%s %s %s)", op, lx, ly))
		return nil
	}
	op, err := smtBinOpName(ins.Op, isSignedBasic(ins.Type()))
	if err != nil {
		return err
	}
	c.bind(ins, lw, fmt.Sprintf("(%s %s %s)", op, lx, ly))
	return nil
}

func smtDivRemOpName(op token.Token, signed bool) string {
	if op == token.QUO {
		if signed {
			return "bvsdiv"
		}
		return "bvudiv"
	}
	if signed {
		return "bvsrem"
	}
	return "bvurem"
}

func (c *ct2Copy) lowerUnOp(ins *ssa.UnOp) error {
	if ins.Op == token.MUL {
		loc, ok := c.ptrs[ins.X]
		if !ok {
			return fmt.Errorf("untracked deref %s", ins.X.Name())
		}
		if _, isArr := ins.Type().Underlying().(*types.Array); isArr {
			// Value-copy whole-array dereference into a fresh snapshot so later stores
			// through the pointer cannot mutate this loaded array value.
			snap := fmt.Sprintf("%s_snap%d", c.prefix, c.nextID)
			c.nextID++
			c.state[snap] = slices.Clone(c.state[loc.paramName])
			c.elemBytes[snap] = c.elemBytes[loc.paramName]
			c.ptrs[ins] = smtArrayPtr{paramName: snap}
			return nil
		}
		slots := c.state[loc.paramName]
		if loc.idx < 0 || loc.idx >= len(slots) {
			return fmt.Errorf("OOB deref %s[%d]", loc.paramName, loc.idx)
		}
		c.exprs[ins] = slots[loc.idx]
		c.widths[ins] = typeBitWidth(ins.Type())
		return nil
	}
	v, bw, err := c.valOf(ins.X)
	if err != nil {
		return err
	}
	if ins.Op == token.XOR {
		c.bind(ins, bw, fmt.Sprintf("(bvnot %s)", v))
		return nil
	}
	if ins.Op == token.SUB {
		c.bind(ins, bw, fmt.Sprintf("(bvneg %s)", v))
		return nil
	}
	return fmt.Errorf("unsupported 2-hypersafety unop %s", ins.Op)
}

func (c *ct2Copy) lowerCall(ins *ssa.Call) error {
	if b, ok := ins.Call.Value.(*ssa.Builtin); ok && b.Name() == "Add" {
		return c.lowerUnsafeAddCall(ins)
	}
	if fn, ok := ins.Call.Value.(*ssa.Function); ok {
		if isMathBitsFunc(fn, "RotateLeft64") {
			return c.lowerRotl64Call(ins)
		}
		if isMathBitsFunc(fn, "Mul64") {
			return c.lowerMul64Call(ins)
		}
	}
	return fmt.Errorf("unsupported call in 2-hypersafety SMT: %v", ins.Call.Value)
}

func (c *ct2Copy) lowerMul64Call(ins *ssa.Call) error {
	if len(ins.Call.Args) != 2 || !isUint64Type(ins.Call.Args[0].Type()) || !isUint64Type(ins.Call.Args[1].Type()) {
		return fmt.Errorf("invalid math/bits.Mul64 call in 2-hypersafety SMT")
	}
	ax, _, err := c.valOf(ins.Call.Args[0])
	if err != nil {
		return err
	}
	ay, _, err := c.valOf(ins.Call.Args[1])
	if err != nil {
		return err
	}
	c.bind(ins, 128, fmt.Sprintf("(bvmul ((_ zero_extend 64) %s) ((_ zero_extend 64) %s))", ax, ay))
	return nil
}

func (c *ct2Copy) lowerExtract(ins *ssa.Extract) error {
	if !isMathBitsMul64Call(ins.Tuple) {
		return fmt.Errorf("unsupported 2-hypersafety extract from %T", ins.Tuple)
	}
	tup, tupW, err := c.valOf(ins.Tuple)
	if err != nil {
		return err
	}
	if tupW != 128 {
		return fmt.Errorf("unexpected Mul64 tuple width %d in 2-hypersafety SMT", tupW)
	}
	switch ins.Index {
	case 0:
		c.bind(ins, 64, fmt.Sprintf("((_ extract 127 64) %s)", tup))
		return nil
	case 1:
		c.bind(ins, 64, fmt.Sprintf("((_ extract 63 0) %s)", tup))
		return nil
	default:
		return fmt.Errorf("invalid Mul64 extract index %d in 2-hypersafety SMT", ins.Index)
	}
}

func (c *ct2Copy) lowerUnsafeAddCall(ins *ssa.Call) error {
	if len(ins.Call.Args) != 2 {
		return fmt.Errorf("invalid unsafe.Add arity in 2-hypersafety SMT")
	}
	offExpr, offW, err := c.valOf(ins.Call.Args[1])
	if err != nil {
		return err
	}
	c.obs = append(c.obs, ct2Obs{expr: offExpr, bits: offW})
	loc, ok := c.ptrs[ins.Call.Args[0]]
	if !ok {
		return fmt.Errorf("untracked unsafe.Add base %s in 2-hypersafety SMT", ins.Call.Args[0].Name())
	}
	stride := c.elemBytes[loc.paramName]
	if stride <= 0 {
		return fmt.Errorf("unknown element stride for %s in 2-hypersafety SMT", loc.paramName)
	}
	if d, ok := constInt64(ins.Call.Args[1]); ok {
		if d%stride != 0 {
			return fmt.Errorf("misaligned unsafe.Add offset %d for stride %d on %s", d, stride, loc.paramName)
		}
		c.ptrs[ins] = smtArrayPtr{paramName: loc.paramName, idx: loc.idx + int(d/stride)}
		return nil
	}
	return fmt.Errorf("non-constant unsafe.Add offset %s on %s in 2-hypersafety SMT", ins.Call.Args[1].Name(), loc.paramName)
}

func (c *ct2Copy) lowerRotl64Call(ins *ssa.Call) error {
	arg, _, err := c.valOf(ins.Call.Args[0])
	if err != nil {
		return err
	}
	rotExpr, rotW, err := c.valOf(ins.Call.Args[1])
	if err != nil {
		return err
	}
	c.obs = append(c.obs, ct2Obs{expr: rotExpr, bits: rotW})
	rot64 := castBVWidth(rotExpr, rotW, 64, false)
	c.bind(ins, 64, fmt.Sprintf("(bvor (bvshl %s (bvand %s (_ bv63 64))) (bvlshr %s (bvand (bvsub (_ bv64 64) %s) (_ bv63 64))))", arg, rot64, arg, rot64))
	return nil
}

func castBVWidth(expr string, srcW, dstW int64, signed bool) string {
	if dstW < srcW {
		return fmt.Sprintf("((_ extract %d 0) %s)", dstW-1, expr)
	}
	if dstW > srcW {
		if signed {
			return fmt.Sprintf("((_ sign_extend %d) %s)", dstW-srcW, expr)
		}
		return fmt.Sprintf("((_ zero_extend %d) %s)", dstW-srcW, expr)
	}
	return expr
}

func writeCT2DefsAndAssert(buf *bytes.Buffer, c1, c2 *ct2Copy) {
	for _, d := range c1.defs {
		buf.WriteString(d)
		buf.WriteByte('\n')
	}
	for _, d := range c2.defs {
		buf.WriteString(d)
		buf.WriteByte('\n')
	}
	if len(c1.obs) == 0 {
		buf.WriteString("; 0 observable memory/shift/div events in lifted single-block SSA\n(assert false)\n(check-sat)\n")
		return
	}
	diffs := make([]string, len(c1.obs))
	for i := range c1.obs {
		diffs[i] = fmt.Sprintf("(not (= %s %s))", c1.obs[i].expr, c2.obs[i].expr)
	}
	if len(diffs) == 1 {
		fmt.Fprintf(buf, "(assert %s)\n(check-sat)\n", diffs[0])
		return
	}
	fmt.Fprintf(buf, "(assert (or %s))\n(check-sat)\n", strings.Join(diffs, " "))
}

func isMathBitsMul64Call(v ssa.Value) bool {
	call, ok := v.(*ssa.Call)
	if !ok {
		return false
	}
	fn, ok := call.Call.Value.(*ssa.Function)
	return ok && isMathBitsFunc(fn, "Mul64")
}

func lowerCallSMT(ins *ssa.Call, exprs map[ssa.Value]string) (string, error) {
	fn, ok := ins.Call.Value.(*ssa.Function)
	if !ok || !isMathBitsFunc(fn, "Mul64") || len(ins.Call.Args) != 2 {
		return "", fmt.Errorf("unsupported scalar SMT call %v", ins.Call.Value)
	}
	if !isUint64Type(ins.Call.Args[0].Type()) || !isUint64Type(ins.Call.Args[1].Type()) {
		return "", fmt.Errorf("math/bits.Mul64 requires uint64 args in scalar SMT")
	}
	ax, err := smtValueExpr(ins.Call.Args[0], exprs)
	if err != nil {
		return "", err
	}
	ay, err := smtValueExpr(ins.Call.Args[1], exprs)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("(bvmul ((_ zero_extend 64) %s) ((_ zero_extend 64) %s))", ax, ay), nil
}

func lowerExtractSMT(ins *ssa.Extract, exprs map[ssa.Value]string) (string, error) {
	if !isMathBitsMul64Call(ins.Tuple) {
		return "", fmt.Errorf("unsupported scalar SMT extract from %T", ins.Tuple)
	}
	tup, ok := exprs[ins.Tuple]
	if !ok {
		return "", fmt.Errorf("unbound Mul64 tuple %s in scalar SMT", ins.Tuple.Name())
	}
	switch ins.Index {
	case 0:
		return fmt.Sprintf("((_ extract 127 64) %s)", tup), nil
	case 1:
		return fmt.Sprintf("((_ extract 63 0) %s)", tup), nil
	default:
		return "", fmt.Errorf("invalid Mul64 extract index %d in scalar SMT", ins.Index)
	}
}

func readSpecSMT(repoRoot string, m Manifest) ([]byte, error) {
	if m.SpecSMT == "" {
		return nil, nil
	}
	p := filepath.Join(repoRoot, m.SpecSMT)
	raw, err := os.ReadFile(p) //nolint:gosec // manifest-declared repo spec path
	if err != nil {
		return nil, fmt.Errorf("read spec smt: %w", err)
	}
	return raw, nil
}
