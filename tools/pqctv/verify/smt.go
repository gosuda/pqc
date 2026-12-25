package verify

import (
	"bytes"
	"context"
	"fmt"
	"go/token"
	"go/types"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// EmitKernelSMT lowers both scalar and fixed-array Go SSA kernels into QF_BV / QF_ABV SMT-LIB2
// unsatisfiability equivalence queries against ks.SMTSpec.
func EmitKernelSMT(fn *ssa.Function, ks KernelSpec, specSMTRaw []byte) (string, error) {
	if len(fn.Blocks) != 1 || ks.SMTSpec == "" {
		return "", fmt.Errorf("kernel %s unsupported for SMT emission", ks.Name)
	}
	if allParamsScalar(fn) {
		return emitScalarKernelSMT(fn, ks, specSMTRaw)
	}
	return emitArrayKernelSMT(fn, ks, specSMTRaw)
}

func allParamsScalar(fn *ssa.Function) bool {
	for _, p := range fn.Params {
		if typeBitWidth(p.Type()) == 0 {
			return false
		}
	}
	return true
}

func emitScalarKernelSMT(fn *ssa.Function, ks KernelSpec, specSMTRaw []byte) (string, error) {
	exprs := make(map[ssa.Value]string)
	var params, argNames []string
	for _, p := range fn.Params {
		bw := typeBitWidth(p.Type())
		pName := "p_" + p.Name()
		exprs[p] = pName
		params = append(params, fmt.Sprintf("(%s (_ BitVec %d))", pName, bw))
		argNames = append(argNames, pName)
	}
	retExpr, retBits, err := lowerSingleBlockToSMT(fn.Blocks[0], exprs)
	if err != nil {
		return "", err
	}
	preconds, err := validateAndParseAllPreconds(fn, ks, 64)
	if err != nil {
		return "", err
	}
	var buf bytes.Buffer
	buf.WriteString("(set-logic QF_BV)\n")
	buf.Write(specSMTRaw)
	fmt.Fprintf(&buf, "\n(define-fun go_%s (%s) (_ BitVec %d)\n  %s)\n",
		ks.Name, strings.Join(params, " "), retBits, retExpr)
	for _, p := range fn.Params {
		bw := typeBitWidth(p.Type())
		fmt.Fprintf(&buf, "(declare-const p_%s (_ BitVec %d))\n", p.Name(), bw)
		writePrecondAssertions(&buf, p, preconds[p])
	}
	argsStr := strings.Join(argNames, " ")
	fmt.Fprintf(&buf, "(assert (not (= (go_%s %s) (%s %s))))\n(check-sat)\n",
		ks.Name, argsStr, ks.SMTSpec, argsStr)
	return buf.String(), nil
}

func emitArrayKernelSMT(fn *ssa.Function, ks KernelSpec, specSMTRaw []byte) (string, error) {
	target := unwrapDelegate(fn)
	if len(target.Blocks) != 1 {
		return "", fmt.Errorf("array kernel %s requires single-block SSA", ks.Name)
	}
	env, err := lowerU64ArrayKernelToSMT(target)
	if err != nil {
		return "", err
	}
	var buf bytes.Buffer
	buf.WriteString("(set-logic QF_BV)\n")
	buf.Write(specSMTRaw)
	buf.WriteByte('\n')
	if ks.Name == "GF2XorBlock8PureGo" || ks.Name == "GF2XorBlock8" {
		if err := writeGF2SMTCheck(&buf, ks.SMTSpec, env); err != nil {
			return "", err
		}
		return buf.String(), nil
	}
	if ks.Name == "KeccakF1600Round" {
		if err := writeKeccakSMTCheck(&buf, ks.SMTSpec, env); err != nil {
			return "", err
		}
		return buf.String(), nil
	}
	return "", fmt.Errorf("no array SMT obligation defined for %s", ks.Name)
}

func writeGF2SMTCheck(buf *bytes.Buffer, smtSpec string, env *smtArrayEnv) error {
	dstLanes := env.state["dst"]
	if len(dstLanes) != 8 || len(env.state["src"]) != 8 {
		return fmt.Errorf("GF2 array SMT requires 8-lane dst and src parameters")
	}
	for i := range 8 {
		fmt.Fprintf(buf, "(declare-const dst_%d (_ BitVec 64))\n(declare-const src_%d (_ BitVec 64))\n", i, i)
	}
	for _, def := range env.defs {
		buf.WriteString(def)
		buf.WriteByte('\n')
	}
	var diffs []string
	for i, expr := range dstLanes {
		diffs = append(diffs, fmt.Sprintf("(not (= %s (%s dst_%d src_%d)))", expr, smtSpec, i, i))
	}
	fmt.Fprintf(buf, "(assert (or %s))\n(check-sat)\n", strings.Join(diffs, " "))
	return nil
}

func writeKeccakSMTCheck(buf *bytes.Buffer, smtSpec string, env *smtArrayEnv) error {
	aLanes := env.state["a"]
	if len(aLanes) != 25 {
		return fmt.Errorf("Keccak array SMT requires 25-lane state parameter a")
	}
	for i := range 25 {
		fmt.Fprintf(buf, "(declare-const a_%d (_ BitVec 64))\n", i)
	}
	buf.WriteString("(declare-const p_rc (_ BitVec 64))\n")
	for _, def := range env.defs {
		buf.WriteString(def)
		buf.WriteByte('\n')
	}
	var args []string
	for i := range 25 {
		args = append(args, fmt.Sprintf("a_%d", i))
	}
	args = append(args, "p_rc")
	args = append(args, aLanes...)
	fmt.Fprintf(buf, "(assert (not (%s %s)))\n(check-sat)\n", smtSpec, strings.Join(args, " "))
	return nil
}

type smtArrayPtr struct {
	paramName string
	idx       int
}

type smtArrayEnv struct {
	ptrs   map[ssa.Value]smtArrayPtr
	state  map[string][]string
	exprs  map[ssa.Value]string
	defs   []string
	nextID int
}

func lowerU64ArrayKernelToSMT(fn *ssa.Function) (*smtArrayEnv, error) {
	env := &smtArrayEnv{
		ptrs:  make(map[ssa.Value]smtArrayPtr),
		state: make(map[string][]string),
		exprs: make(map[ssa.Value]string),
	}
	for _, p := range fn.Params {
		if arr, ok := derefArray(p.Type()); ok {
			if !isUint64Type(arr.Elem()) {
				return nil, fmt.Errorf("array SMT parameter %s requires uint64 elements", p.Name())
			}
			env.ptrs[p] = smtArrayPtr{paramName: p.Name(), idx: 0}
			slots := make([]string, arr.Len())
			for i := range slots {
				slots[i] = fmt.Sprintf("%s_%d", p.Name(), i)
			}
			env.state[p.Name()] = slots
			continue
		}
		if !isUint64Type(p.Type()) {
			return nil, fmt.Errorf("array SMT scalar parameter %s must be uint64", p.Name())
		}
		env.exprs[p] = "p_" + p.Name()
	}
	for _, instr := range fn.Blocks[0].Instrs {
		if err := env.lowerInstr(instr); err != nil {
			return nil, err
		}
	}
	return env, nil
}

func (e *smtArrayEnv) bindExpr(v ssa.Value, rhs string) {
	name := fmt.Sprintf("go_v%d", e.nextID)
	e.nextID++
	e.defs = append(e.defs, fmt.Sprintf("(define-fun %s () (_ BitVec 64) %s)", name, rhs))
	e.exprs[v] = name
}

func (e *smtArrayEnv) ptrOf(v ssa.Value) (smtArrayPtr, []string, error) {
	loc, ok := e.ptrs[v]
	if !ok {
		return smtArrayPtr{}, nil, fmt.Errorf("untracked pointer %s in array SMT", v.Name())
	}
	slots, ok := e.state[loc.paramName]
	if !ok {
		return smtArrayPtr{}, nil, fmt.Errorf("unknown array root %q in array SMT", loc.paramName)
	}
	if loc.idx < 0 || loc.idx >= len(slots) {
		return smtArrayPtr{}, nil, fmt.Errorf("out-of-bounds array SMT pointer %s[%d]", loc.paramName, loc.idx)
	}
	return loc, slots, nil
}

func isUint64Type(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Kind() == types.Uint64
}

func isAllowedArrayPtrType(t types.Type) bool {
	if b, ok := t.Underlying().(*types.Basic); ok && b.Kind() == types.UnsafePointer {
		return true
	}
	if ptr, ok := t.Underlying().(*types.Pointer); ok {
		return isUint64Type(ptr.Elem())
	}
	return false
}

func (e *smtArrayEnv) valOf(v ssa.Value) (string, error) {
	if expr, ok := e.exprs[v]; ok {
		return expr, nil
	}
	if c, ok := constBigInt(v); ok && isUint64Type(v.Type()) {
		return formatBVConstBig(c, 64), nil
	}
	return "", fmt.Errorf("undeclared u64 value %s in array SMT", v.Name())
}

func (e *smtArrayEnv) lowerInstr(instr ssa.Instruction) error {
	if handled, err := e.lowerMemInstr(instr); handled {
		return err
	}
	return e.lowerOpInstr(instr)
}

func (e *smtArrayEnv) lowerMemInstr(instr ssa.Instruction) (bool, error) {
	switch ins := instr.(type) {
	case *ssa.IndexAddr:
		return true, e.lowerIndexAddr(ins)
	case *ssa.Convert:
		return true, e.lowerArrayConvert(ins)
	case *ssa.Store:
		return true, e.lowerArrayStore(ins)
	case *ssa.Return, *ssa.DebugRef:
		return true, nil
	default:
		return false, nil
	}
}

func (e *smtArrayEnv) lowerIndexAddr(ins *ssa.IndexAddr) error {
	c, ok := constInt64(ins.Index)
	if !ok {
		return fmt.Errorf("non-constant IndexAddr in array SMT")
	}
	loc, slots, err := e.ptrOf(ins.X)
	if err != nil {
		return err
	}
	nextIdx := loc.idx + int(c)
	if nextIdx < 0 || nextIdx >= len(slots) {
		return fmt.Errorf("IndexAddr out of bounds %s[%d] in array SMT", loc.paramName, nextIdx)
	}
	e.ptrs[ins] = smtArrayPtr{paramName: loc.paramName, idx: nextIdx}
	return nil
}

func (e *smtArrayEnv) lowerArrayConvert(ins *ssa.Convert) error {
	if loc, _, err := e.ptrOf(ins.X); err == nil {
		if !isAllowedArrayPtrType(ins.Type()) {
			return fmt.Errorf("disallowed pointer conversion to %s in array SMT", ins.Type())
		}
		e.ptrs[ins] = loc
		return nil
	}
	if !isUint64Type(ins.X.Type()) || !isUint64Type(ins.Type()) {
		return fmt.Errorf("disallowed scalar conversion %s -> %s in array SMT", ins.X.Type(), ins.Type())
	}
	v, err := e.valOf(ins.X)
	if err != nil {
		return err
	}
	e.exprs[ins] = v
	return nil
}

func (e *smtArrayEnv) lowerArrayStore(ins *ssa.Store) error {
	if !isUint64Type(ins.Val.Type()) {
		return fmt.Errorf("array SMT store requires uint64 value, got %s", ins.Val.Type())
	}
	loc, slots, err := e.ptrOf(ins.Addr)
	if err != nil {
		return err
	}
	val, err := e.valOf(ins.Val)
	if err != nil {
		return err
	}
	slots[loc.idx] = val
	return nil
}

func (e *smtArrayEnv) lowerOpInstr(instr ssa.Instruction) error {
	switch ins := instr.(type) {
	case *ssa.Call:
		return e.lowerCall(ins)
	case *ssa.UnOp:
		return e.lowerUnOp(ins)
	case *ssa.BinOp:
		return e.lowerArrayBinOp(ins)
	default:
		return fmt.Errorf("unsupported array SMT instruction %T", instr)
	}
}

func (e *smtArrayEnv) lowerArrayBinOp(ins *ssa.BinOp) error {
	if !isUint64Type(ins.Type()) {
		return fmt.Errorf("array SMT binop requires uint64 result, got %s", ins.Type())
	}
	lx, err := e.valOf(ins.X)
	if err != nil {
		return err
	}
	ly, err := e.valOf(ins.Y)
	if err != nil {
		return err
	}
	op, err := smtBinOpName(ins.Op, false)
	if err != nil {
		return err
	}
	e.bindExpr(ins, fmt.Sprintf("(%s %s %s)", op, lx, ly))
	return nil
}

func (e *smtArrayEnv) lowerCall(ins *ssa.Call) error {
	if b, ok := ins.Call.Value.(*ssa.Builtin); ok && b.Name() == "Add" {
		return e.lowerUnsafeAddCall(ins)
	}
	if fn, ok := ins.Call.Value.(*ssa.Function); ok && fn.Name() == "RotateLeft64" &&
		fn.Pkg != nil && fn.Pkg.Pkg != nil && fn.Pkg.Pkg.Path() == "math/bits" {
		return e.lowerRotl64Call(ins)
	}
	return fmt.Errorf("unsupported call in array SMT: %v", ins.Call.Value)
}

func (e *smtArrayEnv) lowerUnsafeAddCall(ins *ssa.Call) error {
	if len(ins.Call.Args) != 2 {
		return fmt.Errorf("invalid unsafe.Add arity in array SMT")
	}
	d, ok := constInt64(ins.Call.Args[1])
	if !ok || d%8 != 0 {
		return fmt.Errorf("unsupported unsafe.Add offset in array SMT")
	}
	loc, slots, err := e.ptrOf(ins.Call.Args[0])
	if err != nil {
		return err
	}
	nextIdx := loc.idx + int(d/8)
	if nextIdx < 0 || nextIdx >= len(slots) {
		return fmt.Errorf("unsafe.Add out of bounds %s[%d] in array SMT", loc.paramName, nextIdx)
	}
	e.ptrs[ins] = smtArrayPtr{paramName: loc.paramName, idx: nextIdx}
	return nil
}

func (e *smtArrayEnv) lowerRotl64Call(ins *ssa.Call) error {
	if len(ins.Call.Args) != 2 {
		return fmt.Errorf("invalid math/bits.RotateLeft64 arity in array SMT")
	}
	arg, err := e.valOf(ins.Call.Args[0])
	if err != nil {
		return err
	}
	rot, ok := constInt64(ins.Call.Args[1])
	if !ok {
		return fmt.Errorf("non-constant RotateLeft64 in array SMT")
	}
	normRot := ((rot % 64) + 64) % 64
	e.bindExpr(ins, fmt.Sprintf("(spec_rotl64 %s (_ bv%d 64))", arg, normRot))
	return nil
}

func (e *smtArrayEnv) lowerUnOp(ins *ssa.UnOp) error {
	if !isUint64Type(ins.Type()) {
		return fmt.Errorf("array SMT unop requires uint64 result, got %s", ins.Type())
	}
	switch ins.Op {
	case token.MUL:
		loc, slots, err := e.ptrOf(ins.X)
		if err != nil {
			return err
		}
		e.exprs[ins] = slots[loc.idx]
		return nil
	case token.XOR:
		v, err := e.valOf(ins.X)
		if err != nil {
			return err
		}
		e.bindExpr(ins, fmt.Sprintf("(bvnot %s)", v))
		return nil
	default:
		return fmt.Errorf("unsupported array SMT unop %s", ins.Op)
	}
}

func lowerSingleBlockToSMT(blk *ssa.BasicBlock, exprs map[ssa.Value]string) (string, int64, error) {
	for _, instr := range blk.Instrs {
		retExpr, retBits, done, err := lowerOneInstrSMT(instr, exprs)
		if err != nil || done {
			return retExpr, retBits, err
		}
	}
	return "", 0, fmt.Errorf("missing return in scalar SMT block")
}

func lowerOneInstrSMT(instr ssa.Instruction, exprs map[ssa.Value]string) (string, int64, bool, error) {
	switch ins := instr.(type) {
	case *ssa.Convert:
		s, err := lowerConvertSMT(ins, exprs)
		if err != nil {
			return "", 0, false, err
		}
		exprs[ins] = s
	case *ssa.BinOp:
		s, err := lowerBinOpSMT(ins, exprs)
		if err != nil {
			return "", 0, false, err
		}
		exprs[ins] = s
	case *ssa.Return:
		if len(ins.Results) != 1 {
			return "", 0, false, fmt.Errorf("expected 1 return value in scalar SMT")
		}
		v, err := smtValueExpr(ins.Results[0], exprs)
		if err != nil {
			return "", 0, false, err
		}
		return v, typeBitWidth(ins.Results[0].Type()), true, nil
	case *ssa.DebugRef:
		return "", 0, false, nil
	default:
		return "", 0, false, fmt.Errorf("unsupported scalar SMT instruction %T", instr)
	}
	return "", 0, false, nil
}

func smtValueExpr(v ssa.Value, exprs map[ssa.Value]string) (string, error) {
	if e, ok := exprs[v]; ok {
		return e, nil
	}
	if c, ok := constBigInt(v); ok {
		return formatBVConstBig(c, typeBitWidth(v.Type())), nil
	}
	return "", fmt.Errorf("undeclared SSA value %s in SMT lowering", v.Name())
}

func formatBVConstBig(val *big.Int, bitsWidth int64) string {
	mod := new(big.Int).Lsh(big.NewInt(1), uint(bitsWidth)) //nolint:gosec // bitsWidth is 8,16,32,64
	u := new(big.Int).Mod(val, mod)
	return fmt.Sprintf("(_ bv%s %d)", u.String(), bitsWidth)
}

func lowerConvertSMT(ins *ssa.Convert, exprs map[ssa.Value]string) (string, error) {
	srcExpr, err := smtValueExpr(ins.X, exprs)
	if err != nil {
		return "", err
	}
	srcW := typeBitWidth(ins.X.Type())
	dstW := typeBitWidth(ins.Type())
	if srcW == 0 || dstW == 0 {
		return "", fmt.Errorf("unsupported SMT convert %s -> %s", ins.X.Type(), ins.Type())
	}
	if dstW < srcW {
		return fmt.Sprintf("((_ extract %d 0) %s)", dstW-1, srcExpr), nil
	}
	if dstW > srcW {
		if isSignedBasic(ins.X.Type()) {
			return fmt.Sprintf("((_ sign_extend %d) %s)", dstW-srcW, srcExpr), nil
		}
		return fmt.Sprintf("((_ zero_extend %d) %s)", dstW-srcW, srcExpr), nil
	}
	return srcExpr, nil
}

var smtBinOpTable = map[token.Token]string{
	token.ADD: "bvadd",
	token.SUB: "bvsub",
	token.MUL: "bvmul",
	token.AND: "bvand",
	token.OR:  "bvor",
	token.XOR: "bvxor",
	token.SHL: "bvshl",
}

func lowerBinOpSMT(ins *ssa.BinOp, exprs map[ssa.Value]string) (string, error) {
	lx, err := smtValueExpr(ins.X, exprs)
	if err != nil {
		return "", err
	}
	ly, err := smtValueExpr(ins.Y, exprs)
	if err != nil {
		return "", err
	}
	if ins.Op == token.SHL || ins.Op == token.SHR {
		if c, ok := constBigInt(ins.Y); ok {
			ly = formatBVConstBig(c, typeBitWidth(ins.Type()))
		}
	}
	op, err := smtBinOpName(ins.Op, isSignedBasic(ins.Type()))
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("(%s %s %s)", op, lx, ly), nil
}

func smtBinOpName(op token.Token, signed bool) (string, error) {
	if name, ok := smtBinOpTable[op]; ok {
		return name, nil
	}
	if op == token.SHR {
		if signed {
			return "bvashr", nil
		}
		return "bvlshr", nil
	}
	return "", fmt.Errorf("unsupported SMT binop %s", op)
}

func isSignedBasic(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	if !ok {
		return false
	}
	return b.Info()&types.IsUnsigned == 0
}

func writePrecondAssertions(buf *bytes.Buffer, p *ssa.Parameter, iv bigInterval) {
	bw := typeBitWidth(p.Type())
	if isSignedBasic(p.Type()) {
		fmt.Fprintf(buf, "(assert (bvsle %s p_%s))\n", formatBVConstBig(iv.lo, bw), p.Name())
		fmt.Fprintf(buf, "(assert (bvsle p_%s %s))\n", p.Name(), formatBVConstBig(iv.hi, bw))
		return
	}
	fmt.Fprintf(buf, "(assert (bvule %s p_%s))\n", formatBVConstBig(iv.lo, bw), p.Name())
	fmt.Fprintf(buf, "(assert (bvule p_%s %s))\n", p.Name(), formatBVConstBig(iv.hi, bw))
}

type smtJob struct {
	solver     string
	bin        string
	kernelName string
	query      string
}

func runExternalSolvers(ctx context.Context, m Manifest, queries map[string]string, require bool) ([]string, error) {
	if m.SpecSMT == "" || len(queries) == 0 {
		return nil, nil
	}
	var ran []string
	for _, solver := range []string{"bitwuzla", "z3"} {
		bin, err := exec.LookPath(solver)
		if err != nil {
			if require {
				return ran, fmt.Errorf("required SMT solver %q not found in PATH", solver)
			}
			continue
		}
		for name, query := range queries {
			if err := execSMTQuery(ctx, smtJob{solver: solver, bin: bin, kernelName: name, query: query}); err != nil {
				return ran, err
			}
		}
		ran = append(ran, solver)
	}
	return ran, nil
}

func execSMTQuery(ctx context.Context, job smtJob) error {
	var args []string
	if job.solver == "z3" {
		args = []string{"-in"}
	}
	cmd := exec.CommandContext(ctx, job.bin, args...) //nolint:gosec // fixed solver name resolved via LookPath
	cmd.Stdin = strings.NewReader(job.query)
	out, err := cmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("%s (%s) failed: %w\n%s", job.solver, job.kernelName, err, string(out))
	}
	if strings.TrimSpace(string(out)) != "unsat" {
		return fmt.Errorf("%s (%s) returned %q, want unsat", job.solver, job.kernelName, strings.TrimSpace(string(out)))
	}
	return nil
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
