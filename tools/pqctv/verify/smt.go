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
	"runtime"
	"sort"
	"strings"
	"time"

	"golang.org/x/sync/errgroup"
	"golang.org/x/tools/go/ssa"
)

// EmitKernelSMT lowers both scalar and fixed-array Go SSA kernels into QF_BV / QF_ABV SMT-LIB2
// unsatisfiability equivalence queries against ks.SMTSpec on the default 64-bit little-endian target.
func EmitKernelSMT(fn *ssa.Function, ks KernelSpec, specSMTRaw []byte) (string, error) {
	return EmitKernelSMTForTarget(fn, ks, specSMTRaw, ArchTarget{GOARCH: "amd64", WordBits: 64, BigEndian: false})
}

// EmitKernelSMTForTarget lowers a Go SSA kernel for a specific (wordBits, bigEndian) ArchTarget.
// Scalar kernels emit QF_BV; fixed-array kernels emit QF_ABV over flat byte-array memory
// `(Array (_ BitVec W) (_ BitVec 8))` with target-endianness load_u64/store_u64 definitions.
func EmitKernelSMTForTarget(fn *ssa.Function, ks KernelSpec, specSMTRaw []byte, tgt ArchTarget) (string, error) {
	if len(fn.Blocks) != 1 || ks.SMTSpec == "" {
		return "", fmt.Errorf("kernel %s unsupported for SMT emission", ks.Name)
	}
	if allParamsScalar(fn) {
		return emitScalarKernelSMT(fn, ks, specSMTRaw, tgt.WordBits)
	}
	return emitArrayKernelSMT(fn, ks, specSMTRaw, tgt)
}

func allParamsScalar(fn *ssa.Function) bool {
	for _, p := range fn.Params {
		if typeBitWidth(p.Type()) == 0 {
			return false
		}
	}
	return true
}

func emitScalarKernelSMT(fn *ssa.Function, ks KernelSpec, specSMTRaw []byte, wordBits int) (string, error) {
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
	preconds, err := validateAndParseAllPreconds(fn, ks, wordBits)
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

func emitArrayKernelSMT(fn *ssa.Function, ks KernelSpec, specSMTRaw []byte, tgt ArchTarget) (string, error) {
	target, err := strictForwardingCallee(fn)
	if err != nil {
		return "", fmt.Errorf("array kernel %s: %w", ks.Name, err)
	}
	if len(target.Blocks) != 1 {
		return "", fmt.Errorf("array kernel %s requires single-block SSA", ks.Name)
	}
	env, err := lowerU64ArrayKernelToSMT(target)
	if err != nil {
		return "", err
	}
	var buf bytes.Buffer
	fmt.Fprintf(&buf, "; QF_ABV flat byte-array memory VC for %s (%s/%s, W=%d, BE=%v)\n",
		ks.Name, tgt.GOARCH, tgt.Tags, tgt.WordBits, tgt.BigEndian)
	buf.WriteString("(set-logic QF_ABV)\n")
	writeFlatByteMemHelpers(&buf, tgt.WordBits, tgt.BigEndian)
	buf.Write(specSMTRaw)
	buf.WriteByte('\n')
	switch ks.ResolvedArrayKind() {
	case "gf2_xor8":
		if err := writeGF2SMTCheck(&buf, ks.SMTSpec, env, tgt.WordBits); err != nil {
			return "", err
		}
		return buf.String(), nil
	case "keccak_round":
		if err := writeKeccakSMTCheck(&buf, ks.SMTSpec, env, tgt.WordBits); err != nil {
			return "", err
		}
		return buf.String(), nil
	default:
		return "", fmt.Errorf("no array SMT obligation defined for %s", ks.Name)
	}
}

func writeFlatByteMemHelpers(buf *bytes.Buffer, wordBits int, bigEndian bool) {
	if wordBits <= 0 {
		wordBits = 64
	}
	// load_u64 reads 8 contiguous bytes from flat byte memory in target endianness.
	var selParts [8]string
	for i := range 8 {
		byteOff := 7 - i
		if bigEndian {
			byteOff = i
		}
		if byteOff == 0 {
			selParts[i] = "(select m addr)"
		} else {
			selParts[i] = fmt.Sprintf("(select m (bvadd addr (_ bv%d %d)))", byteOff, wordBits)
		}
	}
	fmt.Fprintf(buf, "(define-fun load_u64 ((m (Array (_ BitVec %d) (_ BitVec 8))) (addr (_ BitVec %d))) (_ BitVec 64)\n  (concat %s))\n",
		wordBits, wordBits, strings.Join(selParts[:], " "))

	// store_u64 writes 8 contiguous bytes into flat byte memory in target endianness.
	cur := "m"
	for i := range 8 {
		hi, lo := 8*i+7, 8*i
		if bigEndian {
			hi, lo = 63-8*i, 56-8*i
		}
		addrExpr := "addr"
		if i > 0 {
			addrExpr = fmt.Sprintf("(bvadd addr (_ bv%d %d))", i, wordBits)
		}
		cur = fmt.Sprintf("(store %s %s ((_ extract %d %d) v))", cur, addrExpr, hi, lo)
	}
	fmt.Fprintf(buf, "(define-fun store_u64 ((m (Array (_ BitVec %d) (_ BitVec 8))) (addr (_ BitVec %d)) (v (_ BitVec 64))) (Array (_ BitVec %d) (_ BitVec 8))\n  %s)\n\n",
		wordBits, wordBits, wordBits, cur)
}

func resolveGF2Params(env *smtArrayEnv) (dstName, srcName string, dstLanes []string, err error) {
	if len(env.params) != 2 || !env.params[0].isArray || !env.params[1].isArray {
		return "", "", nil, fmt.Errorf("GF2 array SMT requires two positional array parameters")
	}
	dstName, srcName = env.params[0].name, env.params[1].name
	if dstName == "" || srcName == "" || dstName == srcName {
		return "", "", nil, fmt.Errorf("GF2 array SMT requires distinct named array parameters")
	}
	dstLanes = env.state[dstName]
	if len(dstLanes) != 8 || len(env.state[srcName]) != 8 {
		return "", "", nil, fmt.Errorf("GF2 array SMT requires 8-lane dst and src parameters")
	}
	return dstName, srcName, dstLanes, nil
}

func writeGF2SMTCheck(buf *bytes.Buffer, smtSpec string, env *smtArrayEnv, wordBits int) error {
	dstName, srcName, dstLanes, err := resolveGF2Params(env)
	if err != nil {
		return err
	}
	const (
		dstBase = 0x1000
		srcBase = 0x2000
	)
	// Unified flat byte-array memory mem0 modeling disjoint dst [0x1000..0x1040) and src [0x2000..0x2040).
	fmt.Fprintf(buf, "(declare-const mem0 (Array (_ BitVec %d) (_ BitVec 8)))\n", wordBits)
	for i := range 8 {
		fmt.Fprintf(buf, "(define-fun %s_%d () (_ BitVec 64) (load_u64 mem0 (_ bv%d %d)))\n", dstName, i, dstBase+i*8, wordBits)
		fmt.Fprintf(buf, "(define-fun %s_%d () (_ BitVec 64) (load_u64 mem0 (_ bv%d %d)))\n", srcName, i, srcBase+i*8, wordBits)
	}
	for _, def := range env.defs {
		buf.WriteString(def)
		buf.WriteByte('\n')
	}
	curMem := "mem0"
	for i, expr := range dstLanes {
		nextMem := fmt.Sprintf("mem_w%d", i)
		fmt.Fprintf(buf, "(define-fun %s () (Array (_ BitVec %d) (_ BitVec 8)) (store_u64 %s (_ bv%d %d) %s))\n",
			nextMem, wordBits, curMem, dstBase+i*8, wordBits, expr)
		curMem = nextMem
	}
	for i, expr := range env.state[srcName] {
		nextMem := fmt.Sprintf("mem_s%d", i)
		fmt.Fprintf(buf, "(define-fun %s () (Array (_ BitVec %d) (_ BitVec 8)) (store_u64 %s (_ bv%d %d) %s))\n",
			nextMem, wordBits, curMem, srcBase+i*8, wordBits, expr)
		curMem = nextMem
	}
	var diffs []string
	for i := range 8 {
		diffs = append(diffs, fmt.Sprintf("(not (= (load_u64 %s (_ bv%d %d)) (%s %s_%d %s_%d)))",
			curMem, dstBase+i*8, wordBits, smtSpec, dstName, i, srcName, i))
		diffs = append(diffs, fmt.Sprintf("(not (= (load_u64 %s (_ bv%d %d)) %s_%d))",
			curMem, srcBase+i*8, wordBits, srcName, i))
	}
	fmt.Fprintf(buf, "(assert (or %s))\n(check-sat)\n", strings.Join(diffs, " "))
	return nil
}

func resolveKeccakParams(env *smtArrayEnv) (stateName, rcSym string, aLanes []string, err error) {
	if len(env.params) != 2 || !env.params[0].isArray || env.params[1].isArray {
		return "", "", nil, fmt.Errorf("Keccak array SMT requires positional (state array, scalar rc) parameters")
	}
	stateName = env.params[0].name
	rcSym = env.params[1].scalarSym
	aLanes = env.state[stateName]
	if len(aLanes) != 25 || rcSym == "" {
		return "", "", nil, fmt.Errorf("Keccak array SMT requires 25-lane state parameter and scalar round constant")
	}
	return stateName, rcSym, aLanes, nil
}

func writeKeccakSMTCheck(buf *bytes.Buffer, smtSpec string, env *smtArrayEnv, wordBits int) error {
	stateName, rcSym, aLanes, err := resolveKeccakParams(env)
	if err != nil {
		return err
	}
	fmt.Fprintf(buf, "(declare-const mem_%s (Array (_ BitVec %d) (_ BitVec 8)))\n", stateName, wordBits)
	for i := range 25 {
		fmt.Fprintf(buf, "(define-fun %s_%d () (_ BitVec 64) (load_u64 mem_%s (_ bv%d %d)))\n", stateName, i, stateName, i*8, wordBits)
	}
	fmt.Fprintf(buf, "(declare-const %s (_ BitVec 64))\n", rcSym)
	for _, def := range env.defs {
		buf.WriteString(def)
		buf.WriteByte('\n')
	}
	curMem := "mem_" + stateName
	for i, expr := range aLanes {
		nextMem := fmt.Sprintf("mem_%s_w%d", stateName, i)
		fmt.Fprintf(buf, "(define-fun %s () (Array (_ BitVec %d) (_ BitVec 8)) (store_u64 %s (_ bv%d %d) %s))\n",
			nextMem, wordBits, curMem, i*8, wordBits, expr)
		curMem = nextMem
	}
	var args []string
	for i := range 25 {
		args = append(args, fmt.Sprintf("%s_%d", stateName, i))
	}
	args = append(args, rcSym)
	for i := range 25 {
		args = append(args, fmt.Sprintf("(load_u64 %s (_ bv%d %d))", curMem, i*8, wordBits))
	}
	fmt.Fprintf(buf, "(assert (not (%s %s)))\n(check-sat)\n", smtSpec, strings.Join(args, " "))
	return nil
}

type smtArrayParam struct {
	name      string
	scalarSym string
	isArray   bool
}

type smtArrayPtr struct {
	paramName string
	idx       int
}

type smtArrayEnv struct {
	params []smtArrayParam
	ptrs   map[ssa.Value]smtArrayPtr
	state  map[string][]string
	exprs  map[ssa.Value]string
	defs   []string
	nextID int
}

func lowerU64ArrayKernelToSMT(fn *ssa.Function) (*smtArrayEnv, error) {
	env := &smtArrayEnv{
		params: make([]smtArrayParam, 0, len(fn.Params)),
		ptrs:   make(map[ssa.Value]smtArrayPtr),
		state:  make(map[string][]string),
		exprs:  make(map[ssa.Value]string),
	}
	for _, p := range fn.Params {
		if arr, ok := derefArray(p.Type()); ok {
			if !isUint64Type(arr.Elem()) {
				return nil, fmt.Errorf("array SMT parameter %s requires uint64 elements", p.Name())
			}
			env.params = append(env.params, smtArrayParam{name: p.Name(), isArray: true})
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
		sym := "p_" + p.Name()
		env.params = append(env.params, smtArrayParam{name: p.Name(), scalarSym: sym})
		env.exprs[p] = sym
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

func lowerUnOpSMT(ins *ssa.UnOp, exprs map[ssa.Value]string) (string, error) {
	if ins.Op != token.XOR {
		return "", fmt.Errorf("unsupported scalar SMT unop %s", ins.Op)
	}
	v, err := smtValueExpr(ins.X, exprs)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("(bvnot %s)", v), nil
}

func lowerReturnSMT(ins *ssa.Return, exprs map[ssa.Value]string) (string, int64, error) {
	if len(ins.Results) != 1 {
		return "", 0, fmt.Errorf("expected 1 return value in scalar SMT")
	}
	v, err := smtValueExpr(ins.Results[0], exprs)
	if err != nil {
		return "", 0, err
	}
	return v, typeBitWidth(ins.Results[0].Type()), nil
}

func lowerOneInstrSMT(instr ssa.Instruction, exprs map[ssa.Value]string) (string, int64, bool, error) {
	switch ins := instr.(type) {
	case *ssa.Convert:
		s, err := lowerConvertSMT(ins, exprs)
		exprs[ins] = s
		return "", 0, false, err
	case *ssa.BinOp:
		s, err := lowerBinOpSMT(ins, exprs)
		exprs[ins] = s
		return "", 0, false, err
	case *ssa.UnOp:
		s, err := lowerUnOpSMT(ins, exprs)
		exprs[ins] = s
		return "", 0, false, err
	case *ssa.Return:
		v, bits, err := lowerReturnSMT(ins, exprs)
		return v, bits, err == nil, err
	case *ssa.DebugRef:
		return "", 0, false, nil
	default:
		return "", 0, false, fmt.Errorf("unsupported scalar SMT instruction %T", instr)
	}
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
		dstW := typeBitWidth(ins.Type())
		if c, ok := constBigInt(ins.Y); ok {
			ly = formatBVConstBig(c, dstW)
		} else {
			ly = castBVWidth(ly, typeBitWidth(ins.Y.Type()), dstW, false)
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

func deduplicateSMTQueries(queries map[string]string) []smtJob {
	names := make([]string, 0, len(queries))
	for name := range queries {
		names = append(names, name)
	}
	sort.Strings(names)
	seen := make(map[string]struct{}, len(names))
	out := make([]smtJob, 0, len(names))
	for _, name := range names {
		q := queries[name]
		if _, dup := seen[q]; dup {
			continue
		}
		seen[q] = struct{}{}
		out = append(out, smtJob{kernelName: name, query: q})
	}
	return out
}

func runExternalSolvers(ctx context.Context, m Manifest, queries map[string]string, require bool) ([]string, error) {
	if m.SpecSMT == "" || len(queries) == 0 {
		return nil, nil
	}
	unique := deduplicateSMTQueries(queries)
	var ran []string
	var jobs []smtJob
	for _, solver := range []string{"bitwuzla", "z3"} {
		bin, err := exec.LookPath(solver)
		if err != nil {
			if require {
				return ran, fmt.Errorf("required SMT solver %q not found in PATH", solver)
			}
			continue
		}
		ran = append(ran, solver)
		for _, u := range unique {
			jobs = append(jobs, smtJob{solver: solver, bin: bin, kernelName: u.kernelName, query: u.query})
		}
	}
	if len(jobs) == 0 {
		return ran, nil
	}
	if err := runSMTJobPool(ctx, jobs); err != nil {
		return ran, err
	}
	return ran, nil
}

func runSMTJobPool(ctx context.Context, jobs []smtJob) error {
	g, runCtx := errgroup.WithContext(ctx)
	g.SetLimit(min(len(jobs), max(1, runtime.GOMAXPROCS(0))))
	for _, j := range jobs {
		g.Go(func() error {
			return execSMTQuery(runCtx, j)
		})
	}
	return g.Wait()
}

func execSMTQuery(ctx context.Context, job smtJob) error {
	qCtx, cancel := context.WithTimeout(ctx, 90*time.Second)
	defer cancel()

	var args []string
	if job.solver == "z3" {
		args = []string{"-in"}
	}
	cmd := exec.CommandContext(qCtx, job.bin, args...) //nolint:gosec // fixed solver name resolved via LookPath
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
