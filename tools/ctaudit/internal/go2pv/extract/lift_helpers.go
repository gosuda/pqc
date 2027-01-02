package extract

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/ir"
	"gosuda.org/pqc/tools/ctaudit/internal/ssagraph"
)

func (lc *liftContext) liftIndirectCall(fn *ssa.Function, call *ssa.Call) ([]ir.Step, error) {
	pos := lc.recordPos(call.Pos())
	if lc.graph == nil || lc.graph.CallGraph == nil {
		return nil, fmt.Errorf("unresolved indirect call in %s at %s", ssagraph.CanonicalSSAName(fn), pos)
	}
	node := lc.graph.CallGraph.Nodes[fn]
	if node == nil {
		return nil, fmt.Errorf("missing VTA node for indirect call in %s at %s", ssagraph.CanonicalSSAName(fn), pos)
	}
	var targets []*ssa.Function
	for _, edge := range node.Out {
		if edge.Site == call && edge.Callee != nil && edge.Callee.Func != nil {
			targets = append(targets, edge.Callee.Func)
		}
	}
	if len(targets) == 0 {
		return nil, fmt.Errorf("indirect call has 0 VTA targets in %s at %s", ssagraph.CanonicalSSAName(fn), pos)
	}
	return lc.classifyIndirectTargets(call, targets, pos)
}

func (lc *liftContext) classifyIndirectTargets(call *ssa.Call, targets []*ssa.Function, pos string) ([]ir.Step, error) {
	var resolvedOp ir.StepOp
	var names []string
	for _, t := range targets {
		kind, op, err := lc.classifyOneIndirectTarget(t)
		if err != nil {
			return nil, fmt.Errorf("%w at %s", err, pos)
		}
		if kind == callBoilerplate {
			continue
		}
		if resolvedOp != "" && resolvedOp != op {
			return nil, fmt.Errorf("conflicting indirect VTA target ops (%s vs %s) at %s", resolvedOp, op, pos)
		}
		resolvedOp = op
		names = append(names, ssagraph.CanonicalSSAName(t))
	}
	if resolvedOp == "" {
		return nil, nil
	}
	slices.Sort(names)
	names = slices.Compact(names)
	strs := lc.extractCallStrings(call.Call.Args)
	for _, s := range strs {
		lc.constStrings[s] = true
	}
	dom, lbl := pickDomainAndLabel(names[0], strs)
	return []ir.Step{{
		Op:          resolvedOp,
		Callee:      "indirect:" + strings.Join(names, "|"),
		DomainConst: dom,
		Label:       lbl,
		Inputs:      lc.argSymbolsResolved(call.Call.Args),
		Outputs:     []string{call.Name()},
		SourcePos:   pos,
	}}, nil
}

func (lc *liftContext) classifyOneIndirectTarget(t *ssa.Function) (callKind, ir.StepOp, error) {
	canon := ssagraph.CanonicalSSAName(t)
	kind, op, _ := classifyCallee(canon)
	if kind == callCrypto || kind == callBoilerplate {
		return kind, op, nil
	}
	if t.Parent() != nil {
		return classifyClosureTarget(t)
	}
	return callUnknown, "", fmt.Errorf("unclassified indirect VTA callee %s", canon)
}

func classifyClosureTarget(fn *ssa.Function) (callKind, ir.StepOp, error) {
	var found ir.StepOp
	for _, blk := range fn.Blocks {
		for _, ins := range blk.Instrs {
			kind, op, err := classifyClosureInstr(fn, ins)
			if err != nil {
				return callUnknown, "", err
			}
			if kind != callCrypto {
				continue
			}
			if found != "" && found != op {
				return callUnknown, "", fmt.Errorf("mixed crypto ops inside indirect closure %s", ssagraph.CanonicalSSAName(fn))
			}
			found = op
		}
	}
	if found != "" {
		return callCrypto, found, nil
	}
	return callBoilerplate, "", nil
}

func classifyClosureInstr(fn *ssa.Function, ins ssa.Instruction) (callKind, ir.StepOp, error) {
	switch x := ins.(type) {
	case *ssa.Call:
		return classifyClosureSubcall(fn, x)
	case *ssa.Go:
		return callUnknown, "", fmt.Errorf("indirect closure %s contains unsupported go statement", ssagraph.CanonicalSSAName(fn))
	case *ssa.Defer:
		if !isBoilerplateDefer(x) {
			return callUnknown, "", fmt.Errorf("indirect closure %s contains non-boilerplate defer", ssagraph.CanonicalSSAName(fn))
		}
		return callBoilerplate, "", nil
	default:
		return callBoilerplate, "", nil
	}
}

func isBoilerplateDefer(d *ssa.Defer) bool {
	if d.Call.IsInvoke() {
		return isAllowedBoilerplateInvoke(d.Call.Method.Name())
	}
	if mc, ok := d.Call.Value.(*ssa.MakeClosure); ok {
		if cf, ok := mc.Fn.(*ssa.Function); ok {
			return isPureBoilerplateClosure(cf)
		}
		return false
	}
	sc := d.Call.StaticCallee()
	if sc == nil {
		return false
	}
	canon := ssagraph.CanonicalSSAName(sc)
	kind, _, _ := classifyCallee(canon)
	return kind == callBoilerplate || isIgnoredFIPSCleanup(canon)
}

func classifyClosureSubcall(fn *ssa.Function, c *ssa.Call) (callKind, ir.StepOp, error) {
	if c.Call.IsInvoke() {
		m := c.Call.Method.Name()
		if op, ok := classifyInvokeMethod(m); ok {
			return callCrypto, op, nil
		}
		if isAllowedBoilerplateInvoke(m) {
			return callBoilerplate, "", nil
		}
		return callUnknown, "", fmt.Errorf("unclassified interface invoke %q inside indirect closure %s", m, ssagraph.CanonicalSSAName(fn))
	}
	if _, isBuiltin := c.Call.Value.(*ssa.Builtin); isBuiltin {
		return callBoilerplate, "", nil
	}
	sc := c.Call.StaticCallee()
	if sc == nil {
		return callUnknown, "", fmt.Errorf("unclassified nested indirect call inside indirect closure %s", ssagraph.CanonicalSSAName(fn))
	}
	canon := ssagraph.CanonicalSSAName(sc)
	kind, op, _ := classifyCallee(canon)
	switch {
	case kind == callCrypto:
		return callCrypto, op, nil
	case kind == callBoilerplate || isIgnoredFIPSCleanup(canon):
		return callBoilerplate, "", nil
	default:
		return callUnknown, "", fmt.Errorf("unclassified static callee %s inside indirect closure %s", canon, ssagraph.CanonicalSSAName(fn))
	}
}

func isPureBoilerplateClosure(fn *ssa.Function) bool {
	if fn == nil || fn.Parent() == nil {
		return false
	}
	for _, blk := range fn.Blocks {
		for _, ins := range blk.Instrs {
			if !isBoilerplateDeferInstr(ins) {
				return false
			}
		}
	}
	return true
}

func isBoilerplateDeferInstr(ins ssa.Instruction) bool {
	switch c := ins.(type) {
	case *ssa.Call:
		if c.Call.IsInvoke() {
			return isAllowedBoilerplateInvoke(c.Call.Method.Name())
		}
		if _, isBuiltin := c.Call.Value.(*ssa.Builtin); isBuiltin {
			return true
		}
		sc := c.Call.StaticCallee()
		if sc == nil {
			return false
		}
		canon := ssagraph.CanonicalSSAName(sc)
		kind, _, _ := classifyCallee(canon)
		return kind == callBoilerplate || isIgnoredFIPSCleanup(canon)
	case *ssa.Defer, *ssa.Go:
		return false
	default:
		return true
	}
}

func (lc *liftContext) liftPreimageBuilder(fn *ssa.Function, canon string, op ir.StepOp) ([]ir.Step, error) {
	pos := lc.recordPos(fn.Pos())
	runs, fields := collectPreimageRecursive(fn, map[*ssa.Function]bool{})
	if len(runs) == 0 && len(fields) == 0 {
		return nil, fmt.Errorf("preimage builder %s produced 0 constant byte runs and 0 combiner fields at %s", canon, pos)
	}
	var steps []ir.Step
	for _, r := range runs {
		lc.constStrings[r.Value] = true
		lc.recordPrimitive(ir.PrimitiveBindingIR{
			Name:        shortSymbol(canon),
			HelperFunc:  canon,
			DomainValue: r.Value,
			Inputs:      fields,
			SourcePos:   pos,
		})
		steps = append(steps, ir.Step{
			Op:          op,
			Callee:      canon,
			DomainConst: r.Value,
			Inputs:      fields,
			SourcePos:   pos,
		})
	}
	if len(steps) == 0 {
		steps = append(steps, ir.Step{
			Op:        op,
			Callee:    canon,
			Inputs:    fields,
			SourcePos: pos,
		})
	}
	return steps, nil
}

func collectPreimageRecursive(fn *ssa.Function, seen map[*ssa.Function]bool) ([]ByteRun, []string) {
	if fn == nil || seen[fn] {
		return nil, nil
	}
	seen[fn] = true
	runs := ReconstructByteRuns(fn)
	fields := ExtractCombinerFields(fn)
	seenField := make(map[string]bool, len(fields))
	for _, f := range fields {
		seenField[f] = true
	}
	for _, sub := range directPreimageCallees(fn) {
		subRuns, subFields := collectPreimageRecursive(sub, seen)
		runs = append(runs, subRuns...)
		fields = appendUniqueStrings(fields, seenField, subFields)
	}
	return runs, fields
}

func directPreimageCallees(fn *ssa.Function) []*ssa.Function {
	var out []*ssa.Function
	for _, blk := range fn.Blocks {
		out = appendBlockPreimageCallees(out, blk)
	}
	return out
}

func appendBlockPreimageCallees(out []*ssa.Function, blk *ssa.BasicBlock) []*ssa.Function {
	for _, ins := range blk.Instrs {
		c, ok := ins.(*ssa.Call)
		if !ok {
			continue
		}
		sc := c.Call.StaticCallee()
		if sc == nil {
			continue
		}
		if _, isPB := preimageBuilderFuncs[ssagraph.CanonicalSSAName(sc)]; isPB {
			out = append(out, sc)
		}
	}
	return out
}

func appendUniqueStrings(dst []string, seen map[string]bool, items []string) []string {
	for _, f := range items {
		if !seen[f] {
			seen[f] = true
			dst = append(dst, f)
		}
	}
	return dst
}

func (lc *liftContext) liftInvoke(call *ssa.Call) ([]ir.Step, error) {
	method := call.Call.Method.Name()
	pos := lc.recordPos(call.Pos())
	op, isCrypto := classifyInvokeMethod(method)
	if !isCrypto {
		if isAllowedBoilerplateInvoke(method) {
			return nil, nil
		}
		return nil, fmt.Errorf("unclassified interface method %s at %s", method, pos)
	}
	strs := lc.extractCallStrings(call.Call.Args)
	for _, s := range strs {
		lc.constStrings[s] = true
	}
	dom, lbl := pickDomainAndLabel(method, strs)
	return []ir.Step{{
		Op:          op,
		Callee:      "invoke:" + method,
		DomainConst: dom,
		Label:       lbl,
		Inputs:      lc.argSymbolsResolved(call.Call.Args),
		Outputs:     []string{call.Name()},
		SourcePos:   pos,
	}}, nil
}

var invokeCryptoOps = map[string]ir.StepOp{
	"Encapsulate":                  ir.OpKEMEncaps,
	"EncapsulateTo":                ir.OpKEMEncaps,
	"Decapsulate":                  ir.OpKEMDecaps,
	"DecapsulateTo":                ir.OpKEMDecaps,
	"Seal":                         ir.OpAEADSeal,
	"Open":                         ir.OpAEADOpen,
	"Sign":                         ir.OpSign,
	"SignWithOptions":              ir.OpSign,
	"SignDeterministicWithOptions": ir.OpSign,
	"sign":                         ir.OpSign,
	"Verify":                       ir.OpVerify,
	"VerifyContext":                ir.OpVerify,
	"verify":                       ir.OpVerify,
	"Write":                        ir.OpHash,
	"Sum":                          ir.OpHash,
	"Read":                         ir.OpHash,
	"CryptBlocks":                  ir.OpAEADSeal,
	"Encrypt":                      ir.OpAEADSeal,
	"XORKeyStream":                 ir.OpAEADSeal,
	"GenerateKey":                  ir.OpRand,
	"generateKey":                  ir.OpRand,
}

func classifyInvokeMethod(method string) (ir.StepOp, bool) {
	op, ok := invokeCryptoOps[method]
	return op, ok
}

func isAllowedBoilerplateInvoke(method string) bool {
	allowed := map[string]bool{
		"Destroy": true, "PublicKey": true, "CiphertextSize": true, "PublicKeySize": true,
		"SharedKeySize": true, "Name": true, "SeedSize": true, "Overhead": true,
		"NonceSize": true, "Error": true, "ID": true, "OneStage": true, "Support": true,
		"Security": true, "ExportRaw": true, "ValidatePublicKey": true, "ExpandPrivateKey": true,
		"Reset": true, "BlockSize": true, "importPublicKey": true, "keySupport": true,
		"ResolvePSK": true, "ResolvePSKInto": true, "Err": true, "Curve": true,
		"NewPrivateKey": true, "NewPublicKey": true,
	}
	return allowed[method]
}

func (lc *liftContext) extractCallStrings(args []ssa.Value) []string {
	var out []string
	for _, a := range args {
		if s, ok := lc.resolveString(a); ok && s != "" {
			out = append(out, s)
			continue
		}
		out = append(out, lc.extractStructStrings(a)...)
	}
	return out
}

func (lc *liftContext) resolveString(v ssa.Value) (string, bool) {
	if v == nil {
		return "", false
	}
	if s, ok := lc.copiedStrings[v]; ok && s != "" {
		return s, true
	}
	v = lc.unwrapFreeVar(v)
	if s, ok := constStringVal(v); ok {
		return s, true
	}
	return lc.resolveCompositeString(v)
}

func (lc *liftContext) unwrapFreeVar(v ssa.Value) ssa.Value {
	if fv, ok := v.(*ssa.FreeVar); ok {
		if bound, exists := lc.freeVars[fv]; exists {
			v = bound
		}
	}
	if written, exists := lc.freeVarWrites[v]; exists {
		return written
	}
	return v
}

func (lc *liftContext) resolveCompositeString(v ssa.Value) (string, bool) {
	switch x := v.(type) {
	case *ssa.Slice:
		return lc.resolveString(x.X)
	case *ssa.UnOp:
		return lc.resolveString(x.X)
	case *ssa.Alloc:
		return lc.resolveAllocString(x)
	}
	return "", false
}

func (lc *liftContext) resolveAllocString(alloc *ssa.Alloc) (string, bool) {
	if s, ok := lc.copiedStrings[alloc]; ok && s != "" {
		return s, true
	}
	refs := alloc.Referrers()
	if refs == nil {
		return "", false
	}
	for _, r := range *refs {
		if s, ok := instrConstStringForAlloc(r, alloc); ok {
			return s, true
		}
	}
	return "", false
}

func instrConstStringForAlloc(r ssa.Instruction, alloc *ssa.Alloc) (string, bool) {
	if st, ok := r.(*ssa.Store); ok && st.Addr == alloc {
		return constStringVal(st.Val)
	}
	call, ok := r.(*ssa.Call)
	if !ok || len(call.Call.Args) != 2 {
		return "", false
	}
	if b, ok := call.Call.Value.(*ssa.Builtin); ok && b.Name() == "copy" {
		return constStringVal(call.Call.Args[1])
	}
	return "", false
}

func (lc *liftContext) extractStructStrings(v ssa.Value) []string {
	if un, ok := v.(*ssa.UnOp); ok && un.Op == token.MUL {
		v = un.X
	}
	alloc, ok := v.(*ssa.Alloc)
	if !ok || alloc.Referrers() == nil {
		return nil
	}
	var out []string
	for _, r := range *alloc.Referrers() {
		if fa, ok := r.(*ssa.FieldAddr); ok {
			out = append(out, lc.fieldAddrConstStrings(fa)...)
		}
	}
	return out
}

func (lc *liftContext) fieldAddrConstStrings(fa *ssa.FieldAddr) []string {
	if fa.Referrers() == nil {
		return nil
	}
	var out []string
	for _, fr := range *fa.Referrers() {
		st, ok := fr.(*ssa.Store)
		if !ok || st.Addr != fa {
			continue
		}
		if s, ok := lc.resolveString(st.Val); ok && s != "" {
			out = append(out, s)
		}
	}
	return out
}

var labelOnlySuffixes = []string{
	".mixHash", ".deriveKeyIV", ".confirmTag", ".sealTranscriptBox", ".openTranscriptBox",
}

var hpkeLabeledSuffixes = []string{
	".labeledDerive", ".labeledExtract", ".labeledExpand",
}

func hasAnySuffix(s string, suffixes []string) bool {
	for _, suf := range suffixes {
		if strings.HasSuffix(s, suf) {
			return true
		}
	}
	return false
}

func pickDomainAndLabel(canon string, strs []string) (domain, label string) {
	if len(strs) == 0 {
		return "", ""
	}
	if hasAnySuffix(canon, labelOnlySuffixes) {
		return "", strs[0]
	}
	if len(strs) >= 2 && hasAnySuffix(canon, hpkeLabeledSuffixes) {
		return strs[0], strs[1]
	}
	return strs[0], ""
}

func (lc *liftContext) argSymbolsResolved(args []ssa.Value) []string {
	out := make([]string, 0, len(args))
	for _, a := range args {
		out = append(out, lc.semanticValueSymbol(a, 0))
	}
	return out
}

func (lc *liftContext) semanticValueSymbol(v ssa.Value, depth int) string {
	if v == nil || depth > 8 {
		return ""
	}
	v = lc.unwrapFreeVar(v)
	if s, ok := constStringVal(v); ok {
		return fmt.Sprintf("%q", s)
	}
	if sym, ok := semanticLeafSymbol(v); ok {
		return sym
	}
	return lc.semanticCompositeSymbol(v, depth+1)
}

func semanticLeafSymbol(v ssa.Value) (string, bool) {
	switch x := v.(type) {
	case *ssa.Global:
		return x.Name(), true
	case *ssa.Parameter:
		return x.Name(), true
	case *ssa.FreeVar:
		return x.Name(), true
	case *ssa.Const:
		return x.Name(), true
	case *ssa.Alloc:
		if x.Comment != "" {
			return x.Comment, true
		}
		return "alloc:" + x.Type().String(), true
	case *ssa.MakeSlice:
		return "makeslice:" + x.Type().String(), true
	default:
		return "", false
	}
}

func (lc *liftContext) semanticCompositeSymbol(v ssa.Value, depth int) string {
	if sym, ok := lc.semanticAccessSymbol(v, depth); ok {
		return sym
	}
	switch x := v.(type) {
	case *ssa.UnOp:
		return lc.semanticUnOpSymbol(x, depth)
	case *ssa.Convert:
		return lc.semanticValueSymbol(x.X, depth)
	case *ssa.ChangeType:
		return lc.semanticValueSymbol(x.X, depth)
	case *ssa.BinOp:
		return lc.semanticValueSymbol(x.X, depth) + x.Op.String() + lc.semanticValueSymbol(x.Y, depth)
	case *ssa.Phi:
		return "phi:" + x.Type().String()
	case *ssa.Call:
		return semanticCallSymbol(x)
	default:
		return v.Name()
	}
}

func (lc *liftContext) semanticAccessSymbol(v ssa.Value, depth int) (string, bool) {
	switch x := v.(type) {
	case *ssa.FieldAddr:
		return lc.semanticValueSymbol(x.X, depth) + "." + structFieldName(x.X.Type(), x.Field), true
	case *ssa.Field:
		return lc.semanticValueSymbol(x.X, depth) + "." + structFieldName(x.X.Type(), x.Field), true
	case *ssa.IndexAddr:
		return lc.semanticValueSymbol(x.X, depth) + "[" + lc.semanticValueSymbol(x.Index, depth) + "]", true
	case *ssa.Index:
		return lc.semanticValueSymbol(x.X, depth) + "[" + lc.semanticValueSymbol(x.Index, depth) + "]", true
	case *ssa.Slice:
		return lc.semanticSliceSymbol(x, depth), true
	default:
		return "", false
	}
}

func (lc *liftContext) semanticUnOpSymbol(x *ssa.UnOp, depth int) string {
	if x.Op == token.MUL {
		if written, exists := lc.freeVarWrites[x.X]; exists {
			return lc.semanticValueSymbol(written, depth)
		}
		return lc.semanticValueSymbol(x.X, depth)
	}
	return x.Op.String() + "(" + lc.semanticValueSymbol(x.X, depth) + ")"
}

func (lc *liftContext) semanticSliceSymbol(x *ssa.Slice, depth int) string {
	base := lc.semanticValueSymbol(x.X, depth)
	low := lc.semanticValueSymbol(x.Low, depth)
	high := lc.semanticValueSymbol(x.High, depth)
	return base + "[" + low + ":" + high + "]"
}

func semanticCallSymbol(x *ssa.Call) string {
	if x.Call.IsInvoke() {
		return "invoke:" + x.Call.Method.Name()
	}
	if sc := x.Call.StaticCallee(); sc != nil {
		return "call:" + ssagraph.CanonicalSSAName(sc)
	}
	return x.Name()
}

func structFieldName(t types.Type, idx int) string {
	if ptr, ok := t.Underlying().(*types.Pointer); ok {
		t = ptr.Elem()
	}
	st, ok := t.Underlying().(*types.Struct)
	if !ok || idx < 0 || idx >= st.NumFields() {
		return fmt.Sprintf("field%d", idx)
	}
	return st.Field(idx).Name()
}

func shortSymbol(canon string) string {
	if _, after, ok := strings.CutLast(canon, "."); ok {
		return after
	}
	return canon
}
