package extract

import (
	"fmt"
	"go/token"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/ir"
	"gosuda.org/pqc/tools/ctaudit/internal/ssagraph"
)

// detectFIPSEnabledBranch returns the terminating *ssa.If of blk and whether
// the condition negates crypto/fips140.Enabled() (if !fips140.Enabled()).
func detectFIPSEnabledBranch(blk *ssa.BasicBlock) (*ssa.If, bool) {
	if len(blk.Instrs) == 0 {
		return nil, false
	}
	ifInstr, ok := blk.Instrs[len(blk.Instrs)-1].(*ssa.If)
	if !ok {
		return nil, false
	}
	cond := ifInstr.Cond
	negated := false
	if un, ok := cond.(*ssa.UnOp); ok && un.Op == token.NOT {
		cond = un.X
		negated = true
	}
	call, ok := cond.(*ssa.Call)
	if !ok {
		return nil, false
	}
	callee := call.Call.StaticCallee()
	if callee != nil && ssagraph.CanonicalSSAName(callee) == "crypto/fips140.Enabled" {
		return ifInstr, negated
	}
	return nil, false
}

func (lc *liftContext) liftFIPSDualArm(fn *ssa.Function, condBlk *ssa.BasicBlock, negated bool, depth int) ([]ir.Step, map[*ssa.BasicBlock]bool, error) {
	preSteps, err := lc.liftBlock(fn, condBlk, depth)
	if err != nil || len(condBlk.Succs) != 2 {
		return preSteps, nil, err
	}
	fipsStart, nonFIPSStart := splitFIPSSuccs(condBlk, negated)
	fipsArm := collectArmBlocks(fipsStart, nonFIPSStart)
	tSteps, err := lc.liftArmBlocks(fn, fipsArm, depth)
	if err != nil {
		return nil, nil, err
	}
	isSubset := isSubsetFIPSCall(tSteps)
	nonFIPSArm := collectNonFIPSArm(nonFIPSStart, fipsStart, isSubset)
	fSteps, err := lc.liftArmBlocks(fn, nonFIPSArm, depth)
	if err != nil {
		return nil, nil, err
	}
	if err := lc.verifyFIPSArmEquivalence(fn, fipsArmSteps{fips: tSteps, nonFIPS: fSteps, subset: isSubset}, depth); err != nil {
		return nil, nil, err
	}
	return append(preSteps, fSteps...), markBlocksConsumed(fipsArm, nonFIPSArm), nil
}

type fipsArmSteps struct {
	fips    []ir.Step
	nonFIPS []ir.Step
	subset  bool
}

func splitFIPSSuccs(condBlk *ssa.BasicBlock, negated bool) (fipsStart, nonFIPSStart *ssa.BasicBlock) {
	if negated {
		return condBlk.Succs[1], condBlk.Succs[0]
	}
	return condBlk.Succs[0], condBlk.Succs[1]
}

func isSubsetFIPSCall(steps []ir.Step) bool {
	return len(steps) == 1 && strings.HasSuffix(steps[0].Callee, "FIPS")
}

func collectNonFIPSArm(nonFIPSStart, fipsStart *ssa.BasicBlock, isSubset bool) []*ssa.BasicBlock {
	if isSubset {
		return reachableBlocksOrdered(nonFIPSStart)
	}
	return collectArmBlocks(nonFIPSStart, fipsStart)
}

func markBlocksConsumed(a, b []*ssa.BasicBlock) map[*ssa.BasicBlock]bool {
	consumed := make(map[*ssa.BasicBlock]bool, len(a)+len(b))
	for _, blk := range a {
		consumed[blk] = true
	}
	for _, blk := range b {
		consumed[blk] = true
	}
	return consumed
}

func (lc *liftContext) verifyFIPSArmEquivalence(fn *ssa.Function, arms fipsArmSteps, depth int) error {
	if arms.subset {
		return lc.verifySubsetFIPSHelper(fn, arms.fips[0].Callee, arms.nonFIPS, depth)
	}
	tNorm := normalizeFIPSSteps(arms.fips)
	fNorm := normalizeFIPSSteps(arms.nonFIPS)
	if !slices.Equal(tNorm, fNorm) {
		return fmt.Errorf("fips140.Enabled() branch divergence in %s: fips=%v non-fips=%v",
			ssagraph.CanonicalSSAName(fn), tNorm, fNorm)
	}
	return nil
}

func (lc *liftContext) verifySubsetFIPSHelper(fn *ssa.Function, helperCanon string, nonFIPSSteps []ir.Step, depth int) error {
	if lc.graph == nil {
		return fmt.Errorf("missing graph for FIPS subset helper %s", helperCanon)
	}
	fns := lc.graph.ByName[helperCanon]
	if len(fns) != 1 {
		return fmt.Errorf("FIPS subset helper %s resolved to %d functions", helperCanon, len(fns))
	}
	helperSteps, err := lc.liftFunction(fns[0], depth+1)
	if err != nil {
		return err
	}
	ctors, bodySteps, err := lc.expandStdSHAKEHelper(helperSteps, depth+1)
	if err != nil {
		return err
	}
	filtered := slices.DeleteFunc(slices.Clone(nonFIPSSteps), func(s ir.Step) bool {
		return strings.Contains(s.Callee, "TurboSHAKE")
	})
	nonCtors, nonBody := splitSubsetConstructors(filtered)
	tNorm := normalizeFIPSSteps(append(ctors, bodySteps...))
	fNorm := normalizeFIPSSteps(append(nonCtors, nonBody...))
	if !slices.Equal(tNorm, fNorm) {
		return fmt.Errorf("fips140.Enabled() subset branch divergence in %s: fips=%v non-fips=%v",
			ssagraph.CanonicalSSAName(fn), tNorm, fNorm)
	}
	return nil
}

func splitSubsetConstructors(steps []ir.Step) (ctors, body []ir.Step) {
	for _, s := range steps {
		cal := normalizeFIPSCallee(s.Callee)
		if cal == "keccak.NewSHAKE128" || cal == "keccak.NewSHAKE256" {
			ctors = append(ctors, s)
			continue
		}
		body = append(body, s)
	}
	return ctors, body
}

func (lc *liftContext) expandStdSHAKEHelper(steps []ir.Step, depth int) ([]ir.Step, []ir.Step, error) {
	var ctors, sharedBody []ir.Step
	for _, s := range steps {
		if strings.HasSuffix(s.Callee, ".labeledDeriveStdSHAKE") {
			fns := lc.graph.ByName[s.Callee]
			if len(fns) != 1 {
				return nil, nil, fmt.Errorf("FIPS inner helper %s resolved to %d functions", s.Callee, len(fns))
			}
			sub, err := lc.liftFunction(fns[0], depth+1)
			if err != nil {
				return nil, nil, err
			}
			if len(sharedBody) == 0 {
				sharedBody = sub
			}
			continue
		}
		ctors = append(ctors, s)
	}
	return ctors, sharedBody, nil
}

func collectArmBlocks(start, other *ssa.BasicBlock) []*ssa.BasicBlock {
	otherReach := reachableBlocks(other)
	var arm []*ssa.BasicBlock
	seen := map[*ssa.BasicBlock]bool{}
	queue := []*ssa.BasicBlock{start}
	for len(queue) > 0 {
		b := queue[0]
		queue = queue[1:]
		if seen[b] || otherReach[b] {
			continue
		}
		seen[b] = true
		arm = append(arm, b)
		queue = append(queue, b.Succs...)
	}
	return arm
}

func reachableBlocksOrdered(start *ssa.BasicBlock) []*ssa.BasicBlock {
	var order []*ssa.BasicBlock
	seen := map[*ssa.BasicBlock]bool{}
	queue := []*ssa.BasicBlock{start}
	for len(queue) > 0 {
		b := queue[0]
		queue = queue[1:]
		if seen[b] {
			continue
		}
		seen[b] = true
		order = append(order, b)
		queue = append(queue, b.Succs...)
	}
	return order
}

func reachableBlocks(start *ssa.BasicBlock) map[*ssa.BasicBlock]bool {
	seen := map[*ssa.BasicBlock]bool{}
	for _, b := range reachableBlocksOrdered(start) {
		seen[b] = true
	}
	return seen
}

func (lc *liftContext) liftArmBlocks(fn *ssa.Function, arm []*ssa.BasicBlock, depth int) ([]ir.Step, error) {
	var steps []ir.Step
	for _, b := range arm {
		s, err := lc.liftBlock(fn, b, depth)
		if err != nil {
			return nil, err
		}
		steps = append(steps, s...)
	}
	return steps, nil
}

func normalizeFIPSSteps(steps []ir.Step) []string {
	var out []string
	for _, s := range steps {
		if isIgnoredFIPSCleanup(s.Callee) {
			continue
		}
		cal := normalizeFIPSCallee(s.Callee)
		inSig := normalizeFIPSInputs(cal, s.Inputs)
		out = append(out, string(s.Op)+"|"+cal+"|"+s.DomainConst+"|"+s.Label+"|"+inSig)
	}
	return out
}

func normalizeFIPSInputs(cal string, inputs []string) string {
	// Drop only the sponge/hash receiver (inputs[0]) on Write/Read/Sum calls so
	// different FIPS vs non-FIPS receiver types (*sha3.SHAKE vs keccak.Sponge) match,
	// while preserving every semantic operand symbol and order verbatim.
	args := inputs
	if (cal == "keccak.Write" || cal == "keccak.Read" || cal == "keccak.Sum") && len(args) > 0 {
		args = args[1:]
	}
	if cal == "keccak.Read" {
		norm := make([]string, len(args))
		for i, a := range args {
			if base, ok := strings.CutSuffix(a, "[:0:int]"); ok {
				norm[i] = base + "[:]"
				continue
			}
			norm[i] = a
		}
		return strings.Join(norm, ",")
	}
	return strings.Join(args, ",")
}

func isIgnoredFIPSCleanup(callee string) bool {
	return strings.HasSuffix(callee, ".Zeroize") || strings.HasSuffix(callee, ".Reset")
}

func normalizeFIPSCallee(callee string) string {
	repl := map[string]string{
		"crypto/sha3.New256":                      "keccak.NewSHA3256",
		mod + "/internal/keccak.NewSHA3256":       "keccak.NewSHA3256",
		"crypto/sha3.New512":                      "keccak.NewSHA3512",
		mod + "/internal/keccak.NewSHA3512":       "keccak.NewSHA3512",
		"crypto/sha3.NewSHAKE128":                 "keccak.NewSHAKE128",
		mod + "/internal/keccak.NewSHAKE128":      "keccak.NewSHAKE128",
		"crypto/sha3.NewSHAKE256":                 "keccak.NewSHAKE256",
		mod + "/internal/keccak.NewSHAKE256":      "keccak.NewSHAKE256",
		mod + "/internal/keccak.NewTurboSHAKE128": "keccak.NewTurboSHAKE128",
		mod + "/internal/keccak.NewTurboSHAKE256": "keccak.NewTurboSHAKE256",
		"crypto/sha3.(*SHA3).Write":               "keccak.Write",
		"crypto/sha3.(*SHAKE).Write":              "keccak.Write",
		mod + "/internal/keccak.(*Sponge).Write":  "keccak.Write",
		"crypto/sha3.(*SHA3).Sum":                 "keccak.Read",
		"crypto/sha3.(*SHAKE).Read":               "keccak.Read",
		mod + "/internal/keccak.(*Sponge).Read":   "keccak.Read",
	}
	if n, ok := repl[callee]; ok {
		return n
	}
	return callee
}
