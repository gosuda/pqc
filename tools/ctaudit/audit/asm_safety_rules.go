package audit

import (
	"fmt"
	"strconv"
	"strings"
)

type asmInst struct {
	lineNo int
	op     string
	ops    []string
}

type asmMemAccess struct {
	lineNo    int
	op        string
	base      string
	off       int
	width     int
	isPostInc bool
}

var (
	asmVecOpWidth = map[string]bool{
		"VMOVDQU": true, "VPXOR": true, "VPADDD": true, "VPADDW": true,
		"VPSUBW": true, "VPMULLW": true, "VPMULHW": true, "VPMULLD": true,
		"VPSHUFB": true, "VPOR": true, "VPAND": true, "VPANDN": true,
	}
	asmFixedOpWidth = map[string]int{
		"MOVOU": 16, "MOVO": 16, "MOVDQU": 16, "MOVDQA": 16,
		"VPBROADCASTW": 2, "VPBROADCASTD": 4, "VPBROADCASTQ": 8,
		"MOVQ": 8, "ADDQ": 8, "ADCQ": 8, "SUBQ": 8, "MULQ": 8, "MOVD": 8, "FMOVD": 8, "VMOVQ": 8,
		"MOVL": 4, "VMOVD": 4,
		"MOVWLSX": 2, "MOVWLZX": 2, "MOVW": 2, "MOVH": 2, "MOVHU": 2,
		"MOVB": 1, "MOVBU": 1,
	}
	asmArm64VListOps = map[string]bool{
		"VLD1": true, "VLD1.P": true, "VST1": true, "VST1.P": true,
		"VLD2": true, "VLD2.P": true, "VST2": true, "VST2.P": true,
	}
	amd64ReservedDst = map[string]bool{
		"R14": true, "R14L": true, "R14W": true, "R14B": true,
		"BP": true, "BPL": true, "BPW": true, "BPB": true,
		"SP": true, "SPL": true, "SPW": true, "SPB": true,
	}
	arm64ReservedDst = map[string]bool{
		"R18": true, "R27": true, "R28": true, "R29": true, "R30": true,
		"RSP": true, "g": true, "LR": true,
	}
)

func (v *asmFuncVerifier) checkReservedDst(inst asmInst) error {
	if len(inst.ops) == 0 {
		return nil
	}
	dst := inst.ops[len(inst.ops)-1]
	// Store instructions write to memory, not the register named in dst.
	if asmMemRe.MatchString(dst) || strings.HasPrefix(inst.op, "VST") {
		return nil
	}
	if v.arch == "amd64" {
		if amd64ReservedDst[dst] {
			return fmt.Errorf("ctaudit asm-safety: %s:%d %s clobbers reserved amd64 register %s", v.rel, inst.lineNo, v.name, dst)
		}
		return nil
	}
	if arm64ReservedDst[dst] {
		return fmt.Errorf("ctaudit asm-safety: %s:%d %s clobbers reserved arm64 register %s", v.rel, inst.lineNo, v.name, dst)
	}
	return nil
}

func (v *asmFuncVerifier) checkMemoryAndProvenance(inst asmInst) error {
	if len(inst.ops) == 0 {
		return nil
	}
	if err := v.validateParenOperands(inst); err != nil {
		return err
	}
	derivedPtr, err := v.checkFPAndSBOperands(inst)
	if err != nil {
		return err
	}
	if err := v.checkMemOperands(inst); err != nil {
		return err
	}
	if !derivedPtr {
		derivedPtr = v.tryTrackPtrCopy(inst.op, inst.ops) || v.tryTrackPtrAdd(inst.op, inst.ops)
	}
	if !derivedPtr {
		v.invalidateOverwrittenPtr(inst)
	}
	return nil
}

func (v *asmFuncVerifier) validateParenOperands(inst asmInst) error {
	for _, operand := range inst.ops {
		if !strings.ContainsAny(operand, "()") {
			continue
		}
		if !asmMemRe.MatchString(operand) && !asmFPRe.MatchString(operand) && !asmSBRefRe.MatchString(operand) {
			return fmt.Errorf("ctaudit asm-safety: %s:%d %s unsupported parenthesized operand %q", v.rel, inst.lineNo, v.name, operand)
		}
	}
	return nil
}

func (v *asmFuncVerifier) checkFPAndSBOperands(inst asmInst) (bool, error) {
	derivedPtr := false
	lastIdx := len(inst.ops) - 1
	for i, operand := range inst.ops {
		isPtr, err := v.checkOneFPOrSBOperand(inst, operand, i == lastIdx)
		if err != nil {
			return false, err
		}
		derivedPtr = derivedPtr || isPtr
	}
	return derivedPtr, nil
}

func (v *asmFuncVerifier) checkOneFPOrSBOperand(inst asmInst, operand string, isDst bool) (bool, error) {
	if m := asmFPRe.FindStringSubmatch(operand); m != nil {
		if isDst {
			return false, fmt.Errorf("ctaudit asm-safety: %s:%d %s forbidden write to FP operand %s", v.rel, inst.lineNo, v.name, operand)
		}
		return v.handleFPLoad(inst, m)
	}
	if m := asmSBRefRe.FindStringSubmatch(operand); m != nil {
		if isDst {
			return false, fmt.Errorf("ctaudit asm-safety: %s:%d %s forbidden write to SB operand %s", v.rel, inst.lineNo, v.name, operand)
		}
		return v.handleSBRef(inst, operand, m)
	}
	return false, nil
}

func (v *asmFuncVerifier) invalidateOverwrittenPtr(inst asmInst) {
	if inst.op == "MULQ" && v.arch == "amd64" {
		delete(v.ptrs, "AX")
		delete(v.ptrs, "DX")
		return
	}
	dst := inst.ops[len(inst.ops)-1]
	if reg, ok := canonGPReg(v.arch, dst); ok {
		delete(v.ptrs, reg)
	}
}

func (v *asmFuncVerifier) tryTrackPtrCopy(op string, ops []string) bool {
	// Track register-to-register pointer copies (MOVD src, dst / MOVQ src, dst).
	if (op != "MOVD" && op != "MOVQ") || len(ops) != 2 {
		return false
	}
	pb, ok := v.ptrs[ops[0]]
	if !ok || !isGPReg(v.arch, ops[1]) {
		return false
	}
	v.ptrs[ops[1]] = pb
	delete(v.dirtySecGPs, ops[1])
	return true
}

func (v *asmFuncVerifier) tryTrackPtrAdd(op string, ops []string) bool {
	// Track derived pointer arithmetic (ADD $imm, src, dst on arm64; ADDQ $imm, reg on amd64).
	if (op != "ADD" && op != "ADDQ") || len(ops) < 2 {
		return false
	}
	immM := asmImmRe.FindStringSubmatch(ops[0])
	if immM == nil {
		return false
	}
	pb, ok := v.ptrs[ops[1]]
	if !ok {
		return false
	}
	dstReg := ops[len(ops)-1]
	if !isGPReg(v.arch, dstReg) {
		return false
	}
	imm, err := strconv.ParseInt(immM[1], 0, 64)
	if err != nil {
		return false
	}
	v.ptrs[dstReg] = asmPtrBound{kind: pb.kind, baseOff: pb.baseOff + int(imm), limit: pb.limit}
	delete(v.dirtySecGPs, dstReg)
	return true
}

func (v *asmFuncVerifier) checkMemOperands(inst asmInst) error {
	width := inferMemAccessWidth(v.arch, inst.op, inst.ops)
	isPostInc := strings.HasSuffix(inst.op, ".P")
	for _, operand := range inst.ops {
		m := asmMemRe.FindStringSubmatch(operand)
		if m == nil {
			continue
		}
		off := 0
		if m[1] != "" {
			off, _ = strconv.Atoi(m[1])
		}
		acc := asmMemAccess{
			lineNo:    inst.lineNo,
			op:        inst.op,
			base:      m[2],
			off:       off,
			width:     width,
			isPostInc: isPostInc,
		}
		if err := v.verifyMemAccess(acc); err != nil {
			return err
		}
	}
	return nil
}

func (v *asmFuncVerifier) lookupStubParam(off int) (asmStubParam, bool) {
	for _, p := range v.stub.params {
		if p.fpOff == off {
			return p, true
		}
	}
	return asmStubParam{}, false
}

func (v *asmFuncVerifier) handleFPLoad(inst asmInst, m []string) (bool, error) {
	dst := inst.ops[len(inst.ops)-1]
	off, _ := strconv.Atoi(m[2])
	width := inferMemAccessWidth(v.arch, inst.op, []string{m[0], dst})
	if width <= 0 || off < 0 || off+width > v.argsSize {
		return false, fmt.Errorf("ctaudit asm-safety: %s:%d %s FP load +%d(FP) width %d out of args size %d", v.rel, inst.lineNo, v.name, off, width, v.argsSize)
	}
	p, ok := v.lookupStubParam(off)
	if !ok {
		return false, fmt.Errorf("ctaudit asm-safety: %s:%d %s FP load +%d(FP) does not match any Go parameter offset", v.rel, inst.lineNo, v.name, off)
	}
	if p.bufBytes > 0 {
		return v.handlePtrFPLoad(inst, p, width)
	}
	if off+width > p.fpOff+p.argBytes {
		return false, fmt.Errorf("ctaudit asm-safety: %s:%d %s scalar FP load +%d(FP) width %d exceeds parameter %s size %d", v.rel, inst.lineNo, v.name, off, width, p.name, p.argBytes)
	}
	reg, ok := canonGPReg(v.arch, dst)
	if !ok {
		return false, nil
	}
	v.dirtySecGPs[reg] = true
	return false, nil
}

func (v *asmFuncVerifier) handlePtrFPLoad(inst asmInst, p asmStubParam, width int) (bool, error) {
	dst := inst.ops[len(inst.ops)-1]
	wantOp := "MOVQ"
	if v.arch == "arm64" {
		wantOp = "MOVD"
	}
	if inst.op != wantOp || width != p.argBytes || len(inst.ops) != 2 || !isGPReg(v.arch, dst) {
		return false, fmt.Errorf("ctaudit asm-safety: %s:%d %s pointer FP load +%d(FP) requires full-width %s into GP register, got %s (width %d)", v.rel, inst.lineNo, v.name, p.fpOff, wantOp, inst.op, width)
	}
	v.ptrs[dst] = asmPtrBound{kind: p.name, baseOff: 0, limit: p.bufBytes}
	delete(v.dirtySecGPs, dst)
	return true, nil
}

func (v *asmFuncVerifier) handleSBAddrLoad(inst asmInst, sym string, off, lim int) (bool, error) {
	if off < 0 || off > lim {
		return false, fmt.Errorf("ctaudit asm-safety: %s:%d %s RODATA base %s+%d out of size %d", v.rel, inst.lineNo, v.name, sym, off, lim)
	}
	wantOp := "LEAQ"
	if v.arch == "arm64" {
		wantOp = "MOVD"
	}
	if inst.op != wantOp {
		return false, fmt.Errorf("ctaudit asm-safety: %s:%d %s RODATA address load requires %s, got %s", v.rel, inst.lineNo, v.name, wantOp, inst.op)
	}
	dst := inst.ops[len(inst.ops)-1]
	if len(inst.ops) != 2 || !isGPReg(v.arch, dst) {
		return false, fmt.Errorf("ctaudit asm-safety: %s:%d %s RODATA address load requires GP destination, got %s", v.rel, inst.lineNo, v.name, dst)
	}
	v.ptrs[dst] = asmPtrBound{kind: sym, baseOff: off, limit: lim}
	delete(v.dirtySecGPs, dst)
	return true, nil
}

func (v *asmFuncVerifier) handleSBRef(inst asmInst, rawSrc string, m []string) (bool, error) {
	sym := m[1]
	off, _ := strconv.Atoi(m[2])
	lim, ok := v.rodata[sym]
	if !ok {
		return false, fmt.Errorf("ctaudit asm-safety: %s:%d %s references unknown/non-RODATA symbol %s(SB)", v.rel, inst.lineNo, v.name, sym)
	}
	if strings.HasPrefix(rawSrc, "$") || inst.op == "LEAQ" {
		return v.handleSBAddrLoad(inst, sym, off, lim)
	}
	dst := inst.ops[len(inst.ops)-1]
	width := inferMemAccessWidth(v.arch, inst.op, []string{rawSrc, dst})
	if width <= 0 || off < 0 || off+width > lim {
		return false, fmt.Errorf("ctaudit asm-safety: %s:%d %s RODATA read %s+%d width %d out of size %d", v.rel, inst.lineNo, v.name, sym, off, width, lim)
	}
	return false, nil
}

func (v *asmFuncVerifier) verifyMemAccess(acc asmMemAccess) error {
	if acc.width <= 0 {
		return fmt.Errorf("ctaudit asm-safety: %s:%d %s cannot determine memory access width for %s", v.rel, acc.lineNo, v.name, acc.op)
	}
	if v.arch == "amd64" && acc.base == "SP" {
		return v.verifyAMD64Stack(acc)
	}
	if v.arch == "arm64" && acc.base == "RSP" {
		return v.verifyARM64Stack(acc)
	}
	return v.verifyPtrAccess(acc)
}

func (v *asmFuncVerifier) verifyAMD64Stack(acc asmMemAccess) error {
	if acc.off < 0 || acc.off+acc.width > v.frameSize {
		return fmt.Errorf("ctaudit asm-safety: %s:%d %s stack access %d(SP) width %d out of frame [0,%d)", v.rel, acc.lineNo, v.name, acc.off, acc.width, v.frameSize)
	}
	return nil
}

func (v *asmFuncVerifier) verifyARM64Stack(acc asmMemAccess) error {
	if acc.isPostInc {
		return fmt.Errorf("ctaudit asm-safety: %s:%d %s post-increment %s mutates reserved stack pointer RSP", v.rel, acc.lineNo, v.name, acc.op)
	}
	if v.frameSize == 0 || acc.off < 8 || acc.off+acc.width > v.frameSize+8 {
		return fmt.Errorf("ctaudit asm-safety: %s:%d %s arm64 stack access %d(RSP) width %d out of local frame [8,%d) (0(RSP) is saved LR)", v.rel, acc.lineNo, v.name, acc.off, acc.width, v.frameSize+8)
	}
	return nil
}

func (v *asmFuncVerifier) verifyPtrAccess(acc asmMemAccess) error {
	pb, ok := v.ptrs[acc.base]
	if !ok {
		return fmt.Errorf("ctaudit asm-safety: %s:%d %s dereferences untracked pointer register %s in %s", v.rel, acc.lineNo, v.name, acc.base, acc.op)
	}
	effOff := pb.baseOff
	if !acc.isPostInc {
		effOff += acc.off
	}
	if effOff < 0 || effOff+acc.width > pb.limit {
		return fmt.Errorf("ctaudit asm-safety: %s:%d %s memory access [%d,%d) exceeds %s buffer limit %d", v.rel, acc.lineNo, v.name, effOff, effOff+acc.width, pb.kind, pb.limit)
	}
	if acc.isPostInc {
		pb.baseOff += acc.off
		v.ptrs[acc.base] = pb
	}
	return nil
}

func inferMemAccessWidth(arch, op string, ops []string) int {
	if asmVecOpWidth[op] {
		if hasYMMOperand(ops) {
			return 32
		}
		return 16
	}
	if width, ok := asmFixedOpWidth[op]; ok {
		return width
	}
	if op == "VLD1R" || op == "VLD1R.P" {
		return arm64ElemBytes(ops)
	}
	if asmArm64VListOps[op] {
		return arm64VListBytes(ops)
	}
	if arch == "arm64" && strings.HasPrefix(op, "FMOVS") {
		return 4
	}
	return 0
}

func hasYMMOperand(ops []string) bool {
	for _, o := range ops {
		if strings.HasPrefix(o, "Y") {
			return true
		}
	}
	return false
}

func arm64ElemBytes(ops []string) int {
	for _, o := range ops {
		switch {
		case strings.Contains(o, ".D"):
			return 8
		case strings.Contains(o, ".S"):
			return 4
		case strings.Contains(o, ".H"):
			return 2
		case strings.Contains(o, ".B"):
			return 1
		}
	}
	return 8
}

func arm64VListBytes(ops []string) int {
	for _, o := range ops {
		if !strings.HasPrefix(o, "[") || !strings.HasSuffix(o, "]") {
			continue
		}
		inner := strings.TrimSuffix(strings.TrimPrefix(o, "["), "]")
		return arm64VListTokenBytes(inner)
	}
	return 16
}

func arm64VListTokenBytes(inner string) int {
	total := 0
	for reg := range strings.SplitSeq(inner, ",") {
		reg = strings.TrimSpace(reg)
		switch {
		case strings.HasSuffix(reg, ".B8"), strings.HasSuffix(reg, ".H4"), strings.HasSuffix(reg, ".S2"), strings.HasSuffix(reg, ".D1"):
			total += 8
		default:
			total += 16
		}
	}
	return total
}

func (v *asmFuncVerifier) trackRegisterWipes(op string, ops []string) {
	if len(ops) == 0 {
		return
	}
	if v.arch == "amd64" {
		v.trackAMD64Wipes(op, ops)
		return
	}
	v.trackARM64Wipes(op, ops)
}

func (v *asmFuncVerifier) trackAMD64Wipes(op string, ops []string) {
	dst := ops[len(ops)-1]
	// Detect explicit vector register zeroing: PXOR Xn, Xn or VPXOR Yn, Yn, Yn.
	if isAMD64VecZeroOp(op, ops) && v.updateAMD64VReg(dst, false) {
		return
	}
	// Detect explicit GP zeroing: XORQ R, R or XORL R, R.
	if isAMD64GPZeroOp(op, ops) {
		delete(v.dirtySecGPs, dst)
		delete(v.ptrs, dst)
		return
	}
	// Mark written vector registers dirty.
	if v.updateAMD64VReg(dst, true) {
		return
	}
	// Mark GP registers dirty when loaded from secret memory or modified by MULQ / ALU on secret data.
	if op == "MULQ" {
		v.dirtySecGPs["AX"] = true
		v.dirtySecGPs["DX"] = true
		return
	}
	v.markDirtyGPFromSrcs(dst, ops[:len(ops)-1])
}

func isAMD64VecZeroOp(op string, ops []string) bool {
	if op == "PXOR" {
		return len(ops) == 2 && ops[0] == ops[1]
	}
	if op == "VPXOR" {
		return len(ops) == 3 && ops[0] == ops[1] && ops[1] == ops[2]
	}
	return false
}

func isAMD64GPZeroOp(op string, ops []string) bool {
	return (op == "XORQ" || op == "XORL") && len(ops) == 2 && ops[0] == ops[1]
}

func (v *asmFuncVerifier) updateAMD64VReg(dst string, dirty bool) bool {
	m := asmVRegAmdRe.FindStringSubmatch(dst)
	if m == nil {
		return false
	}
	idx, _ := strconv.Atoi(m[1])
	if dirty {
		v.dirtyVRegs[idx] = true
	} else {
		delete(v.dirtyVRegs, idx)
	}
	if idx == 15 {
		v.dirtyX15 = dirty
	}
	if strings.HasPrefix(dst, "Y") {
		v.touchedYMM = true
		v.sawVZero = false
	}
	return true
}

func (v *asmFuncVerifier) trackARM64Wipes(op string, ops []string) {
	// Detect explicit vector zeroing: VEOR Vn.B16, Vn.B16, Vn.B16.
	if isARM64VecZeroOp(op, ops) {
		if m := asmVRegArmRe.FindStringSubmatch(ops[2]); m != nil {
			idx, _ := strconv.Atoi(m[1])
			delete(v.dirtyVRegs, idx)
			return
		}
	}
	// Detect explicit GP zeroing: MOVD ZR, Rn or MOVD $0, Rn.
	if isARM64GPZeroOp(op, ops) {
		delete(v.dirtySecGPs, ops[1])
		delete(v.ptrs, ops[1])
		return
	}
	// Mark destination vector registers dirty (VLD1/VLD2 [V0.B16, V1.B16] or arithmetic dst).
	if isARM64VLoadOp(op) && len(ops) >= 2 {
		markArm64VListDirty(ops[len(ops)-1], v.dirtyVRegs)
		return
	}
	dst := ops[len(ops)-1]
	if !isARM64VStoreOp(op) {
		if m := asmVRegArmRe.FindStringSubmatch(dst); m != nil {
			idx, _ := strconv.Atoi(m[1])
			v.dirtyVRegs[idx] = true
			return
		}
	}
	v.markDirtyGPFromSrcs(dst, ops[:len(ops)-1])
}

func isARM64VecZeroOp(op string, ops []string) bool {
	return op == "VEOR" && len(ops) == 3 && ops[0] == ops[1] && ops[1] == ops[2]
}

func isARM64GPZeroOp(op string, ops []string) bool {
	return op == "MOVD" && len(ops) == 2 && (ops[0] == "ZR" || ops[0] == "$0") && isGPReg("arm64", ops[1])
}

func isARM64VLoadOp(op string) bool {
	return strings.HasPrefix(op, "VLD1") || strings.HasPrefix(op, "VLD2")
}

func isARM64VStoreOp(op string) bool {
	return strings.HasPrefix(op, "VST1") || strings.HasPrefix(op, "VST2")
}

func (v *asmFuncVerifier) markDirtyGPFromSrcs(dst string, srcs []string) {
	if asmMemRe.MatchString(dst) {
		return
	}
	reg, ok := canonGPReg(v.arch, dst)
	if !ok {
		return
	}
	if _, isPtr := v.ptrs[reg]; isPtr {
		return
	}
	if v.srcHasSecret(srcs) {
		v.dirtySecGPs[reg] = true
	}
}

func markArm64VListDirty(operand string, dirty map[int]bool) {
	inner := strings.TrimSuffix(strings.TrimPrefix(operand, "["), "]")
	for tok := range strings.SplitSeq(inner, ",") {
		if m := asmVRegArmRe.FindStringSubmatch(strings.TrimSpace(tok)); m != nil {
			idx, _ := strconv.Atoi(m[1])
			dirty[idx] = true
		}
	}
}

func (v *asmFuncVerifier) srcHasSecret(srcs []string) bool {
	for _, s := range srcs {
		if v.dirtySecGPs[s] || asmMemRe.MatchString(s) {
			return true
		}
		if reg, ok := canonGPReg(v.arch, s); ok && v.dirtySecGPs[reg] {
			return true
		}
		if idx, ok := v.vecRegIdx(s); ok && v.dirtyVRegs[idx] {
			return true
		}
	}
	return false
}

func (v *asmFuncVerifier) vecRegIdx(tok string) (int, bool) {
	re := asmVRegArmRe
	if v.arch == "amd64" {
		re = asmVRegAmdRe
	}
	m := re.FindStringSubmatch(tok)
	if m == nil {
		return 0, false
	}
	idx, err := strconv.Atoi(m[1])
	return idx, err == nil
}

var amd64SubRegCanon = map[string]string{
	"AX": "AX", "AL": "AX", "AH": "AX",
	"BX": "BX", "BL": "BX", "BH": "BX",
	"CX": "CX", "CL": "CX", "CH": "CX",
	"DX": "DX", "DL": "DX", "DH": "DX",
	"SI": "SI", "SIL": "SI",
	"DI": "DI", "DIL": "DI",
	"R8": "R8", "R8L": "R8", "R8W": "R8", "R8B": "R8",
	"R9": "R9", "R9L": "R9", "R9W": "R9", "R9B": "R9",
	"R10": "R10", "R10L": "R10", "R10W": "R10", "R10B": "R10",
	"R11": "R11", "R11L": "R11", "R11W": "R11", "R11B": "R11",
	"R12": "R12", "R12L": "R12", "R12W": "R12", "R12B": "R12",
	"R13": "R13", "R13L": "R13", "R13W": "R13", "R13B": "R13",
	"R15": "R15", "R15L": "R15", "R15W": "R15", "R15B": "R15",
}

func canonGPReg(arch, tok string) (string, bool) {
	if arch == "amd64" {
		reg, ok := amd64SubRegCanon[tok]
		return reg, ok
	}
	if isGPReg(arch, tok) {
		return tok, true
	}
	return "", false
}

func isGPReg(arch, tok string) bool {
	if arch == "amd64" {
		switch tok {
		case "AX", "BX", "CX", "DX", "SI", "DI", "R8", "R9", "R10", "R11", "R12", "R13", "R15":
			return true
		}
		return false
	}
	if strings.HasPrefix(tok, "R") && len(tok) >= 2 {
		n, err := strconv.Atoi(tok[1:])
		return err == nil && n >= 0 && n <= 27
	}
	return false
}
