package audit

import (
	"context"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
)

type asmStubParam struct {
	name     string
	fpOff    int
	argBytes int
	bufBytes int // >0 for fixed-array pointer params (*[N]T, *[N][M]T)
}

type asmGoStub struct {
	name      string
	argsBytes int
	params    []asmStubParam
}

type asmPtrBound struct {
	kind    string
	baseOff int
	limit   int
}

var (
	asmDataOrGloblStartRe = regexp.MustCompile(`^(?:DATA|GLOBL)\b`)
	asmDataRe             = regexp.MustCompile(`^DATA\s+·[A-Za-z0-9_<>]+(?:\+\d+)?\(SB\)/[1248]\s*,\s*\$(?:-?(?:0x[0-9a-fA-F]+|\d+))$`)
	asmGlobRe             = regexp.MustCompile(`^GLOBL\s+·([A-Za-z0-9_<>]+)\(SB\)\s*,\s*([A-Z0-9_|]+(?:\s*\|\s*[A-Z0-9_]+)*)\s*,\s*\$(\d+)$`)
	asmTextStartRe        = regexp.MustCompile(`^TEXT\b`)
	asmTextRe             = regexp.MustCompile(`^TEXT\s+·([A-Za-z0-9_]+)\(SB\)\s*,\s*([^,]+)\s*,\s*\$(\d+)-(\d+)$`)
	asmFPRe               = regexp.MustCompile(`^([A-Za-z0-9_]+)\+(\d+)\(FP\)$`)
	asmMemRe              = regexp.MustCompile(`^(-?\d+)?\(([A-Z0-9]+)\)$`)
	asmSBRefRe            = regexp.MustCompile(`^\$?·([A-Za-z0-9_<>]+)(?:\+(\d+))?\(SB\)$`)
	asmImmRe              = regexp.MustCompile(`^\$(-?(?:0x[0-9a-fA-F]+|\d+))$`)
	asmVRegAmdRe          = regexp.MustCompile(`^[XY](\d+)$`)
	asmVRegArmRe          = regexp.MustCompile(`^[VFQ](\d+)(?:\.[A-Z0-9\[\]]+)?$`)
	asmBranchOps          = map[string]bool{
		"JMP": true, "JE": true, "JNE": true, "JEQ": true, "JLT": true, "JLE": true,
		"JGT": true, "JGE": true, "JB": true, "JBE": true, "JA": true, "JAE": true,
		"JC": true, "JNC": true, "JS": true, "JNS": true, "JZ": true, "JNZ": true,
		"JCS": true, "JCC": true, "JHI": true, "JLS": true, "JMI": true, "JPL": true,
		"JO": true, "JNO": true, "JP": true, "JNP": true, "JPS": true, "JPC": true,
		"JVS": true, "JVC": true, "JCXZ": true, "JECXZ": true, "JRCXZ": true,
		"LOOP": true, "LOOPE": true, "LOOPNE": true,
		"CALL": true, "B": true, "BL": true, "BLR": true, "BR": true,
		"CBZ": true, "CBNZ": true, "CBZW": true, "CBNZW": true, "TBZ": true, "TBNZ": true,
	}
	asmDivOps = map[string]bool{
		"DIVB": true, "DIVW": true, "DIVL": true, "DIVQ": true,
		"IDIVB": true, "IDIVW": true, "IDIVL": true, "IDIVQ": true,
		"SDIV": true, "UDIV": true, "SDIVW": true, "UDIVW": true,
	}
	asmRawDataOps = map[string]bool{
		"BYTE": true, "WORD": true, "LONG": true, "QUAD": true,
	}
	asmAllowedOpsAMD64 = map[string]bool{
		"ADCQ": true, "ADDQ": true, "AESENC": true, "ANDQ": true, "LEAQ": true,
		"MOVO": true, "MOVOU": true, "MOVQ": true, "MOVWLSX": true, "MULQ": true,
		"ORQ": true, "PXOR": true, "RET": true, "SHLQ": true, "SHRQ": true,
		"VEXTRACTI128": true, "VMOVD": true, "VMOVDQA": true, "VMOVDQU": true, "VMOVQ": true,
		"VPADDD": true, "VPADDW": true, "VPANDN": true, "VPBLENDD": true, "VPBLENDW": true,
		"VPBROADCASTD": true, "VPBROADCASTQ": true, "VPBROADCASTW": true,
		"VPMOVSXWD": true, "VPMULDQ": true, "VPMULHW": true, "VPMULLD": true, "VPMULLW": true,
		"VPOR": true, "VPSHUFB": true, "VPSLLQ": true, "VPSRAW": true, "VPSRLQ": true,
		"VPSUBD": true, "VPSUBQ": true, "VPSUBW": true, "VPXOR": true,
		"VZEROUPPER": true, "XORQ": true,
	}
	asmAllowedOpsARM64 = map[string]bool{
		"ADC": true, "ADD": true, "ADDS": true, "AESE": true, "AESMC": true,
		"AND": true, "FMOVD": true, "LSL": true, "LSR": true, "MOVD": true,
		"MOVH": true, "MUL": true, "ORR": true, "RET": true, "UMULH": true,
		"VADD": true, "VBCAX": true, "VDUP": true, "VEOR": true, "VEOR3": true,
		"VLD1": true, "VLD1.P": true, "VLD1R": true, "VLD1R.P": true, "VLD2": true,
		"VMOV": true, "VMUL": true, "VORR": true, "VRAX1": true, "VSHRN": true,
		"VSHRN2": true, "VSMULL": true, "VSMULL2": true, "VSSHLL": true, "VSSHLL2": true,
		"VST1": true, "VST1.P": true, "VST2": true, "VSUB": true, "VXAR": true,
	}
)

// CheckAsmSafety statically verifies memory bounds, ABI register preservation,
// branch/division freedom, and secret register wiping across every Plan 9 .s assembly
// file in the three production modules (root, conservative, exp), regardless of build tags.
func CheckAsmSafety(ctx context.Context, repoRoot string) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	cleanRoot := filepath.Clean(repoRoot)
	var asmFiles []string
	err := filepath.WalkDir(cleanRoot, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if d.IsDir() {
			return skipNonProdDir(cleanRoot, path, d.Name())
		}
		if strings.HasSuffix(d.Name(), ".s") {
			asmFiles = append(asmFiles, path)
		}
		return nil
	})
	if err != nil {
		return err
	}
	sort.Strings(asmFiles)
	if len(asmFiles) == 0 {
		return fmt.Errorf("ctaudit asm-safety: no .s files found under %s", cleanRoot)
	}
	dirStubs := make(map[string]map[string]asmGoStub)
	for _, path := range asmFiles {
		dir := filepath.Dir(path)
		stubs, ok := dirStubs[dir]
		if !ok {
			stubs, err = parseGoAsmStubsInDir(dir)
			if err != nil {
				return fmt.Errorf("ctaudit asm-safety: parse Go stubs in %s: %w", dir, err)
			}
			dirStubs[dir] = stubs
		}
		if err := auditAsmFile(cleanRoot, path, stubs); err != nil {
			return err
		}
	}
	return nil
}

func parseGoAsmStubsInDir(dir string) (map[string]asmGoStub, error) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, err
	}
	fset := token.NewFileSet()
	stubs := make(map[string]asmGoStub)
	for _, e := range entries {
		if e.IsDir() || !strings.HasSuffix(e.Name(), ".go") || strings.HasSuffix(e.Name(), "_test.go") {
			continue
		}
		if err := collectGoAsmStubsInFile(fset, filepath.Join(dir, e.Name()), stubs); err != nil {
			return nil, err
		}
	}
	return stubs, nil
}

func collectGoAsmStubsInFile(fset *token.FileSet, path string, stubs map[string]asmGoStub) error {
	f, err := parser.ParseFile(fset, path, nil, 0)
	if err != nil {
		return err
	}
	base := filepath.Base(path)
	for _, decl := range f.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Body != nil || fn.Recv != nil {
			continue
		}
		stub, err := buildAsmGoStub(fn)
		if err != nil {
			return fmt.Errorf("%s.%s: %w", base, fn.Name.Name, err)
		}
		stubs[fn.Name.Name] = stub
	}
	return nil
}

func buildAsmGoStub(fn *ast.FuncDecl) (asmGoStub, error) {
	stub := asmGoStub{name: fn.Name.Name}
	off := 0
	if fn.Type.Params == nil {
		return stub, nil
	}
	for _, field := range fn.Type.Params.List {
		sz, align, bufBytes, err := goTypeABI0Size(field.Type)
		if err != nil {
			return stub, err
		}
		names := field.Names
		if len(names) == 0 {
			names = []*ast.Ident{{Name: "_"}}
		}
		for _, id := range names {
			if align > 1 && off%align != 0 {
				off += align - (off % align)
			}
			stub.params = append(stub.params, asmStubParam{
				name:     id.Name,
				fpOff:    off,
				argBytes: sz,
				bufBytes: bufBytes,
			})
			off += sz
		}
	}
	stub.argsBytes = off
	return stub, nil
}

func goTypeABI0Size(expr ast.Expr) (argBytes, align, bufBytes int, err error) {
	switch t := expr.(type) {
	case *ast.StarExpr:
		elemBytes, err := goPointeeByteSize(t.X)
		if err != nil {
			return 0, 0, 0, err
		}
		return 8, 8, elemBytes, nil
	case *ast.Ident:
		sz, ok := scalarByteSize(t.Name)
		if !ok {
			return 0, 0, 0, fmt.Errorf("unsupported asm param type %s", t.Name)
		}
		return sz, sz, 0, nil
	default:
		return 0, 0, 0, fmt.Errorf("unsupported asm param AST %T", expr)
	}
}

func goPointeeByteSize(expr ast.Expr) (int, error) {
	switch t := expr.(type) {
	case *ast.ArrayType:
		lit, ok := t.Len.(*ast.BasicLit)
		if !ok || lit.Kind != token.INT {
			return 0, fmt.Errorf("non-constant array length in asm pointer param")
		}
		n, err := strconv.Atoi(lit.Value)
		if err != nil || n <= 0 {
			return 0, fmt.Errorf("invalid array length %q", lit.Value)
		}
		elemSz, err := goPointeeByteSize(t.Elt)
		if err != nil {
			return 0, err
		}
		return n * elemSz, nil
	case *ast.Ident:
		sz, ok := scalarByteSize(t.Name)
		if !ok {
			return 0, fmt.Errorf("unsupported pointee element type %s", t.Name)
		}
		return sz, nil
	default:
		return 0, fmt.Errorf("unsupported pointee AST %T", expr)
	}
}

func scalarByteSize(name string) (int, bool) {
	switch name {
	case "byte", "uint8", "int8", "bool":
		return 1, true
	case "uint16", "int16":
		return 2, true
	case "uint32", "int32":
		return 4, true
	case "uint64", "int64":
		return 8, true
	default:
		return 0, false
	}
}

type asmFileAuditor struct {
	rel       string
	arch      string
	stubs     map[string]asmGoStub
	rodata    map[string]int
	cur       *asmFuncVerifier
	textCount int
}

func auditAsmFile(cleanRoot, path string, stubs map[string]asmGoStub) error {
	rel, err := filepath.Rel(cleanRoot, path)
	if err != nil {
		return err
	}
	rel = filepath.ToSlash(rel)
	arch, err := inferAsmArch(rel)
	if err != nil {
		return err
	}
	raw, err := os.ReadFile(path) //nolint:gosec // audited repo path
	if err != nil {
		return err
	}
	lines := strings.Split(string(raw), "\n")
	auditor := asmFileAuditor{
		rel:    rel,
		arch:   arch,
		stubs:  stubs,
		rodata: collectAsmRodata(lines),
	}
	for idx, line := range lines {
		if err := auditor.processLine(idx+1, line); err != nil {
			return err
		}
	}
	return auditor.finish()
}

func collectAsmRodata(lines []string) map[string]int {
	rodata := make(map[string]int)
	for _, line := range lines {
		m := asmGlobRe.FindStringSubmatch(stripAsmLine(line))
		if m == nil || !strings.Contains(m[2], "RODATA") {
			continue
		}
		sz, _ := strconv.Atoi(m[3])
		rodata[m[1]] = sz
	}
	return rodata
}

func isDataOrGloblLine(s string) bool {
	if asmDataRe.MatchString(s) {
		return true
	}
	m := asmGlobRe.FindStringSubmatch(s)
	return m != nil && strings.Contains(m[2], "RODATA")
}

func (a *asmFileAuditor) processLine(lineNo int, line string) error {
	if strings.Contains(line, "/*") || strings.Contains(line, "*/") {
		return fmt.Errorf("ctaudit asm-safety: %s:%d contains forbidden C block comment delimiter", a.rel, lineNo)
	}
	s := stripAsmLine(line)
	if s == "" {
		return nil
	}
	if strings.Contains(s, ";") {
		return fmt.Errorf("ctaudit asm-safety: %s:%d contains forbidden ';' statement separator: %s", a.rel, lineNo, s)
	}
	if handled, err := a.checkDirectiveLine(lineNo, s); handled || err != nil {
		return err
	}
	if a.cur == nil {
		return fmt.Errorf("ctaudit asm-safety: %s:%d instruction outside TEXT: %s", a.rel, lineNo, s)
	}
	return a.cur.step(lineNo, s)
}

func (a *asmFileAuditor) checkDirectiveLine(lineNo int, s string) (bool, error) {
	if strings.HasPrefix(s, "#") {
		if s != `#include "textflag.h"` {
			return true, fmt.Errorf("ctaudit asm-safety: %s:%d contains forbidden preprocessor directive: %s", a.rel, lineNo, s)
		}
		return true, nil
	}
	if isDataOrGloblLine(s) {
		return true, nil
	}
	if asmDataOrGloblStartRe.MatchString(s) {
		return true, fmt.Errorf("ctaudit asm-safety: %s:%d malformed or disallowed DATA/GLOBL directive: %s", a.rel, lineNo, s)
	}
	if asmTextStartRe.MatchString(s) {
		m := asmTextRe.FindStringSubmatch(s)
		if m == nil {
			return true, fmt.Errorf("ctaudit asm-safety: %s:%d malformed or disallowed TEXT header: %s", a.rel, lineNo, s)
		}
		return true, a.startFunc(lineNo, m)
	}
	return false, nil
}

func (a *asmFileAuditor) startFunc(lineNo int, m []string) error {
	if a.cur != nil {
		if err := a.cur.finalize(); err != nil {
			return err
		}
	}
	a.textCount++
	cur, err := a.newFuncVerifier(lineNo, m)
	if err != nil {
		return err
	}
	a.cur = cur
	return nil
}

func (a *asmFileAuditor) finish() error {
	if a.cur != nil {
		if err := a.cur.finalize(); err != nil {
			return err
		}
	}
	if a.textCount == 0 {
		return fmt.Errorf("ctaudit asm-safety: %s contains no TEXT functions", a.rel)
	}
	return nil
}

func (a *asmFileAuditor) newFuncVerifier(lineNo int, m []string) (*asmFuncVerifier, error) {
	name := m[1]
	flags := m[2]
	frame, _ := strconv.Atoi(m[3])
	args, _ := strconv.Atoi(m[4])
	if !strings.Contains(flags, "NOSPLIT") {
		return nil, fmt.Errorf("ctaudit asm-safety: %s:%d %s missing NOSPLIT", a.rel, lineNo, name)
	}
	stub, ok := a.stubs[name]
	if !ok {
		return nil, fmt.Errorf("ctaudit asm-safety: %s:%d %s has no matching Go stub declaration", a.rel, lineNo, name)
	}
	if args != stub.argsBytes {
		return nil, fmt.Errorf("ctaudit asm-safety: %s:%d %s declares $%d-%d but Go stub requires %d arg bytes", a.rel, lineNo, name, frame, args, stub.argsBytes)
	}
	return &asmFuncVerifier{
		rel:         a.rel,
		arch:        a.arch,
		name:        name,
		frameSize:   frame,
		argsSize:    args,
		stub:        stub,
		rodata:      a.rodata,
		ptrs:        make(map[string]asmPtrBound),
		dirtyVRegs:  make(map[int]bool),
		dirtySecGPs: make(map[string]bool),
	}, nil
}

func inferAsmArch(rel string) (string, error) {
	switch {
	case strings.Contains(rel, "_amd64"):
		return "amd64", nil
	case strings.Contains(rel, "_arm64"):
		return "arm64", nil
	default:
		return "", fmt.Errorf("ctaudit asm-safety: cannot infer architecture from %s", rel)
	}
}

func stripAsmLine(line string) string {
	if i := strings.Index(line, "//"); i >= 0 {
		line = line[:i]
	}
	return strings.TrimSpace(line)
}

type asmFuncVerifier struct {
	rel         string
	arch        string
	name        string
	frameSize   int
	argsSize    int
	stub        asmGoStub
	rodata      map[string]int
	ptrs        map[string]asmPtrBound
	dirtyVRegs  map[int]bool
	dirtySecGPs map[string]bool
	touchedYMM  bool
	sawVZero    bool
	sawRet      bool
	dirtyX15    bool
}

func (v *asmFuncVerifier) isAllowedOp(op string) bool {
	if v.arch == "amd64" {
		return asmAllowedOpsAMD64[op]
	}
	return asmAllowedOpsARM64[op]
}

func (v *asmFuncVerifier) validateOpcode(lineNo int, op string) error {
	if asmBranchOps[op] || strings.HasPrefix(op, "B.") {
		return fmt.Errorf("ctaudit asm-safety: %s:%d %s contains forbidden branch/call %s", v.rel, lineNo, v.name, op)
	}
	if asmDivOps[op] {
		return fmt.Errorf("ctaudit asm-safety: %s:%d %s contains forbidden division %s", v.rel, lineNo, v.name, op)
	}
	if asmRawDataOps[op] {
		return fmt.Errorf("ctaudit asm-safety: %s:%d %s contains forbidden raw machine-code directive %s", v.rel, lineNo, v.name, op)
	}
	if !v.isAllowedOp(op) {
		return fmt.Errorf("ctaudit asm-safety: %s:%d %s contains unallowed %s opcode %s", v.rel, lineNo, v.name, v.arch, op)
	}
	return nil
}

func (v *asmFuncVerifier) handleRet(lineNo int, rest string) error {
	if rest != "" {
		return fmt.Errorf("ctaudit asm-safety: %s:%d %s RET must not have operands: %s", v.rel, lineNo, v.name, rest)
	}
	if err := v.checkAMD64RetState(); err != nil {
		return err
	}
	if err := v.checkDirtyRegs(); err != nil {
		return err
	}
	v.sawRet = true
	return nil
}

func (v *asmFuncVerifier) step(lineNo int, line string) error {
	if v.sawRet {
		return fmt.Errorf("ctaudit asm-safety: %s:%d %s contains unreachable instruction after RET: %s", v.rel, lineNo, v.name, line)
	}
	if strings.Contains(line, ":") {
		return fmt.Errorf("ctaudit asm-safety: %s:%d %s contains branch label %q (straight-line required)", v.rel, lineNo, v.name, line)
	}
	op, rest := splitAsmOp(line)
	if err := v.validateOpcode(lineNo, op); err != nil {
		return err
	}
	if op == "RET" {
		return v.handleRet(lineNo, rest)
	}
	if op == "VZEROUPPER" {
		if rest != "" {
			return fmt.Errorf("ctaudit asm-safety: %s:%d %s VZEROUPPER must not have operands: %s", v.rel, lineNo, v.name, rest)
		}
		v.sawVZero = true
		return nil
	}
	inst := asmInst{lineNo: lineNo, op: op, ops: splitAsmOperands(rest)}
	if err := v.checkReservedDst(inst); err != nil {
		return err
	}
	if err := v.checkMemoryAndProvenance(inst); err != nil {
		return err
	}
	v.trackRegisterWipes(inst.op, inst.ops)
	return nil
}

func (v *asmFuncVerifier) finalize() error {
	if !v.sawRet {
		return fmt.Errorf("ctaudit asm-safety: %s %s missing RET", v.rel, v.name)
	}
	return nil
}

func (v *asmFuncVerifier) checkAMD64RetState() error {
	if v.arch != "amd64" {
		return nil
	}
	if v.touchedYMM && !v.sawVZero {
		return fmt.Errorf("ctaudit asm-safety: %s %s touched YMM registers without VZEROUPPER before RET", v.rel, v.name)
	}
	if v.dirtyX15 {
		return fmt.Errorf("ctaudit asm-safety: %s %s left Go zero register X15 non-zero at RET", v.rel, v.name)
	}
	return nil
}

func (v *asmFuncVerifier) checkDirtyRegs() error {
	if len(v.dirtyVRegs) > 0 {
		return fmt.Errorf("ctaudit asm-safety: %s %s left dirty vector register(s) at RET: %v", v.rel, v.name, sortedIntKeys(v.dirtyVRegs))
	}
	if len(v.dirtySecGPs) > 0 {
		return fmt.Errorf("ctaudit asm-safety: %s %s left secret-bearing GP register(s) unwiped at RET: %s", v.rel, v.name, strings.Join(sortedStringKeys(v.dirtySecGPs), ", "))
	}
	return nil
}

func sortedIntKeys(m map[int]bool) []int {
	keys := make([]int, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Ints(keys)
	return keys
}

func sortedStringKeys(m map[string]bool) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}

func splitAsmOp(line string) (string, string) {
	idx := strings.IndexAny(line, " \t")
	if idx < 0 {
		return line, ""
	}
	return line[:idx], strings.TrimSpace(line[idx+1:])
}

func splitAsmOperands(rest string) []string {
	if rest == "" {
		return nil
	}
	var out []string
	depth := 0
	start := 0
	for i := 0; i < len(rest); i++ {
		switch rest[i] {
		case '(', '[':
			depth++
		case ')', ']':
			depth--
		case ',':
			if depth == 0 {
				out = append(out, strings.TrimSpace(rest[start:i]))
				start = i + 1
			}
		}
	}
	out = append(out, strings.TrimSpace(rest[start:]))
	return out
}
