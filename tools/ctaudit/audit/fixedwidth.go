package audit

import (
	"context"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"regexp"
	"strconv"
	"strings"

	"golang.org/x/tools/go/packages"
)

var (
	hex64Re         = regexp.MustCompile(`^[0-9a-f]{64}$`)
	katAllowRe      = regexp.MustCompile(`(?i)(rfc|nist|iso|fips|acvp|openssh|libntruprime|pqclean|pqcp|pqc-hqc|ietf|draft-)`)
	katDenyOfficial = regexp.MustCompile(`(?i)(cleanroom|self-generated)`)
)

// CheckFixedWidth enforces PQClean fixed-width integer discipline in cryptographic kernels
// across amd64, arm64, purego, and goexperiment.simd using go/packages + go/types:
// bans platform-width int/uint/uintptr (including type aliases) in struct fields, array elements,
// ^0/^int/^uint/^uintptr masks, and //ct:strict params, returns, local vars, and data casts.
func CheckFixedWidth(ctx context.Context, repoRoot string, pkgPatterns []string) error {
	targets := []bceTarget{
		{goarch: "amd64"},
		{goarch: "arm64"},
		{goarch: "amd64", tags: "purego"},
		{goarch: "amd64", goexp: "simd"},
		{goarch: "arm64", goexp: "simd"},
	}
	for _, tgt := range targets {
		if err := checkFixedWidthTarget(ctx, repoRoot, pkgPatterns, tgt); err != nil {
			return err
		}
	}
	return nil
}

func checkFixedWidthTarget(ctx context.Context, repoRoot string, pkgPatterns []string, tgt bceTarget) error {
	cfg := &packages.Config{
		Context: ctx,
		Mode:    packages.NeedName | packages.NeedFiles | packages.NeedSyntax | packages.NeedTypes | packages.NeedTypesInfo,
		Dir:     repoRoot,
		Env:     tgt.env(),
	}
	if tgt.tags != "" {
		cfg.BuildFlags = []string{"-tags=" + tgt.tags}
	}
	pkgs, err := packages.Load(cfg, pkgPatterns...) //nolint:contextcheck // ctx passed via packages.Config.Context
	if err != nil {
		return fmt.Errorf("ctaudit fixedwidth load (%s): %w", tgt.label(), err)
	}
	for _, pkg := range pkgs {
		if len(pkg.Errors) > 0 {
			return fmt.Errorf("ctaudit fixedwidth pkg %s (%s): %w", pkg.PkgPath, tgt.label(), pkg.Errors[0])
		}
		if err := checkPkgFixedWidth(pkg); err != nil {
			return fmt.Errorf("(%s) %w", tgt.label(), err)
		}
	}
	return nil
}

func checkPkgFixedWidth(pkg *packages.Package) error {
	if err := checkPkgNoUintptr(pkg); err != nil {
		return err
	}
	for _, file := range pkg.Syntax {
		fileName := pkg.Fset.File(file.Pos()).Name()
		structNames := collectNamedStructTypes(file)
		var badErr error
		ast.Inspect(file, func(n ast.Node) bool {
			if badErr != nil || n == nil {
				return false
			}
			badErr = inspectFixedWidthNode(pkg, fileName, n, structNames)
			return badErr == nil
		})
		if badErr != nil {
			return badErr
		}
	}
	return nil
}

// checkPkgNoUintptr bans uintptr expressions, conversions, aliases, and declarations anywhere
// in audited packages (both strict and non-strict functions).
func checkPkgNoUintptr(pkg *packages.Package) error {
	for expr, tv := range pkg.TypesInfo.Types {
		if tv.Type != nil && platformWidthType(tv.Type) == "uintptr" {
			pos := pkg.Fset.Position(expr.Pos())
			return fmt.Errorf("ctaudit fixedwidth: forbidden uintptr expression at %s:%d", pos.Filename, pos.Line)
		}
	}
	for id, obj := range pkg.TypesInfo.Defs {
		if obj != nil && obj.Type() != nil && platformWidthType(obj.Type()) == "uintptr" {
			pos := pkg.Fset.Position(id.Pos())
			return fmt.Errorf("ctaudit fixedwidth: forbidden uintptr declaration %q at %s:%d", id.Name, pos.Filename, pos.Line)
		}
	}
	return nil
}

func collectNamedStructTypes(file *ast.File) map[*ast.StructType]string {
	names := make(map[*ast.StructType]string)
	ast.Inspect(file, func(n ast.Node) bool {
		ts, ok := n.(*ast.TypeSpec)
		if !ok {
			return true
		}
		if st, ok := ts.Type.(*ast.StructType); ok && ts.Name != nil {
			names[st] = ts.Name.Name
		}
		return true
	})
	return names
}

func inspectFixedWidthNode(pkg *packages.Package, file string, n ast.Node, structNames map[*ast.StructType]string) error {
	switch node := n.(type) {
	case *ast.ArrayType:
		if name := platformWidthResolvedName(pkg.TypesInfo, node.Elt); name != "" {
			return fmt.Errorf("ctaudit fixedwidth: platform-width element type %s at %s:%d", name, file, pkg.Fset.Position(node.Pos()).Line)
		}
	case *ast.StructType:
		return checkStructFieldsFixedWidth(pkg, file, node, structNames[node])
	case *ast.UnaryExpr:
		return checkZeroMaskExpr(pkg, file, node)
	case *ast.FuncDecl:
		if node.Doc != nil && docContains(node.Doc, "//ct:strict") {
			return checkStrictFuncFixedWidth(pkg, file, node)
		}
	}
	return nil
}

func checkStructFieldsFixedWidth(pkg *packages.Package, file string, st *ast.StructType, structName string) error {
	if st.Fields == nil {
		return nil
	}
	for _, f := range st.Fields.List {
		name := platformWidthResolvedName(pkg.TypesInfo, f.Type)
		if name == "uintptr" {
			return fmt.Errorf("ctaudit fixedwidth: platform-width struct field %s at %s:%d", name, file, pkg.Fset.Position(f.Pos()).Line)
		}
		if (name == "int" || name == "uint") && !isCursorField(structName, f.Names) && !isSignerHash(pkg, structName, f) {
			return fmt.Errorf("ctaudit fixedwidth: platform-width struct field %s in %s at %s:%d", name, structName, file, pkg.Fset.Position(f.Pos()).Line)
		}
	}
	return nil
}

// Ed448 accepts only zero for the standard signer's crypto.Hash identifier.
// It is not an input to the arithmetic kernel.
func isSignerHash(pkg *packages.Package, name string, f *ast.Field) bool {
	return pkg.PkgPath == "gosuda.org/pqc/curve/ed448" && name == "SignerOptions" &&
		len(f.Names) == 1 && f.Names[0].Name == "Hash" && pkg.TypesInfo.TypeOf(f.Type).String() == "crypto.Hash"
}

func isCursorField(structName string, names []*ast.Ident) bool {
	if len(names) == 0 {
		return false
	}
	allowed := allowedCursorFieldsForStruct(structName)
	if allowed == nil {
		return false
	}
	for _, id := range names {
		if !allowed[id.Name] {
			return false
		}
	}
	return true
}

func allowedCursorFieldsForStruct(structName string) map[string]bool {
	switch structName {
	case "Sponge", "State4x", "Sponge4x":
		return map[string]bool{"pos": true, "rate": true}
	case "PublicKey", "PrivateKey":
		return map[string]bool{"rawLen": true, "dkLen": true, "skLen": true}
	case "wots4xState":
		return map[string]bool{"n": true}
	case "ggmTree", "ggmCtx", "treeOpen":
		return map[string]bool{"depth": true, "sec": true, "comLen": true, "tIdx": true, "hidden": true}
	case "bitWriter", "bitReader":
		return map[string]bool{"bitPos": true, "maxBits": true}
	case "p3EntryArgs", "linSys", "colShiftTarget":
		return map[string]bool{"a": true, "b": true, "m": true, "cols": true, "stride": true, "totalCols": true}
	case "paramSpec", "Parameters":
		return map[string]bool{
			"k": true, "l": true, "n": true, "h": true, "d": true, "hp": true, "a": true, "m": true, "o": true, "v": true,
			"keyBytes": true, "blocks": true, "rounds": true, "ksSBoxes": true,
			"p": true, "q": true, "w": true, "q12": true, "t": true, "mt": true, "ls": true,
			"n1": true, "n2": true, "rmMult": true, "delta": true, "wr": true, "we": true,
			"dBits": true, "extBits": true, "levels": true, "otsLen": true, "fullH": true, "layers": true, "treeH": true, "idxBytes": true,
			"lenS": true, "lenSeedSE": true, "lenZ": true, "lenMu": true, "lenSalt": true, "lenPKH": true, "lenSS": true,
			"c1Bytes": true, "c2Bytes": true, "rqBytes": true, "roundedBytes": true, "smallBytes": true,
			"vecBytes": true, "vecWords": true, "vBytes": true, "pkRowBytes": true, "cbitsBytes": true,
			"pkBytes": true, "ctBytes": true, "skBytes": true, "seedBytes": true,
			"eta1": true, "du": true, "dv": true, "tau": true, "omega": true,
			"pkSize": true, "ctSize": true, "dkSize": true, "dkPKELen": true, "skSize": true, "sigSize": true,
			"ctildeBytes": true, "polyEtaBytes": true, "polyZBytes": true, "polyW1Bytes": true,
			"pqPKSize": true, "pqCTSize": true, "ecdhSize": true, "ecSize": true, "encSeedSize": true, "seedSize": true,
		}
	default:
		return nil
	}
}

func checkZeroMaskExpr(pkg *packages.Package, file string, node *ast.UnaryExpr) error {
	if node.Op != token.XOR {
		return nil
	}
	inner := node.X
	for {
		pe, ok := inner.(*ast.ParenExpr)
		if !ok {
			break
		}
		inner = pe.X
	}
	if lit, ok := inner.(*ast.BasicLit); ok && lit.Kind == token.INT {
		if v, err := strconv.ParseInt(lit.Value, 0, 64); err == nil && v == 0 {
			return fmt.Errorf("ctaudit fixedwidth: untyped %s mask at %s:%d (use ^uint32(0) or ^uint64(0))",
				lit.Value, file, pkg.Fset.Position(node.Pos()).Line)
		}
	}
	if name := platformWidthType(pkg.TypesInfo.TypeOf(inner)); name != "" {
		return fmt.Errorf("ctaudit fixedwidth: platform-width ^%s(...) mask at %s:%d", name, file, pkg.Fset.Position(node.Pos()).Line)
	}
	return nil
}

func checkStrictFuncFixedWidth(pkg *packages.Package, file string, fn *ast.FuncDecl) error {
	ctx := strictWidthCtx{pkg: pkg, file: file, fnName: fn.Name.Name}
	if err := ctx.checkFieldList("receiver", fn.Recv); err != nil {
		return err
	}
	if err := ctx.checkFieldList("param", fn.Type.Params); err != nil {
		return err
	}
	if err := ctx.checkFieldList("return", fn.Type.Results); err != nil {
		return err
	}
	if fn.Body == nil {
		return nil
	}
	ctx.loopVars = collectLoopIndexVars(pkg.TypesInfo, fn.Body)
	var badErr error
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		if badErr != nil || n == nil {
			return false
		}
		badErr = ctx.checkBodyWidthNode(n)
		return badErr == nil
	})
	return badErr
}

// collectLoopIndexVars records loop induction variables declared in for/range headers
// (and index expressions directly derived from them inside //ct:strict fixed-bound loops).
func collectLoopIndexVars(info *types.Info, body *ast.BlockStmt) map[types.Object]bool {
	vars := make(map[types.Object]bool)
	ast.Inspect(body, func(n ast.Node) bool {
		recordLoopHeaderVars(info, n, vars)
		return true
	})
	return vars
}

func recordLoopHeaderVars(info *types.Info, n ast.Node, vars map[types.Object]bool) {
	if rs, ok := n.(*ast.RangeStmt); ok {
		markDefIdent(info, rs.Key, vars)
		return
	}
	fs, ok := n.(*ast.ForStmt)
	if !ok {
		return
	}
	as, ok := fs.Init.(*ast.AssignStmt)
	if !ok || as.Tok != token.DEFINE {
		return
	}
	for _, lhs := range as.Lhs {
		markDefIdent(info, lhs, vars)
	}
}

func markDefIdent(info *types.Info, e ast.Expr, vars map[types.Object]bool) {
	if id, ok := e.(*ast.Ident); ok {
		if obj := info.Defs[id]; obj != nil {
			vars[obj] = true
		}
	}
}

type strictWidthCtx struct {
	pkg      *packages.Package
	file     string
	fnName   string
	loopVars map[types.Object]bool
}

func (c strictWidthCtx) checkFieldList(role string, fl *ast.FieldList) error {
	if fl == nil {
		return nil
	}
	for _, f := range fl.List {
		if name := platformWidthResolvedName(c.pkg.TypesInfo, f.Type); name != "" {
			return fmt.Errorf("ctaudit fixedwidth: platform-width %s %s in //ct:strict %s (%s:%d)",
				role, name, c.fnName, c.file, c.pkg.Fset.Position(f.Pos()).Line)
		}
	}
	return nil
}

func (c strictWidthCtx) checkBodyWidthNode(n ast.Node) error {
	switch node := n.(type) {
	case *ast.ValueSpec:
		return c.checkValueSpec(node)
	case *ast.AssignStmt:
		if node.Tok == token.DEFINE {
			return c.checkShortVarDef(node)
		}
	case *ast.CallExpr:
		return c.checkForbiddenCast(node)
	}
	return nil
}

func (c strictWidthCtx) checkValueSpec(node *ast.ValueSpec) error {
	if node.Type != nil {
		if name := platformWidthResolvedName(c.pkg.TypesInfo, node.Type); name != "" {
			return fmt.Errorf("ctaudit fixedwidth: platform-width local var %s in //ct:strict %s (%s:%d)",
				name, c.fnName, c.file, c.pkg.Fset.Position(node.Pos()).Line)
		}
		return nil
	}
	for _, id := range node.Names {
		if err := c.checkInferredVarIdent(id); err != nil {
			return err
		}
	}
	return nil
}

func (c strictWidthCtx) checkInferredVarIdent(id *ast.Ident) error {
	if id.Name == "_" {
		return nil
	}
	obj := c.pkg.TypesInfo.Defs[id]
	if obj == nil {
		return nil
	}
	if name := platformWidthType(obj.Type()); name != "" {
		return fmt.Errorf("ctaudit fixedwidth: platform-width inferred var %q (%s) in //ct:strict %s (%s:%d)",
			id.Name, name, c.fnName, c.file, c.pkg.Fset.Position(id.Pos()).Line)
	}
	return nil
}

func (c strictWidthCtx) checkForbiddenCast(call *ast.CallExpr) error {
	tv, ok := c.pkg.TypesInfo.Types[call.Fun]
	if !ok || !tv.IsType() {
		return nil
	}
	name := platformWidthType(tv.Type)
	if name == "" || isLenOrCapCast(call) {
		return nil
	}
	return fmt.Errorf("ctaudit fixedwidth: forbidden cast %s(...) in //ct:strict %s (%s:%d)",
		name, c.fnName, c.file, c.pkg.Fset.Position(call.Pos()).Line)
}

func (c strictWidthCtx) checkShortVarDef(as *ast.AssignStmt) error {
	for i, lhs := range as.Lhs {
		id, ok := lhs.(*ast.Ident)
		if !ok || id.Name == "_" {
			continue
		}
		obj := c.pkg.TypesInfo.Defs[id]
		if obj == nil || c.loopVars[obj] {
			continue
		}
		name := platformWidthType(obj.Type())
		if name == "" {
			continue
		}
		// Allow pure index expressions derived strictly from public loop variables + integer constants
		// (e.g. base := b * 128, i0 := (base + j) & 255, off := 3 * i) and mark them as loop-derived.
		if i < len(as.Rhs) && isLoopIndexExpr(c.pkg.TypesInfo, as.Rhs[i], c.loopVars) {
			c.loopVars[obj] = true
			continue
		}
		return fmt.Errorf("ctaudit fixedwidth: platform-width short var %q (%s) in //ct:strict %s (%s:%d)",
			id.Name, name, c.fnName, c.file, c.pkg.Fset.Position(id.Pos()).Line)
	}
	return nil
}

type loopIndexCheck struct {
	info       *types.Info
	loopVars   map[types.Object]bool
	ok         bool
	hasLoopVar bool
}

func isLoopIndexExpr(info *types.Info, e ast.Expr, loopVars map[types.Object]bool) bool {
	chk := loopIndexCheck{info: info, loopVars: loopVars, ok: true}
	ast.Inspect(e, func(n ast.Node) bool {
		if !chk.ok || n == nil {
			return false
		}
		return chk.visit(n)
	})
	return chk.ok && chk.hasLoopVar
}

func (c *loopIndexCheck) visit(n ast.Node) bool {
	switch x := n.(type) {
	case *ast.Ident:
		obj := c.info.Uses[x]
		if obj == nil {
			return true
		}
		if c.loopVars[obj] {
			c.hasLoopVar = true
			return true
		}
		if _, isConst := obj.(*types.Const); !isConst {
			c.ok = false
		}
		return c.ok
	case *ast.CallExpr:
		if isLenOrCapCast(x) {
			c.hasLoopVar = true
		} else {
			c.ok = false
		}
		return false
	case *ast.BinaryExpr, *ast.ParenExpr, *ast.BasicLit:
		return true
	default:
		c.ok = false
		return false
	}
}

func isLenOrCapCast(call *ast.CallExpr) bool {
	if len(call.Args) != 1 {
		return false
	}
	sub, ok := call.Args[0].(*ast.CallExpr)
	if !ok {
		return false
	}
	sid, ok := sub.Fun.(*ast.Ident)
	return ok && (sid.Name == "len" || sid.Name == "cap")
}

func platformWidthResolvedName(info *types.Info, e ast.Expr) string {
	if e == nil {
		return ""
	}
	if t := info.TypeOf(e); t != nil {
		return platformWidthType(t)
	}
	switch t := e.(type) {
	case *ast.Ident:
		if t.Name == "int" || t.Name == "uint" || t.Name == "uintptr" {
			return t.Name
		}
	case *ast.StarExpr:
		return platformWidthResolvedName(info, t.X)
	}
	return ""
}

func platformWidthType(t types.Type) string {
	if t == nil {
		return ""
	}
	for {
		ptr, ok := t.Underlying().(*types.Pointer)
		if !ok {
			break
		}
		t = ptr.Elem()
	}
	b, ok := t.Underlying().(*types.Basic)
	if !ok {
		return ""
	}
	switch b.Kind() {
	case types.Int:
		return "int"
	case types.Uint:
		return "uint"
	case types.Uintptr:
		return "uintptr"
	default:
		return ""
	}
}

// ValidateMetaFile strictly parses and validates a PQClean-style META.yml manifest.
func ValidateMetaFile(path string) error {
	raw, err := os.ReadFile(path) //nolint:gosec // manifest path provided by caller/CLI
	if err != nil {
		return fmt.Errorf("ctaudit meta: read %s: %w", path, err)
	}
	parsed := parseMetaYAML(string(raw))
	if err := validateMetaRequiredScalars(path, parsed); err != nil {
		return err
	}
	if err := validateMetaProvenance(path, parsed); err != nil {
		return err
	}
	if !parsed.hasSizesChildren {
		return fmt.Errorf("ctaudit meta: %s missing non-empty sizes mapping", path)
	}
	return validateMetaDigests(path, parsed)
}

func validateMetaRequiredScalars(path string, parsed parsedMeta) error {
	scalarRequired := []string{
		"scheme", "tier", "assurance",
		"kat-provenance", "kat-source", "testvectors-sha256", "pqclean-compat", "final-spec-delta",
	}
	for _, key := range scalarRequired {
		if strings.TrimSpace(parsed.fields[key]) == "" {
			return fmt.Errorf("ctaudit meta: %s missing or empty scalar key %q", path, key)
		}
	}
	return nil
}

func validateMetaProvenance(path string, parsed parsedMeta) error {
	prov := strings.TrimSpace(parsed.fields["kat-provenance"])
	switch prov {
	case "official-external":
		src := parsed.fields["kat-source"]
		if !katAllowRe.MatchString(src) || katDenyOfficial.MatchString(src) {
			return fmt.Errorf("ctaudit meta: %s official-external kat-source %q rejected by provenance policy", path, src)
		}
	case "stdlib-interop", "hybrid-from-verified-components", "self-generated-cleanroom":
	default:
		return fmt.Errorf("ctaudit meta: %s invalid kat-provenance %q", path, prov)
	}
	return nil
}

func validateMetaDigests(path string, parsed parsedMeta) error {
	if !hex64Re.MatchString(parsed.fields["testvectors-sha256"]) {
		return fmt.Errorf("ctaudit meta: %s testvectors-sha256 must be 64 lowercase hex chars", path)
	}
	for param, digest := range parsed.paramDigests {
		if !hex64Re.MatchString(digest) {
			return fmt.Errorf("ctaudit meta: %s parameter-sets-sha256[%q] must be 64 lowercase hex chars", path, param)
		}
	}
	return nil
}

type parsedMeta struct {
	fields           map[string]string
	hasSizesChildren bool
	paramDigests     map[string]string
}

func parseMetaYAML(text string) parsedMeta {
	res := parsedMeta{
		fields:       make(map[string]string),
		paramDigests: make(map[string]string),
	}
	section := ""
	for line := range strings.SplitSeq(text, "\n") {
		trim := strings.TrimSpace(line)
		if trim == "" || strings.HasPrefix(trim, "#") {
			continue
		}
		if strings.HasPrefix(line, " ") || strings.HasPrefix(line, "\t") {
			handleMetaChildLine(section, trim, &res)
			continue
		}
		k, v, ok := strings.Cut(trim, ":")
		if !ok {
			section = ""
			continue
		}
		key := strings.TrimSpace(k)
		section = key
		res.fields[key] = strings.Trim(strings.TrimSpace(v), `"'`)
	}
	return res
}

func handleMetaChildLine(section, trim string, res *parsedMeta) {
	k, v, ok := strings.Cut(trim, ":")
	if !ok {
		return
	}
	switch section {
	case "sizes":
		res.hasSizesChildren = true
	case "parameter-sets-sha256":
		res.paramDigests[strings.TrimSpace(k)] = strings.Trim(strings.TrimSpace(v), `"'`)
	}
}
