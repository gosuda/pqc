package audit

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"maps"
	"os"
	"path/filepath"
	"strings"
)

type parsedPkgAST struct {
	impPath     string
	structs     map[string]*ast.StructType
	structLines map[string][]string
	structFsets map[string]*token.FileSet
	funcs       map[string]*ast.FuncDecl
	funcFiles   map[string]string
	funcLines   map[string][]string
	funcFsets   map[string]*token.FileSet
}

func parseZeroizePkgAST(info pkgCompiledInfo) (*parsedPkgAST, error) {
	p := &parsedPkgAST{
		impPath:     info.impPath,
		structs:     make(map[string]*ast.StructType),
		structLines: make(map[string][]string),
		structFsets: make(map[string]*token.FileSet),
		funcs:       make(map[string]*ast.FuncDecl),
		funcFiles:   make(map[string]string),
		funcLines:   make(map[string][]string),
		funcFsets:   make(map[string]*token.FileSet),
	}
	for _, file := range info.goFiles {
		if err := parseZeroizeFileInto(p, file); err != nil {
			return nil, err
		}
	}
	return p, nil
}

func parseZeroizeFileInto(p *parsedPkgAST, file string) error {
	raw, err := os.ReadFile(file) //nolint:gosec // compiled package source file
	if err != nil {
		return err
	}
	fset := token.NewFileSet()
	parsed, err := parser.ParseFile(fset, file, raw, parser.ParseComments)
	if err != nil {
		return fmt.Errorf("parse %s: %w", file, err)
	}
	lines := strings.Split(string(raw), "\n")
	for _, decl := range parsed.Decls {
		switch d := decl.(type) {
		case *ast.GenDecl:
			collectStructDecls(p, d, fset, lines)
		case *ast.FuncDecl:
			sym := funcFullSymbol(p.impPath, d)
			p.funcs[sym] = d
			p.funcFiles[sym] = file
			p.funcLines[sym] = lines
			p.funcFsets[sym] = fset
		}
	}
	return nil
}

func collectStructDecls(p *parsedPkgAST, d *ast.GenDecl, fset *token.FileSet, lines []string) {
	if d.Tok != token.TYPE {
		return
	}
	for _, spec := range d.Specs {
		ts, ok := spec.(*ast.TypeSpec)
		if !ok {
			continue
		}
		st, ok := ts.Type.(*ast.StructType)
		if !ok {
			continue
		}
		p.structs[ts.Name.Name] = st
		p.structLines[ts.Name.Name] = lines
		p.structFsets[ts.Name.Name] = fset
	}
}

type destructorScanResult struct {
	helpers         []string
	needsCallback   bool
	cleared         map[string]bool
	callbackCleared map[string]bool
	nilAssigned     map[string]bool
}

type destructorAuditState struct {
	pkgAST   *parsedPkgAST
	recvType string
	scan     destructorScanResult
	visited  map[string]bool
}

func (s *destructorAuditState) auditHelperHop(queue []string) ([]string, error) {
	var next []string
	for _, hSym := range queue {
		if s.visited[hSym] {
			continue
		}
		s.visited[hSym] = true
		sub, err := s.auditSingleHelper(hSym)
		if err != nil {
			return nil, err
		}
		next = append(next, sub...)
	}
	return next, nil
}

func (s *destructorAuditState) auditSingleHelper(hSym string) ([]string, error) {
	hFn := s.pkgAST.funcs[hSym]
	if hFn == nil || hFn.Body == nil {
		return nil, nil
	}
	if err := forbidRawClearInBody(hSym, s.pkgAST.funcFiles[hSym], s.pkgAST.funcFsets[hSym], hFn.Body); err != nil {
		return nil, err
	}
	hRecvType := helperRecvType(hFn, s.recvType)
	sub := collectDestructorCallsAndFields(s.pkgAST, hSym, hRecvType, hFn)
	s.scan.needsCallback = s.scan.needsCallback || sub.needsCallback
	if hRecvType == s.recvType {
		maps.Copy(s.scan.cleared, sub.cleared)
		maps.Copy(s.scan.callbackCleared, sub.callbackCleared)
		maps.Copy(s.scan.nilAssigned, sub.nilAssigned)
	}
	return s.enqueueUnvisitedHelpers(sub.helpers), nil
}

func helperRecvType(fn *ast.FuncDecl, fallback string) string {
	if fn.Recv != nil && len(fn.Recv.List) > 0 {
		return receiverTypeName(fn.Recv.List[0].Type)
	}
	return fallback
}

func (s *destructorAuditState) enqueueUnvisitedHelpers(subHelpers []string) []string {
	var next []string
	for _, sh := range subHelpers {
		if !s.visited[sh] {
			next = append(next, sh)
			s.scan.helpers = append(s.scan.helpers, sh)
		}
	}
	return next
}

func auditDestructorAST(pkgAST *parsedPkgAST, sym string, fn *ast.FuncDecl) (*destructorSpec, error) {
	recvType := receiverTypeName(fn.Recv.List[0].Type)
	file := pkgAST.funcFiles[sym]
	if err := forbidRawClearInBody(sym, file, pkgAST.funcFsets[sym], fn.Body); err != nil {
		return nil, err
	}
	initial := collectDestructorCallsAndFields(pkgAST, sym, recvType, fn)
	state := destructorAuditState{
		pkgAST:   pkgAST,
		recvType: recvType,
		scan:     initial,
		visited:  make(map[string]bool, len(initial.helpers)),
	}
	queue := append([]string(nil), initial.helpers...)
	for depth := 0; depth < 2 && len(queue) > 0; depth++ {
		var err error
		queue, err = state.auditHelperHop(queue)
		if err != nil {
			return nil, err
		}
	}
	hasDirectSecrets, err := auditStructSecretFields(pkgAST, recvType, sym, state.scan)
	if err != nil {
		return nil, err
	}
	return &destructorSpec{
		fullSym:               sym,
		recvType:              recvType,
		methodName:            fn.Name.Name,
		file:                  file,
		oneHopHelpers:         state.scan.helpers,
		needsCallback:         state.scan.needsCallback,
		hasDirectSecretFields: hasDirectSecrets,
	}, nil
}

func receiverTypeName(expr ast.Expr) string {
	switch t := expr.(type) {
	case *ast.StarExpr:
		return receiverTypeName(t.X)
	case *ast.Ident:
		return t.Name
	}
	return ""
}

func isRawClearExempt(sym string) bool {
	exempt := []string{
		"/internal/subtleext.Clear",
		"/internal/keccak.(*Sponge).Zeroize",
		"/internal/keccak.(*State4x).Zeroize",
		"/internal/keccak.(*Sponge4x).Zeroize",
		"/aead/aegis256.(*Cipher).Clear",
		"/aead/aegis256.(*state).clear",
		"/aead/aesgcmsiv.(*Cipher).Clear",
		"/aead/aesgcmsiv.(*polyvalState).clear",
		"/sign/slhdsa.(*wots4xState).clear",
	}
	for _, sub := range exempt {
		if strings.Contains(sym, sub) {
			return true
		}
	}
	return false
}

func forbidRawClearInBody(sym, file string, fset *token.FileSet, body *ast.BlockStmt) error {
	if isRawClearExempt(sym) {
		return nil
	}
	var badErr error
	ast.Inspect(body, func(n ast.Node) bool {
		if badErr != nil || n == nil {
			return false
		}
		call, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		id, ok := call.Fun.(*ast.Ident)
		if ok && id.Name == "clear" {
			ln := fset.Position(call.Pos()).Line
			badErr = fmt.Errorf("raw clear(...) builtin forbidden in destructor path %s (%s:%d); use subtleext.Clear*", sym, filepath.Base(file), ln)
			return false
		}
		return true
	})
	return badErr
}

var clearingCallPrefixes = []string{
	"Clear", "clear", "Zeroize", "zeroize", "Destroy", "destroy", "Wipe", "wipe",
}

func isClearingCallName(name string) bool {
	for _, p := range clearingCallPrefixes {
		if strings.HasPrefix(name, p) {
			return true
		}
	}
	switch name {
	case "Close", "Abort", "cleanup", "release", "Free":
		return true
	}
	return false
}

type destructorBodyScanner struct {
	pkgAST       *parsedPkgAST
	sym          string
	recvType     string
	recvName     string
	seenHelper   map[string]bool
	localToField map[string]string
	res          destructorScanResult
}

func collectDestructorCallsAndFields(pkgAST *parsedPkgAST, sym, recvType string, fn *ast.FuncDecl) destructorScanResult {
	s := destructorBodyScanner{
		pkgAST:       pkgAST,
		sym:          sym,
		recvType:     recvType,
		recvName:     receiverIdentName(fn.Recv),
		seenHelper:   make(map[string]bool),
		localToField: make(map[string]string),
		res: destructorScanResult{
			needsCallback:   fnHasCallbackTag(fn, pkgAST.funcLines[sym], pkgAST.funcFsets[sym]),
			cleared:         make(map[string]bool),
			callbackCleared: make(map[string]bool),
			nilAssigned:     make(map[string]bool),
		},
	}
	ast.Inspect(fn.Body, s.visit)
	return s.res
}

func receiverIdentName(recv *ast.FieldList) string {
	if recv != nil && len(recv.List) > 0 && len(recv.List[0].Names) > 0 {
		return recv.List[0].Names[0].Name
	}
	return ""
}

func fnHasCallbackTag(fn *ast.FuncDecl, lines []string, fset *token.FileSet) bool {
	startLine := fset.Position(fn.Pos()).Line
	endLine := fset.Position(fn.End()).Line
	for ln := startLine; ln <= endLine && ln <= len(lines); ln++ {
		if strings.Contains(lines[ln-1], "zeroize:callback-destroy") {
			return true
		}
	}
	return false
}

func (s *destructorBodyScanner) visit(n ast.Node) bool {
	switch node := n.(type) {
	case *ast.RangeStmt:
		s.visitRange(node)
	case *ast.AssignStmt:
		s.visitAssign(node)
	case *ast.CallExpr:
		s.visitCall(node)
	}
	return true
}

func (s *destructorBodyScanner) visitRange(node *ast.RangeStmt) {
	fName := extractRecvField(s.recvName, node.X, s.localToField)
	if fName == "" {
		return
	}
	id, ok := node.Value.(*ast.Ident)
	if !ok || id.Name == "_" {
		return
	}
	if !fieldRangeElemIsRefType(s.pkgAST, s.recvType, fName) {
		return
	}
	s.localToField[id.Name] = fName
}

func fieldRangeElemIsRefType(pkgAST *parsedPkgAST, structName, fieldName string) bool {
	ft := lookupFieldTypeExpr(pkgAST, structName, fieldName)
	if star, ok := ft.(*ast.StarExpr); ok {
		ft = star.X
	}
	var elt ast.Expr
	switch t := ft.(type) {
	case *ast.ArrayType:
		elt = t.Elt
	case *ast.MapType:
		elt = t.Value
	default:
		return false
	}
	switch e := elt.(type) {
	case *ast.StarExpr, *ast.InterfaceType:
		return true
	case *ast.ArrayType:
		return e.Len == nil
	case *ast.Ident:
		return e.Name == "any"
	case *ast.SelectorExpr:
		return e.Sel.Name == "KEMDecapsulator" || e.Sel.Name == "AEAD"
	}
	return false
}

func (s *destructorBodyScanner) visitAssign(node *ast.AssignStmt) {
	for i, lhs := range node.Lhs {
		if i >= len(node.Rhs) {
			break
		}
		s.recordAssignPair(lhs, node.Rhs[i])
	}
}

func (s *destructorBodyScanner) recordAssignPair(lhs, rhs ast.Expr) {
	s.recordLocalAlias(lhs, rhs)
	fName := extractRecvField(s.recvName, lhs, s.localToField)
	if fName == "" {
		return
	}
	if isNilIdent(rhs) {
		s.res.nilAssigned[fName] = true
	}
	if isRawClearExempt(s.sym) && isZeroValueRHS(rhs) {
		s.res.cleared[fName] = true
	}
}

func (s *destructorBodyScanner) recordLocalAlias(lhs, rhs ast.Expr) {
	id, ok := lhs.(*ast.Ident)
	if !ok || id.Name == "_" {
		return
	}
	if fName := extractRecvField(s.recvName, rhs, s.localToField); fName != "" {
		s.localToField[id.Name] = fName
	}
}

func isNilIdent(expr ast.Expr) bool {
	id, ok := expr.(*ast.Ident)
	return ok && id.Name == "nil"
}

func isZeroValueRHS(rhs ast.Expr) bool {
	if lit, ok := rhs.(*ast.BasicLit); ok && lit.Kind == token.INT && lit.Value == "0" {
		return true
	}
	if comp, ok := rhs.(*ast.CompositeLit); ok && len(comp.Elts) == 0 {
		return true
	}
	return false
}

func (s *destructorBodyScanner) visitCall(node *ast.CallExpr) {
	hSym := resolveSamePkgHelper(s.pkgAST, s.recvType, s.recvName, node)
	if hSym != "" && !s.seenHelper[hSym] {
		s.seenHelper[hSym] = true
		s.res.helpers = append(s.res.helpers, hSym)
	}
	s.recordClearedFromCall(node)
}

func (s *destructorBodyScanner) callHasCallbackTag(call *ast.CallExpr) bool {
	lines := s.pkgAST.funcLines[s.sym]
	fset := s.pkgAST.funcFsets[s.sym]
	if fset == nil || len(lines) == 0 {
		return false
	}
	startLn := fset.Position(call.Pos()).Line
	endLn := fset.Position(call.End()).Line
	for ln := startLn; ln <= endLn && ln <= len(lines); ln++ {
		if ln > 0 && strings.Contains(lines[ln-1], "zeroize:callback-destroy") {
			return true
		}
	}
	return false
}

func (s *destructorBodyScanner) markFieldCleared(fName string, isCB bool) {
	s.res.cleared[fName] = true
	if isCB {
		s.res.callbackCleared[fName] = true
	}
}

func (s *destructorBodyScanner) recordClearedFromCall(call *ast.CallExpr) {
	if s.recvName == "" {
		return
	}
	isCB := s.callHasCallbackTag(call)
	switch fun := call.Fun.(type) {
	case *ast.SelectorExpr:
		s.recordClearedSelectorCall(fun, call.Args, isCB)
	case *ast.Ident:
		if isClearingCallName(fun.Name) || isCB {
			s.markClearedArgs(call.Args, isCB)
		}
	}
}

func (s *destructorBodyScanner) recordClearedSelectorCall(fun *ast.SelectorExpr, args []ast.Expr, isCB bool) {
	isClearName := isClearingCallName(fun.Sel.Name)
	if !isClearName && !isCB {
		return
	}
	if isClearName {
		if fName := extractRecvField(s.recvName, fun.X, s.localToField); fName != "" {
			s.markFieldCleared(fName, isCB)
		}
	}
	s.markClearedArgs(args, isCB)
}

func (s *destructorBodyScanner) markClearedArgs(args []ast.Expr, isCB bool) {
	for _, arg := range args {
		if fName := extractRecvField(s.recvName, arg, s.localToField); fName != "" {
			s.markFieldCleared(fName, isCB)
		}
	}
}

func extractRecvField(recvName string, expr ast.Expr, localToField map[string]string) string {
	for expr != nil {
		if inner, ok := unwrapRecvWrapper(expr); ok {
			expr = inner
			continue
		}
		if sel, ok := expr.(*ast.SelectorExpr); ok {
			if id, ok := sel.X.(*ast.Ident); ok && id.Name == recvName {
				return sel.Sel.Name
			}
			expr = sel.X
			continue
		}
		if id, ok := expr.(*ast.Ident); ok {
			return localToField[id.Name]
		}
		return ""
	}
	return ""
}

func unwrapRecvWrapper(expr ast.Expr) (ast.Expr, bool) {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		return e.X, true
	case *ast.ParenExpr:
		return e.X, true
	case *ast.SliceExpr:
		return e.X, true
	case *ast.IndexExpr:
		return e.X, true
	case *ast.StarExpr:
		return e.X, true
	default:
		return nil, false
	}
}

func lookupFieldTypeExpr(pkgAST *parsedPkgAST, structName, fieldName string) ast.Expr {
	st, ok := pkgAST.structs[structName]
	if !ok || st.Fields == nil {
		return nil
	}
	for _, field := range st.Fields.List {
		if len(field.Names) == 0 {
			if embeddedFieldName(field.Type) == fieldName {
				return field.Type
			}
			continue
		}
		for _, id := range field.Names {
			if id.Name == fieldName {
				return field.Type
			}
		}
	}
	return nil
}

func lookupFieldTypeName(pkgAST *parsedPkgAST, structName, fieldName string) string {
	if ft := lookupFieldTypeExpr(pkgAST, structName, fieldName); ft != nil {
		return receiverTypeName(ft)
	}
	return ""
}

func resolveSamePkgHelper(pkgAST *parsedPkgAST, recvType, recvName string, call *ast.CallExpr) string {
	switch fun := call.Fun.(type) {
	case *ast.Ident:
		cand := pkgAST.impPath + "." + fun.Name
		if _, ok := pkgAST.funcs[cand]; ok {
			return cand
		}
	case *ast.SelectorExpr:
		return resolveSelectorHelper(pkgAST, recvType, recvName, fun)
	}
	return ""
}

func resolveSelectorHelper(pkgAST *parsedPkgAST, recvType, recvName string, fun *ast.SelectorExpr) string {
	if recvName == "" {
		return ""
	}
	// Method on the receiver itself (e.g., sk.destroyLocked()).
	if id, ok := fun.X.(*ast.Ident); ok && id.Name == recvName {
		return lookupMethodSym(pkgAST, recvType, fun.Sel.Name)
	}
	// Deterministic method lookup on a same-package field (e.g., s.ctx.destroy(), sw.cw.Abort()).
	innerSel, ok := fun.X.(*ast.SelectorExpr)
	if !ok {
		return ""
	}
	id, ok := innerSel.X.(*ast.Ident)
	if !ok || id.Name != recvName {
		return ""
	}
	if fieldType := lookupFieldTypeName(pkgAST, recvType, innerSel.Sel.Name); fieldType != "" {
		return lookupMethodSym(pkgAST, fieldType, fun.Sel.Name)
	}
	return ""
}

func lookupMethodSym(pkgAST *parsedPkgAST, typeName, methodName string) string {
	ptrCand := fmt.Sprintf("%s.(*%s).%s", pkgAST.impPath, typeName, methodName)
	if _, ok := pkgAST.funcs[ptrCand]; ok {
		return ptrCand
	}
	valCand := fmt.Sprintf("%s.%s.%s", pkgAST.impPath, typeName, methodName)
	if _, ok := pkgAST.funcs[valCand]; ok {
		return valCand
	}
	return ""
}

func embeddedFieldName(expr ast.Expr) string {
	switch t := expr.(type) {
	case *ast.StarExpr:
		return embeddedFieldName(t.X)
	case *ast.Ident:
		return t.Name
	case *ast.SelectorExpr:
		return t.Sel.Name
	}
	return ""
}

type structFieldAuditCtx struct {
	structName string
	sym        string
	fset       *token.FileSet
	lines      []string
	scan       destructorScanResult
}

func (c structFieldAuditCtx) fieldCleared(name string, stdlibOpaque bool) bool {
	return c.scan.cleared[name] || (stdlibOpaque && c.scan.nilAssigned[name])
}

func (c structFieldAuditCtx) auditField(field *ast.Field) (bool, error) {
	if fieldHasZeroizeExemption(field, c.fset, c.lines) || !isSecretFieldType(field.Type) {
		return false, nil
	}
	stdlibOpaque := isStdlibOpaqueKeyField(field.Type)
	if len(field.Names) == 0 {
		return c.auditEmbeddedField(field, stdlibOpaque)
	}
	return c.auditNamedFields(field.Names, stdlibOpaque)
}

func (c structFieldAuditCtx) auditEmbeddedField(field *ast.Field, stdlibOpaque bool) (bool, error) {
	emb := embeddedFieldName(field.Type)
	if emb == "" {
		return false, nil
	}
	if !c.fieldCleared(emb, stdlibOpaque) {
		ln := c.fset.Position(field.Pos()).Line
		return true, fmt.Errorf("destructor %s does not clear embedded secret field %s.%s (line %d); wipe it or annotate // zeroize:public|borrowed|callback-destroy", c.sym, c.structName, emb, ln)
	}
	return !c.scan.callbackCleared[emb], nil
}

func (c structFieldAuditCtx) auditNamedFields(names []*ast.Ident, stdlibOpaque bool) (bool, error) {
	hasDirect := false
	for _, name := range names {
		if !c.fieldCleared(name.Name, stdlibOpaque) {
			ln := c.fset.Position(name.Pos()).Line
			return true, fmt.Errorf("destructor %s does not clear or annotate secret field %s.%s (line %d); wipe it or annotate // zeroize:public|borrowed|callback-destroy", c.sym, c.structName, name.Name, ln)
		}
		if !c.scan.callbackCleared[name.Name] {
			hasDirect = true
		}
	}
	return hasDirect, nil
}

func auditStructSecretFields(pkgAST *parsedPkgAST, structName, sym string, scan destructorScanResult) (bool, error) {
	st, ok := pkgAST.structs[structName]
	if !ok || st.Fields == nil {
		return false, nil
	}
	ctx := structFieldAuditCtx{
		structName: structName,
		sym:        sym,
		fset:       pkgAST.structFsets[structName],
		lines:      pkgAST.structLines[structName],
		scan:       scan,
	}
	hasSecret := false
	for _, field := range st.Fields.List {
		secret, err := ctx.auditField(field)
		if err != nil {
			return true, err
		}
		hasSecret = hasSecret || secret
	}
	return hasSecret, nil
}

var stdlibOpaquePtrTypes = map[string]bool{
	"ecdh.PrivateKey": true, "stdmlkem.DecapsulationKey768": true, "stdmlkem.DecapsulationKey1024": true,
	"stdmldsa.PrivateKey": true, "stdhpke.Sender": true, "stdhpke.Recipient": true,
}

func isStdlibOpaqueKeyField(expr ast.Expr) bool {
	if sel, ok := expr.(*ast.SelectorExpr); ok {
		pkgID, ok := sel.X.(*ast.Ident)
		return ok && pkgID.Name == "cipher" && (sel.Sel.Name == "AEAD" || sel.Sel.Name == "Block")
	}
	star, ok := expr.(*ast.StarExpr)
	if !ok {
		return false
	}
	sel, ok := star.X.(*ast.SelectorExpr)
	if !ok {
		return false
	}
	pkgID, ok := sel.X.(*ast.Ident)
	if !ok {
		return false
	}
	return stdlibOpaquePtrTypes[pkgID.Name+"."+sel.Sel.Name]
}

func fieldHasZeroizeExemption(field *ast.Field, fset *token.FileSet, lines []string) bool {
	if commentGroupHasZeroizeTag(field.Comment) || commentGroupHasZeroizeTag(field.Doc) {
		return true
	}
	ln := fset.Position(field.Pos()).Line
	return ln > 0 && ln <= len(lines) && isZeroizeTag(lines[ln-1])
}

func commentGroupHasZeroizeTag(cg *ast.CommentGroup) bool {
	if cg == nil {
		return false
	}
	for _, c := range cg.List {
		if isZeroizeTag(c.Text) {
			return true
		}
	}
	return false
}

func isZeroizeTag(text string) bool {
	return strings.Contains(text, "zeroize:public") ||
		strings.Contains(text, "zeroize:borrowed") ||
		strings.Contains(text, "zeroize:callback-destroy")
}

func isSecretFieldType(expr ast.Expr) bool {
	if isStdlibOpaqueKeyField(expr) {
		return true
	}
	switch t := expr.(type) {
	case *ast.ArrayType:
		return isSecretElemType(t.Elt)
	case *ast.StarExpr:
		return isSecretPtrTarget(t.X)
	case *ast.Ident:
		switch t.Name {
		case "expandedSK", "benesScratch", "State", "StreamState", "Cipher", "stdPrivateBackend",
			"basisFFT", "pendingRatchet", "transcriptState", "classicalEph", "PSK":
			return true
		}
	case *ast.SelectorExpr:
		switch t.Sel.Name {
		case "PrivateKey", "SigningKey", "RecipientPrivateKey", "Key", "DeterministicKey",
			"Scalar", "State", "StreamState", "Cipher", "ChunkWriter", "ChunkReader", "PSK",
			"Decapsulator", "KEMDecapsulator", "Signer", "AEAD", "Sponge", "State4x", "Sponge4x":
			return true
		}
	}
	return false
}

func isSecretElemType(elt ast.Expr) bool {
	switch e := elt.(type) {
	case *ast.Ident:
		switch e.Name {
		case "byte", "uint8", "int8", "uint16", "int16", "uint32", "int32", "uint64", "int64":
			return true
		}
	case *ast.ArrayType:
		return isSecretElemType(e.Elt)
	case *ast.SelectorExpr:
		return e.Sel.Name == "KEMDecapsulator" || e.Sel.Name == "AEAD" || e.Sel.Name == "Uint64"
	}
	return false
}

var (
	secretLocalPtrTypes = map[string]bool{
		"hpkeCtx": true, "PrivateKey": true, "SigningKey": true, "RecipientPrivateKey": true,
		"Key": true, "DeterministicKey": true, "PSK": true,
		"Identity": true, "Handshake": true, "Session": true, "CookieGuard": true,
		"StreamState": true, "Cipher": true, "ChunkWriter": true, "ChunkReader": true,
		"stdPrivateBackend": true, "localKeyMaterial": true, "ldlTree": true, "basisFFT": true,
		"pendingRatchet": true, "transcriptState": true, "classicalEph": true, "Scalar": true,
	}
	secretSelectorPtrTypes = map[string]bool{
		"PrivateKey": true, "SigningKey": true, "RecipientPrivateKey": true, "DeterministicKey": true,
		"Identity": true, "Handshake": true, "Session": true, "CookieGuard": true,
		"DecapsulationKey768": true, "DecapsulationKey1024": true,
		"StreamState": true, "ChunkWriter": true, "ChunkReader": true,
		"Cipher": true, "State": true, "PSK": true, "Sponge": true, "State4x": true, "Sponge4x": true,
		"Scalar": true,
	}
)

func isSecretPtrTarget(x ast.Expr) bool {
	switch t := x.(type) {
	case *ast.Ident:
		return secretLocalPtrTypes[t.Name]
	case *ast.SelectorExpr:
		return secretSelectorPtrTypes[t.Sel.Name]
	}
	return false
}
