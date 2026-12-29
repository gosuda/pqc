// Package extract builds the checked, topologically sorted WorkspaceIR from loaded Go packages.
package extract

import (
	"fmt"
	"go/ast"
	"go/types"
	"sort"

	"golang.org/x/tools/go/packages"

	"gosuda.org/pqc/tools/go2lean/internal/checker"
	"gosuda.org/pqc/tools/go2lean/internal/ir"
	"gosuda.org/pqc/tools/go2lean/internal/loader"
	"gosuda.org/pqc/tools/go2lean/internal/sanitize"
)

type pkgIndex struct {
	funcs  map[*types.Func]*ast.FuncDecl
	vars   map[*types.Var]ast.Expr
	consts map[*types.Const]*ast.ValueSpec
	types  map[*types.TypeName]*ast.TypeSpec
}

// Build extracts, checks, and topologically orders every unit in ws in dependency order.
func Build(ws *loader.Workspace) (*ir.WorkspaceIR, error) {
	wsIR := &ir.WorkspaceIR{
		Manifest:  ws.Manifest,
		UnitByPkg: make(map[string]*ir.UnitIR, len(ws.Units)),
		Summaries: make(map[*types.Func]*ir.FuncSummary),
	}
	for _, unitName := range ws.UnitOrder {
		lu := ws.Units[unitName]
		unitIR, err := buildUnit(ws, lu, wsIR.Summaries)
		if err != nil {
			return nil, err
		}
		wsIR.Units = append(wsIR.Units, unitIR)
		wsIR.UnitByPkg[lu.Spec.GoPkg] = unitIR
		registerSummaries(unitIR, wsIR.Summaries)
	}
	return wsIR, nil
}

func buildUnit(ws *loader.Workspace, lu *loader.LoadedUnit, summaries map[*types.Func]*ir.FuncSummary) (*ir.UnitIR, error) {
	idx := indexPackage(lu.Pkg)
	unit := &ir.UnitIR{
		Spec:       lu.Spec,
		Namespace:  ws.Manifest.LeanNamespace,
		Pkg:        lu.Pkg,
		RepoRoot:   ws.RepoRoot,
		Provenance: lu.Files,
		FuncByObj:  make(map[*types.Func]*ir.FuncDecl),
		TypeByObj:  make(map[*types.TypeName]*ir.TypeDecl),
		ConstByObj: make(map[*types.Const]*ir.ConstDecl),
		TableByObj: make(map[*types.Var]*ir.TableDecl),
		PkgToUnit:  ws.PkgToUnit,
	}
	b := &unitBuilder{
		ws:        ws,
		lu:        lu,
		idx:       idx,
		unit:      unit,
		depSet:    make(map[string]bool),
		funcQueue: nil,
	}
	if err := b.seed(); err != nil {
		return nil, err
	}
	if err := b.closeOver(); err != nil {
		return nil, err
	}
	if err := finalizeUnitOrder(unit, b.depSet); err != nil {
		return nil, err
	}
	if err := collectUnitProvenance(ws, lu, unit); err != nil {
		return nil, err
	}
	if err := checker.CheckUnit(unit, summaries); err != nil {
		return nil, err
	}
	return unit, nil
}

type unitBuilder struct {
	ws        *loader.Workspace
	lu        *loader.LoadedUnit
	idx       *pkgIndex
	unit      *ir.UnitIR
	depSet    map[string]bool
	funcQueue []*types.Func
}

func (b *unitBuilder) seed() error {
	for _, d := range b.lu.Spec.Deps {
		b.depSet[d] = true
	}
	if len(b.lu.Spec.Symbols) == 0 {
		return b.seedAllFromFiles()
	}
	return b.seedSelectedSymbols()
}

func (b *unitBuilder) seedAllFromFiles() error {
	for _, fp := range b.lu.Files {
		for _, decl := range fp.File.Decls {
			b.seedDecl(decl)
		}
	}
	return nil
}

func (b *unitBuilder) isExcludedFunc(fn *types.Func) bool {
	for _, ex := range b.lu.Spec.ExcludeSymbols {
		if ir.MatchesSymbol(fn, ex) {
			return true
		}
	}
	return false
}

func (b *unitBuilder) seedDecl(decl ast.Decl) {
	switch d := decl.(type) {
	case *ast.FuncDecl:
		if fn, ok := b.lu.Pkg.TypesInfo.Defs[d.Name].(*types.Func); ok && !b.isExcludedFunc(fn) {
			b.enqueueFunc(fn)
		}
	case *ast.GenDecl:
		b.seedGenDecl(d)
	}
}

func (b *unitBuilder) seedGenDecl(gd *ast.GenDecl) {
	for _, spec := range gd.Specs {
		switch sp := spec.(type) {
		case *ast.ValueSpec:
			b.seedValueSpec(sp)
		case *ast.TypeSpec:
			if tn, ok := b.lu.Pkg.TypesInfo.Defs[sp.Name].(*types.TypeName); ok {
				b.addTypeName(tn)
			}
		}
	}
}

func (b *unitBuilder) seedValueSpec(sp *ast.ValueSpec) {
	for _, id := range sp.Names {
		if id.Name == "_" {
			continue
		}
		switch obj := b.lu.Pkg.TypesInfo.Defs[id].(type) {
		case *types.Const:
			b.addConst(obj)
		case *types.Var:
			if b.idx.vars[obj] != nil {
				b.addTable(obj)
			}
		}
	}
}

func (b *unitBuilder) seedSelectedSymbols() error {
	found := make(map[string]bool, len(b.lu.Spec.Symbols))
	want := make(map[string]bool, len(b.lu.Spec.Symbols))
	for _, s := range b.lu.Spec.Symbols {
		want[s] = true
	}
	for _, fp := range b.lu.Files {
		for _, decl := range fp.File.Decls {
			b.matchDeclSymbols(decl, want, found)
		}
	}
	for _, s := range b.lu.Spec.Symbols {
		if !found[s] {
			return fmt.Errorf("go2lean: unit %s listed symbol %q not found in unit files", b.lu.Spec.Name, s)
		}
	}
	return nil
}

func (b *unitBuilder) matchDeclSymbols(decl ast.Decl, want, found map[string]bool) {
	switch d := decl.(type) {
	case *ast.FuncDecl:
		fn, ok := b.lu.Pkg.TypesInfo.Defs[d.Name].(*types.Func)
		if !ok {
			return
		}
		for sym := range want {
			if ir.MatchesSymbol(fn, sym) {
				found[sym] = true
				b.enqueueFunc(fn)
			}
		}
	case *ast.GenDecl:
		b.matchGenSymbols(d, want, found)
	}
}

func (b *unitBuilder) matchGenSymbols(gd *ast.GenDecl, want, found map[string]bool) {
	for _, spec := range gd.Specs {
		vs, ok := spec.(*ast.ValueSpec)
		if !ok {
			continue
		}
		for _, id := range vs.Names {
			if !want[id.Name] {
				continue
			}
			found[id.Name] = true
			if c, okC := b.lu.Pkg.TypesInfo.Defs[id].(*types.Const); okC {
				b.addConst(c)
			} else if v, okV := b.lu.Pkg.TypesInfo.Defs[id].(*types.Var); okV {
				b.addTable(v)
			}
		}
	}
}

func (b *unitBuilder) enqueueFunc(fn *types.Func) {
	if _, exists := b.unit.FuncByObj[fn]; exists {
		return
	}
	decl := b.idx.funcs[fn]
	fd := buildFuncDecl(fn, decl)
	b.unit.FuncByObj[fn] = fd
	b.funcQueue = append(b.funcQueue, fn)
}

func (b *unitBuilder) closeOver() error {
	for len(b.funcQueue) > 0 {
		fn := b.funcQueue[0]
		b.funcQueue = b.funcQueue[1:]
		fd := b.unit.FuncByObj[fn]
		if err := b.scanFunc(fd); err != nil {
			return err
		}
	}
	return b.scanTables()
}

func (b *unitBuilder) scanFunc(fd *ir.FuncDecl) error {
	for _, p := range fd.Params {
		b.collectTypeRefs(p.Type)
	}
	for _, r := range fd.Returns {
		b.collectTypeRefs(r.Type)
	}
	if fd.Decl == nil || fd.Decl.Body == nil {
		return nil
	}
	callSet := make(map[*types.Func]bool)
	var firstErr error
	ast.Inspect(fd.Decl.Body, func(n ast.Node) bool {
		if firstErr != nil || n == nil {
			return false
		}
		firstErr = b.scanNode(n, fd, callSet)
		return firstErr == nil
	})
	return firstErr
}

func (b *unitBuilder) scanNode(n ast.Node, fd *ir.FuncDecl, callSet map[*types.Func]bool) error {
	if e, isExpr := n.(ast.Expr); isExpr {
		if tv, ok := b.lu.Pkg.TypesInfo.Types[e]; ok && tv.Type != nil {
			b.collectTypeRefs(tv.Type)
		}
	}
	switch x := n.(type) {
	case *ast.CallExpr:
		b.recordCall(x, fd, callSet)
	case *ast.Ident:
		return b.recordIdentRef(x)
	case *ast.SelectorExpr:
		b.recordSelectorRef(x)
	}
	return nil
}

func (b *unitBuilder) recordCall(call *ast.CallExpr, fd *ir.FuncDecl, callSet map[*types.Func]bool) {
	callee, _ := checker.ResolveCallTarget(b.lu.Pkg, call)
	if callee == nil {
		return
	}
	if callee.Pkg() == b.lu.Pkg.Types {
		if !callSet[callee] {
			callSet[callee] = true
			fd.Calls = append(fd.Calls, callee)
		}
		b.enqueueFunc(callee)
		return
	}
	b.recordExternalPkg(callee.Pkg())
}

func (b *unitBuilder) recordIdentRef(id *ast.Ident) error {
	obj := b.lu.Pkg.TypesInfo.Uses[id]
	if obj == nil {
		return nil
	}
	if obj.Pkg() != b.lu.Pkg.Types {
		b.recordExternalPkg(obj.Pkg())
		return nil
	}
	switch o := obj.(type) {
	case *types.Const:
		if o.Parent() == b.lu.Pkg.Types.Scope() {
			b.addConst(o)
		}
	case *types.Var:
		if o.Parent() == b.lu.Pkg.Types.Scope() {
			if b.idx.vars[o] == nil {
				return fmt.Errorf("go2lean: %s: package global %q lacks pure initializer",
					loader.FileForPos(b.lu.Pkg, b.ws.RepoRoot, id), o.Name())
			}
			b.addTable(o)
		}
	case *types.TypeName:
		b.addTypeName(o)
	}
	return nil
}

func (b *unitBuilder) recordSelectorRef(sel *ast.SelectorExpr) {
	if obj := b.lu.Pkg.TypesInfo.Uses[sel.Sel]; obj != nil && obj.Pkg() != b.lu.Pkg.Types {
		b.recordExternalPkg(obj.Pkg())
	}
}

func (b *unitBuilder) scanTables() error {
	for _, tb := range b.unit.TableByObj {
		b.collectTypeRefs(tb.Obj.Type())
		if tb.InitExpr == nil {
			continue
		}
		ast.Inspect(tb.InitExpr, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				if c, okC := b.lu.Pkg.TypesInfo.Uses[id].(*types.Const); okC && c.Pkg() == b.lu.Pkg.Types {
					b.addConst(c)
				}
			}
			return true
		})
	}
	return nil
}

func (b *unitBuilder) collectTypeRefs(t types.Type) {
	if t == nil {
		return
	}
	if b.collectNamedOrAliasRef(t) {
		return
	}
	switch u := t.(type) {
	case *types.Pointer:
		b.collectTypeRefs(u.Elem())
	case *types.Slice:
		b.collectTypeRefs(u.Elem())
	case *types.Array:
		b.collectTypeRefs(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			b.collectTypeRefs(f.Type())
		}
	}
}

func (b *unitBuilder) collectNamedOrAliasRef(t types.Type) bool {
	switch u := t.(type) {
	case *types.Named:
		b.collectNamedRef(u)
		return true
	case *types.Alias:
		if u.Obj().Pkg() == b.lu.Pkg.Types {
			b.addTypeName(u.Obj())
		} else {
			b.recordExternalPkg(u.Obj().Pkg())
		}
		b.collectTypeRefs(types.Unalias(u))
		return true
	default:
		return false
	}
}

func (b *unitBuilder) collectNamedRef(u *types.Named) {
	if u.Obj().Pkg() == b.lu.Pkg.Types {
		if _, seen := b.unit.TypeByObj[u.Obj()]; seen {
			return
		}
		b.addTypeName(u.Obj())
		b.collectTypeRefs(u.Underlying())
		return
	}
	b.recordExternalPkg(u.Obj().Pkg())
}

func (b *unitBuilder) addTypeName(tn *types.TypeName) {
	if _, exists := b.unit.TypeByObj[tn]; exists || tn.Pkg() != b.lu.Pkg.Types {
		return
	}
	td := &ir.TypeDecl{
		GoName:   tn.Name(),
		LeanName: sanitize.Ident(tn.Name()),
		Obj:      tn,
		IsAlias:  tn.IsAlias(),
		Type:     tn.Type(),
	}
	if tn.IsAlias() {
		if st, ok := types.Unalias(tn.Type()).(*types.Struct); ok {
			td.IsStruct = true
			td.Struct = st
		}
	} else if st, ok := tn.Type().Underlying().(*types.Struct); ok {
		td.IsStruct = true
		td.Struct = st
	}
	b.unit.TypeByObj[tn] = td
	if tn.IsAlias() {
		if al, ok := tn.Type().(*types.Alias); ok {
			b.collectTypeRefs(al.Rhs())
		}
		b.collectTypeRefs(types.Unalias(tn.Type()))
		return
	}
	b.collectTypeRefs(tn.Type().Underlying())
}

func (b *unitBuilder) addConst(c *types.Const) {
	if _, exists := b.unit.ConstByObj[c]; exists {
		return
	}
	b.unit.ConstByObj[c] = &ir.ConstDecl{
		GoName:   c.Name(),
		LeanName: sanitize.Ident(c.Name()),
		Obj:      c,
	}
}

func (b *unitBuilder) addTable(v *types.Var) {
	if _, exists := b.unit.TableByObj[v]; exists {
		return
	}
	b.unit.TableByObj[v] = &ir.TableDecl{
		GoName:   v.Name(),
		LeanName: sanitize.Ident(v.Name()),
		Obj:      v,
		InitExpr: b.idx.vars[v],
	}
}

func (b *unitBuilder) recordExternalPkg(pkg *types.Package) {
	if pkg == nil {
		return
	}
	if depUnit, ok := b.ws.PkgToUnit[pkg.Path()]; ok && depUnit != b.unit.Spec.Name {
		b.depSet[depUnit] = true
	}
}

func buildFuncDecl(fn *types.Func, decl *ast.FuncDecl) *ir.FuncDecl {
	sig, _ := fn.Type().(*types.Signature)
	params := buildParamSpecs(sig)
	rets := buildRetSpecs(sig)
	return &ir.FuncDecl{
		GoKey:    ir.FuncKey(fn),
		GoName:   fn.Name(),
		LeanName: ir.LeanFuncName(fn),
		Obj:      fn,
		Decl:     decl,
		Params:   params,
		Returns:  rets,
	}
}

func buildParamSpecs(sig *types.Signature) []ir.ParamSpec {
	var out []ir.ParamSpec
	if recv := sig.Recv(); recv != nil {
		out = append(out, makeParamSpec(recv, "recv"))
	}
	idx := 0
	for v := range sig.Params().Variables() {
		out = append(out, makeParamSpec(v, fmt.Sprintf("arg%d", idx)))
		idx++
	}
	return out
}

func makeParamSpec(v *types.Var, fallback string) ir.ParamSpec {
	name := v.Name()
	if name == "" || name == "_" {
		name = fallback
	}
	_, isPtr := v.Type().(*types.Pointer)
	return ir.ParamSpec{
		GoName:   name,
		LeanName: sanitize.Ident(name),
		Obj:      v,
		Type:     v.Type(),
		IsPtr:    isPtr,
	}
}

func buildRetSpecs(sig *types.Signature) []ir.RetSpec {
	rs := sig.Results()
	out := make([]ir.RetSpec, 0, rs.Len())
	for v := range rs.Variables() {
		lean := ""
		if v.Name() != "" && v.Name() != "_" {
			lean = sanitize.Ident(v.Name())
		}
		out = append(out, ir.RetSpec{
			GoName:   v.Name(),
			LeanName: lean,
			Obj:      v,
			Type:     v.Type(),
		})
	}
	return out
}

func finalizeUnitOrder(unit *ir.UnitIR, depSet map[string]bool) error {
	unit.Deps = sortedKeys(depSet)
	unit.Types = topoSortTypes(unit)
	unit.Consts = sortConsts(unit)
	unit.Tables = sortTables(unit)
	funcs, err := topoSortFuncs(unit)
	if err != nil {
		return err
	}
	unit.Funcs = funcs
	return nil
}

func topoSortTypes(unit *ir.UnitIR) []*ir.TypeDecl {
	all := make([]*ir.TypeDecl, 0, len(unit.TypeByObj))
	for _, td := range unit.TypeByObj {
		all = append(all, td)
	}
	sort.Slice(all, func(i, j int) bool { return all[i].GoName < all[j].GoName })
	visited := make(map[*types.TypeName]bool, len(all))
	out := make([]*ir.TypeDecl, 0, len(all))
	var visit func(td *ir.TypeDecl)
	visit = func(td *ir.TypeDecl) {
		if visited[td.Obj] {
			return
		}
		visited[td.Obj] = true
		for _, dep := range directTypeDeps(typeDepRoot(td), unit.TypeByObj) {
			visit(dep)
		}
		out = append(out, td)
	}
	for _, td := range all {
		visit(td)
	}
	return out
}

func typeDepRoot(td *ir.TypeDecl) types.Type {
	if td.IsAlias {
		if al, ok := td.Type.(*types.Alias); ok {
			return al.Rhs()
		}
		return types.Unalias(td.Type)
	}
	return td.Type.Underlying()
}

type typeDepCollector struct {
	byObj map[*types.TypeName]*ir.TypeDecl
	seen  map[*types.TypeName]bool
	deps  []*ir.TypeDecl
}

func (c *typeDepCollector) add(obj *types.TypeName) {
	if td, ok := c.byObj[obj]; ok && !c.seen[obj] {
		c.seen[obj] = true
		c.deps = append(c.deps, td)
	}
}

func (c *typeDepCollector) walk(cur types.Type) {
	switch u := cur.(type) {
	case *types.Named:
		c.add(u.Obj())
	case *types.Alias:
		c.add(u.Obj())
	case *types.Pointer:
		c.walk(u.Elem())
	case *types.Array:
		c.walk(u.Elem())
	case *types.Slice:
		c.walk(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			c.walk(f.Type())
		}
	}
}

func directTypeDeps(t types.Type, byObj map[*types.TypeName]*ir.TypeDecl) []*ir.TypeDecl {
	c := typeDepCollector{byObj: byObj, seen: make(map[*types.TypeName]bool)}
	c.walk(t)
	sort.Slice(c.deps, func(i, j int) bool { return c.deps[i].GoName < c.deps[j].GoName })
	return c.deps
}

func sortConsts(unit *ir.UnitIR) []*ir.ConstDecl {
	out := make([]*ir.ConstDecl, 0, len(unit.ConstByObj))
	for _, c := range unit.ConstByObj {
		out = append(out, c)
	}
	sort.Slice(out, func(i, j int) bool { return out[i].GoName < out[j].GoName })
	return out
}

func sortTables(unit *ir.UnitIR) []*ir.TableDecl {
	out := make([]*ir.TableDecl, 0, len(unit.TableByObj))
	for _, tb := range unit.TableByObj {
		out = append(out, tb)
	}
	sort.Slice(out, func(i, j int) bool { return out[i].GoName < out[j].GoName })
	return out
}

func topoSortFuncs(unit *ir.UnitIR) ([]*ir.FuncDecl, error) {
	all := make([]*ir.FuncDecl, 0, len(unit.FuncByObj))
	for _, f := range unit.FuncByObj {
		all = append(all, f)
	}
	sort.Slice(all, func(i, j int) bool { return all[i].GoKey < all[j].GoKey })
	state := make(map[*types.Func]int, len(all))
	out := make([]*ir.FuncDecl, 0, len(all))
	var visit func(fd *ir.FuncDecl) error
	visit = func(fd *ir.FuncDecl) error {
		if state[fd.Obj] == 2 {
			return nil
		}
		state[fd.Obj] = 1
		if err := visitCallees(unit, fd, state, visit); err != nil {
			return err
		}
		state[fd.Obj] = 2
		out = append(out, fd)
		return nil
	}
	for _, fd := range all {
		if err := visit(fd); err != nil {
			return nil, err
		}
	}
	return out, nil
}

func visitCallees(unit *ir.UnitIR, fd *ir.FuncDecl, state map[*types.Func]int, visit func(*ir.FuncDecl) error) error {
	callees := sortedCallees(fd.Calls, unit.FuncByObj)
	for _, callee := range callees {
		if callee == fd.Obj {
			fd.SelfRecursive = true
			measure, measureType, err := checker.ValidateDecreasesAnnotation(unit, fd)
			if err != nil {
				return err
			}
			fd.DecreasesParam = measure
			fd.DecreasesType = measureType
			continue
		}
		if state[callee] == 1 {
			return fmt.Errorf("go2lean: unit %s mutual recursion between %s and %s rejected",
				unit.Spec.Name, fd.GoKey, callee.Name())
		}
		if err := visit(unit.FuncByObj[callee]); err != nil {
			return err
		}
	}
	return nil
}

func sortedCallees(calls []*types.Func, local map[*types.Func]*ir.FuncDecl) []*types.Func {
	out := make([]*types.Func, 0, len(calls))
	for _, c := range calls {
		if _, ok := local[c]; ok {
			out = append(out, c)
		}
	}
	sort.Slice(out, func(i, j int) bool { return ir.FuncKey(out[i]) < ir.FuncKey(out[j]) })
	return out
}

func indexPackage(pkg *packages.Package) *pkgIndex {
	idx := &pkgIndex{
		funcs:  make(map[*types.Func]*ast.FuncDecl),
		vars:   make(map[*types.Var]ast.Expr),
		consts: make(map[*types.Const]*ast.ValueSpec),
		types:  make(map[*types.TypeName]*ast.TypeSpec),
	}
	for _, f := range pkg.Syntax {
		for _, decl := range f.Decls {
			indexDecl(pkg, decl, idx)
		}
	}
	return idx
}

func indexDecl(pkg *packages.Package, decl ast.Decl, idx *pkgIndex) {
	switch d := decl.(type) {
	case *ast.FuncDecl:
		if fn, ok := pkg.TypesInfo.Defs[d.Name].(*types.Func); ok {
			idx.funcs[fn] = d
		}
	case *ast.GenDecl:
		indexGenDecl(pkg, d, idx)
	}
}

func indexGenDecl(pkg *packages.Package, gd *ast.GenDecl, idx *pkgIndex) {
	for _, spec := range gd.Specs {
		switch sp := spec.(type) {
		case *ast.ValueSpec:
			indexValueSpec(pkg, sp, idx)
		case *ast.TypeSpec:
			if tn, ok := pkg.TypesInfo.Defs[sp.Name].(*types.TypeName); ok {
				idx.types[tn] = sp
			}
		}
	}
}

func indexValueSpec(pkg *packages.Package, sp *ast.ValueSpec, idx *pkgIndex) {
	for i, id := range sp.Names {
		switch obj := pkg.TypesInfo.Defs[id].(type) {
		case *types.Const:
			idx.consts[obj] = sp
		case *types.Var:
			if i < len(sp.Values) {
				idx.vars[obj] = sp.Values[i]
			}
		}
	}
}

func registerSummaries(unit *ir.UnitIR, summaries map[*types.Func]*ir.FuncSummary) {
	for _, fn := range unit.Funcs {
		sig, ok := fn.Obj.Type().(*types.Signature)
		hasRecv := ok && sig.Recv() != nil
		summaries[fn.Obj] = &ir.FuncSummary{
			UnitName:      unit.Spec.Name,
			LeanName:      fn.LeanName,
			MutParamIdx:   fn.MutParamIdx,
			MutParamSet:   fn.MutParamSet,
			ReadBeforeMut: fn.ReadBeforeMut,
			NumParams:     len(fn.Params),
			NumReturns:    len(fn.Returns),
			HasReceiver:   hasRecv,
		}
	}
}

func sortedKeys(m map[string]bool) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}
