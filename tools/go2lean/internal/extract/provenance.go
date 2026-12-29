package extract

import (
	"fmt"
	"go/token"
	"sort"

	"gosuda.org/pqc/tools/go2lean/internal/ir"
	"gosuda.org/pqc/tools/go2lean/internal/loader"
)

type provCollector struct {
	ws    *loader.Workspace
	lu    *loader.LoadedUnit
	unit  *ir.UnitIR
	seen  map[string]bool
	extra map[string]loader.FileProvenance
}

func collectUnitProvenance(ws *loader.Workspace, lu *loader.LoadedUnit, unit *ir.UnitIR) error {
	c := provCollector{
		ws:    ws,
		lu:    lu,
		unit:  unit,
		seen:  make(map[string]bool, len(lu.Files)),
		extra: make(map[string]loader.FileProvenance),
	}
	prov := make([]loader.FileProvenance, 0, len(lu.Files))
	for _, fp := range lu.Files {
		if ws.ExcludedSet[fp.RelPath] {
			return fmt.Errorf("go2lean: unit %s includes file %q listed in excluded_files", unit.Spec.Name, fp.RelPath)
		}
		if !c.seen[fp.RelPath] {
			c.seen[fp.RelPath] = true
			prov = append(prov, fp)
		}
	}
	if err := c.collectDecls(); err != nil {
		return err
	}
	keys := make([]string, 0, len(c.extra))
	for k := range c.extra {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		prov = append(prov, c.extra[k])
	}
	unit.Provenance = prov
	return nil
}

func (c *provCollector) collectDecls() error {
	for _, td := range c.unit.Types {
		if err := c.record(td.GoName, td.Obj.Pos()); err != nil {
			return err
		}
	}
	for _, cd := range c.unit.Consts {
		if err := c.record(cd.GoName, cd.Obj.Pos()); err != nil {
			return err
		}
	}
	for _, tb := range c.unit.Tables {
		if err := c.record(tb.GoName, tb.Obj.Pos()); err != nil {
			return err
		}
	}
	for _, fd := range c.unit.Funcs {
		if err := c.record(fd.GoKey, fd.Obj.Pos()); err != nil {
			return err
		}
	}
	return nil
}

func (c *provCollector) record(symName string, pos token.Pos) error {
	rel, ok := loader.RelPathForPos(c.lu.Pkg, c.ws.RepoRoot, pos)
	if !ok {
		return nil
	}
	if c.ws.ExcludedSet[rel] {
		return fmt.Errorf("go2lean: unit %s symbol %q pulled from excluded file %q", c.unit.Spec.Name, symName, rel)
	}
	if c.seen[rel] {
		return nil
	}
	fp, found := c.lu.AllFilesByRel[rel]
	if !found {
		return fmt.Errorf("go2lean: unit %s symbol %q file %q missing provenance", c.unit.Spec.Name, symName, rel)
	}
	c.seen[rel] = true
	c.extra[rel] = fp
	return nil
}
