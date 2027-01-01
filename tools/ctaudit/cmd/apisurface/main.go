// Command apisurface inventories root-module API types from the selected build.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"go/types"
	"os"
	"path/filepath"
	"strings"

	"golang.org/x/tools/go/packages"
)

type inventory map[string]string

func main() {
	root := flag.String("root", ".", "root module directory")
	flag.Parse()
	api, err := collect(*root)
	if err == nil {
		err = json.NewEncoder(os.Stdout).Encode(api)
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

func collect(root string) (inventory, error) {
	dir, err := filepath.Abs(root)
	if err != nil {
		return nil, err
	}
	cfg := &packages.Config{Dir: dir, Mode: packages.NeedName | packages.NeedTypes, Env: append(os.Environ(), "GOWORK=off", "CGO_ENABLED=0")}
	pkgs, err := packages.Load(cfg, "./...")
	if err != nil {
		return nil, err
	}
	result := inventory{}
	for _, pkg := range pkgs {
		if len(pkg.Errors) != 0 {
			return nil, pkg.Errors[0]
		}
		if strings.Contains(pkg.PkgPath, "/internal/") || pkg.Name == "main" {
			continue
		}
		if pkg.Types == nil {
			return nil, fmt.Errorf("missing package types: %s", pkg.PkgPath)
		}
		result.addPackage(pkg.Types)
	}
	if len(result) == 0 {
		return nil, fmt.Errorf("no public packages")
	}
	return result, nil
}

func (out inventory) addPackage(pkg *types.Package) {
	q := types.RelativeTo(pkg)
	for _, name := range pkg.Scope().Names() {
		obj := pkg.Scope().Lookup(name)
		if !obj.Exported() {
			continue
		}
		path := pkg.Path() + "." + name
		out[path] = types.ObjectString(obj, q)
		if c, ok := obj.(*types.Const); ok {
			out[path] += " = " + c.Val().ExactString()
		}
		if t, ok := obj.(*types.TypeName); ok {
			out.addType(path, t.Type(), q)
		}
	}
}

func (out inventory) addType(path string, t types.Type, q types.Qualifier) {
	if st, ok := t.Underlying().(*types.Struct); ok {
		out[path] = "struct"
		for field := range st.Fields() {
			if field.Exported() {
				out[path+"."+field.Name()] = types.TypeString(field.Type(), q)
			}
		}
	}
	out.methods(path, t, q)
	if _, ok := t.Underlying().(*types.Interface); !ok {
		out.methods(path, types.NewPointer(t), q)
	}
}

func (out inventory) methods(path string, t types.Type, q types.Qualifier) {
	set := types.NewMethodSet(t)
	for method := range set.Methods() {
		obj := method.Obj()
		if !obj.Exported() {
			continue
		}
		name := path + "." + obj.Name()
		if _, recorded := out[name]; !recorded {
			out[name] = types.TypeString(t, q) + " " + types.TypeString(method.Type(), q)
		}
	}
}
