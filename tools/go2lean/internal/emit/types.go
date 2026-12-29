// Package emit lowers verified Go2Lean-Pure IR into total, deterministic Lean 4.16 modules.
package emit

import (
	"fmt"
	"go/constant"
	"go/types"
	"strings"

	"gosuda.org/pqc/tools/go2lean/internal/ir"
	"gosuda.org/pqc/tools/go2lean/internal/sanitize"
)

type emitter struct {
	unit      *ir.UnitIR
	summaries map[*types.Func]*ir.FuncSummary
	usedRT    map[string]bool
	tmpSeq    int
	err       error
}

func (e *emitter) setErr(format string, args ...any) {
	if e.err == nil {
		e.err = fmt.Errorf(format, args...)
	}
}

func (e *emitter) rt(name string) string {
	e.usedRT[name] = true
	return name
}

func (e *emitter) fresh(prefix string) string {
	e.tmpSeq++
	return fmt.Sprintf("_%s%d", prefix, e.tmpSeq)
}

func (e *emitter) leanType(t types.Type) string {
	if t == nil {
		return "Unit"
	}
	if ptr, isPtr := t.(*types.Pointer); isPtr {
		return e.leanType(ptr.Elem())
	}
	if alias, isAlias := t.(*types.Alias); isAlias {
		return e.namedOrAliasType(alias.Obj())
	}
	if named, isNamed := t.(*types.Named); isNamed {
		return e.namedOrAliasType(named.Obj())
	}
	return e.underlyingLeanType(t.Underlying())
}

func (e *emitter) namedOrAliasType(obj *types.TypeName) string {
	name := sanitize.Ident(obj.Name())
	if obj.Pkg() == nil || obj.Pkg() == e.unit.Pkg.Types {
		return name
	}
	if depUnit, ok := e.unit.PkgToUnit[obj.Pkg().Path()]; ok {
		return e.unit.Namespace + "." + depUnit + "." + name
	}
	return e.underlyingLeanType(obj.Type().Underlying())
}

func (e *emitter) underlyingLeanType(u types.Type) string {
	switch t := u.(type) {
	case *types.Basic:
		return e.basicLean(t.Kind())
	case *types.Array:
		return "Array (" + e.leanType(t.Elem()) + ")"
	case *types.Slice:
		return "GoSlice (" + e.leanType(t.Elem()) + ")"
	case *types.Pointer:
		return e.leanType(t.Elem())
	default:
		e.setErr("go2lean: unit %s: unsupported underlying type %s", e.unit.Spec.Name, u)
		return "Unit"
	}
}

var basicLeanMap = map[types.BasicKind]string{
	types.Bool:          "Bool",
	types.UntypedBool:   "Bool",
	types.String:        "String",
	types.UntypedString: "String",
	types.Int:           "Int",
	types.UntypedInt:    "Int",
	types.UntypedRune:   "Int",
	types.Int8:          "Int8",
	types.Int16:         "Int16",
	types.Int32:         "Int32",
	types.Int64:         "Int64",
	types.Uint:          "UInt64",
	types.Uint64:        "UInt64",
	types.Uint8:         "UInt8",
	types.Uint16:        "UInt16",
	types.Uint32:        "UInt32",
}

func (e *emitter) basicLean(k types.BasicKind) string {
	if s, ok := basicLeanMap[k]; ok {
		return s
	}
	e.setErr("go2lean: unit %s: unsupported basic type kind %v", e.unit.Spec.Name, k)
	return "Int"
}

func basicLeanType(k types.BasicKind) string {
	if s, ok := basicLeanMap[k]; ok {
		return s
	}
	return "Int"
}

func (e *emitter) zeroVal(t types.Type) string {
	if t == nil {
		e.setErr("go2lean: unit %s: zero value requested for nil type", e.unit.Spec.Name)
		return "()"
	}
	if ptr, isPtr := t.(*types.Pointer); isPtr {
		return e.zeroVal(ptr.Elem())
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return e.basicZeroVal(u.Kind())
	case *types.Array:
		return fmt.Sprintf("(%s %d %s)", e.rt("mkArr"), u.Len(), e.zeroVal(u.Elem()))
	case *types.Slice:
		return fmt.Sprintf("(%s (#[] : Array (%s)))", e.rt("sliceOf"), e.leanType(u.Elem()))
	case *types.Struct:
		return fmt.Sprintf("({} : %s)", e.leanType(t))
	default:
		e.setErr("go2lean: unit %s: unsupported zero value for type %s", e.unit.Spec.Name, t)
		return "()"
	}
}

func (e *emitter) basicZeroVal(k types.BasicKind) string {
	switch k {
	case types.Bool, types.UntypedBool:
		return "false"
	case types.String, types.UntypedString:
		return `""`
	default:
		return fmt.Sprintf("(0 : %s)", e.basicLean(k))
	}
}

func (e *emitter) constVal(val constant.Value, target types.Type) string {
	if val == nil {
		return e.zeroVal(target)
	}
	switch val.Kind() {
	case constant.Bool:
		if constant.BoolVal(val) {
			return "true"
		}
		return "false"
	case constant.String:
		return fmt.Sprintf("%q", constant.StringVal(val))
	case constant.Int:
		return e.intConstVal(val, target)
	default:
		e.setErr("go2lean: unit %s: unsupported constant kind %v", e.unit.Spec.Name, val.Kind())
		return "()"
	}
}

func (e *emitter) intConstVal(val constant.Value, target types.Type) string {
	lt := "Int"
	if target != nil {
		if b, ok := target.Underlying().(*types.Basic); ok {
			lt = basicLeanType(b.Kind())
		}
	}
	numStr := val.ExactString()
	if strings.HasPrefix(numStr, "-") && isUnsignedLean(lt) {
		return fmt.Sprintf("(%s (%s : Int))", e.rt(fromIntHelper(lt)), numStr)
	}
	return fmt.Sprintf("(%s : %s)", numStr, lt)
}

func (e *emitter) emitConvert(expr string, from, to types.Type) string {
	fl, tl, ok := basicPair(from, to)
	if !ok || fl == tl {
		return expr
	}
	if direct, okD := directConvHelper(fl, tl); okD {
		return fmt.Sprintf("(%s %s)", e.rt(direct), expr)
	}
	return e.emitViaIntConvert(expr, fl, tl)
}

func (e *emitter) emitViaIntConvert(expr, fl, tl string) string {
	if fl == "Int" {
		return fmt.Sprintf("(%s %s)", e.rt(fromIntHelper(tl)), expr)
	}
	if tl == "Int" {
		return fmt.Sprintf("(%s %s)", e.rt(toIntHelper(fl)), expr)
	}
	asInt := fmt.Sprintf("(%s %s)", e.rt(toIntHelper(fl)), expr)
	return fmt.Sprintf("(%s %s)", e.rt(fromIntHelper(tl)), asInt)
}

func basicPair(from, to types.Type) (string, string, bool) {
	if from == nil || to == nil {
		return "", "", false
	}
	fb, okF := from.Underlying().(*types.Basic)
	tb, okT := to.Underlying().(*types.Basic)
	if !okF || !okT {
		return "", "", false
	}
	return basicLeanType(fb.Kind()), basicLeanType(tb.Kind()), true
}

func (e *emitter) toIntExpr(expr string, t types.Type) string {
	if t == nil {
		return expr
	}
	b, ok := t.Underlying().(*types.Basic)
	if !ok {
		return expr
	}
	lt := basicLeanType(b.Kind())
	if lt == "Int" {
		return expr
	}
	return fmt.Sprintf("(%s %s)", e.rt(toIntHelper(lt)), expr)
}

func (e *emitter) toNatExpr(expr string, t types.Type) string {
	if t == nil {
		return fmt.Sprintf("(Int.toNat %s)", expr)
	}
	b, ok := t.Underlying().(*types.Basic)
	if !ok {
		return fmt.Sprintf("(Int.toNat %s)", expr)
	}
	switch basicLeanType(b.Kind()) {
	case "UInt8":
		return fmt.Sprintf("(UInt8.toNat %s)", expr)
	case "UInt16":
		return fmt.Sprintf("(UInt16.toNat %s)", expr)
	case "UInt32":
		return fmt.Sprintf("(UInt32.toNat %s)", expr)
	case "UInt64":
		return fmt.Sprintf("(UInt64.toNat %s)", expr)
	case "Int":
		return fmt.Sprintf("(Int.toNat %s)", expr)
	default:
		return fmt.Sprintf("(Int.toNat %s)", e.toIntExpr(expr, t))
	}
}

var directConvMap = map[string]string{
	"Bool->UInt8":    "boolToU8",
	"UInt8->UInt16":  "u8ToU16",
	"UInt8->UInt32":  "u8ToU32",
	"UInt8->UInt64":  "u8ToU64",
	"UInt16->UInt8":  "u16ToU8",
	"UInt16->UInt32": "u16ToU32",
	"UInt16->UInt64": "u16ToU64",
	"UInt32->UInt8":  "u32ToU8",
	"UInt32->UInt16": "u32ToU16",
	"UInt32->UInt64": "u32ToU64",
	"UInt64->UInt8":  "u64ToU8",
	"UInt64->UInt16": "u64ToU16",
	"UInt64->UInt32": "u64ToU32",
	"Int8->UInt8":    "i8ToU8",
	"UInt8->Int8":    "u8ToI8",
	"Int16->UInt16":  "i16ToU16",
	"UInt16->Int16":  "u16ToI16",
	"Int32->UInt32":  "i32ToU32",
	"UInt32->Int32":  "u32ToI32",
	"Int64->UInt64":  "i64ToU64",
	"UInt64->Int64":  "u64ToI64",
}

func directConvHelper(from, to string) (string, bool) {
	h, ok := directConvMap[from+"->"+to]
	return h, ok
}

var fromIntMap = map[string]string{
	"UInt8":  "u8",
	"UInt16": "u16",
	"UInt32": "u32",
	"UInt64": "u64",
	"Int8":   "i8",
	"Int16":  "i16",
	"Int32":  "i32",
	"Int64":  "i64",
}

func fromIntHelper(lt string) string {
	if h, ok := fromIntMap[lt]; ok {
		return h
	}
	return "i64"
}

var toIntMap = map[string]string{
	"UInt8":  "u8ToInt",
	"UInt16": "u16ToInt",
	"UInt32": "u32ToInt",
	"UInt64": "u64ToInt",
	"Int8":   "i8ToInt",
	"Int16":  "i16ToInt",
	"Int32":  "i32ToInt",
	"Int64":  "i64ToInt",
}

func toIntHelper(lt string) string {
	if h, ok := toIntMap[lt]; ok {
		return h
	}
	return "i64ToInt"
}

func isUnsignedLean(lt string) bool {
	return lt == "UInt8" || lt == "UInt16" || lt == "UInt32" || lt == "UInt64"
}

func (e *emitter) funcRetType(fn *ir.FuncDecl) string {
	var parts []string
	for _, idx := range fn.MutParamIdx {
		parts = append(parts, "("+e.leanType(fn.Params[idx].Type)+")")
	}
	for _, r := range fn.Returns {
		parts = append(parts, "("+e.leanType(r.Type)+")")
	}
	if len(parts) == 0 {
		return "Unit"
	}
	if len(parts) == 1 {
		return strings.TrimSuffix(strings.TrimPrefix(parts[0], "("), ")")
	}
	return strings.Join(parts, " × ")
}

func joinTuple(elems []string) string {
	if len(elems) == 0 {
		return "()"
	}
	if len(elems) == 1 {
		return elems[0]
	}
	return "(" + strings.Join(elems, ", ") + ")"
}

func joinProdType(typesList []string) string {
	if len(typesList) == 0 {
		return "Unit"
	}
	if len(typesList) == 1 {
		return typesList[0]
	}
	wrapped := make([]string, len(typesList))
	for i, t := range typesList {
		wrapped[i] = "(" + t + ")"
	}
	return strings.Join(wrapped, " × ")
}
