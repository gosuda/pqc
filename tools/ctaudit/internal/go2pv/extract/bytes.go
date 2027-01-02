package extract

import (
	"fmt"
	"go/constant"
	"go/types"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// ByteRun represents a contiguous constant byte sequence stored into a fixed array
// via *ssa.IndexAddr + *ssa.Store of integer *ssa.Const inside a single basic block.
type ByteRun struct {
	Start int
	Value string
}

// ReconstructByteRuns inspects every basic block of fn and extracts all contiguous
// runs of constant byte stores (length >= 3) written via *ssa.IndexAddr, grouped
// per destination array base so distinct local arrays cannot collide.
func ReconstructByteRuns(fn *ssa.Function) []ByteRun {
	if fn == nil {
		return nil
	}
	var all []ByteRun
	for _, blk := range fn.Blocks {
		bases, byBase := collectBlockByteStores(blk)
		for _, base := range bases {
			all = append(all, groupContiguousBytes(byBase[base])...)
		}
	}
	return all
}

func collectBlockByteStores(blk *ssa.BasicBlock) ([]ssa.Value, map[ssa.Value]map[int]byte) {
	var order []ssa.Value
	byBase := make(map[ssa.Value]map[int]byte)
	for _, instr := range blk.Instrs {
		st, ok := instr.(*ssa.Store)
		if !ok {
			continue
		}
		base, idx, ok := constIndexAddr(st.Addr)
		if !ok {
			continue
		}
		b, ok := constByteVal(st.Val)
		if !ok {
			continue
		}
		m, exists := byBase[base]
		if !exists {
			m = make(map[int]byte)
			byBase[base] = m
			order = append(order, base)
		}
		m[idx] = b
	}
	return order, byBase
}

func constIndexAddr(addr ssa.Value) (ssa.Value, int, bool) {
	ia, ok := addr.(*ssa.IndexAddr)
	if !ok {
		return nil, 0, false
	}
	c, ok := ia.Index.(*ssa.Const)
	if !ok || c.Value == nil {
		return nil, 0, false
	}
	v, ok := constant.Int64Val(c.Value)
	return ia.X, int(v), ok
}

func constByteVal(val ssa.Value) (byte, bool) {
	if conv, ok := val.(*ssa.Convert); ok {
		val = conv.X
	}
	c, ok := val.(*ssa.Const)
	if !ok || c.Value == nil {
		return 0, false
	}
	v, ok := constant.Int64Val(c.Value)
	if !ok || v < 0 || v > 255 {
		return 0, false
	}
	return byte(v), true
}

func groupContiguousBytes(stores map[int]byte) []ByteRun {
	if len(stores) < 3 {
		return nil
	}
	keys := slices.Sorted(maps.Keys(stores))
	var runs []ByteRun
	start := keys[0]
	buf := []byte{stores[start]}
	prev := start
	for _, k := range keys[1:] {
		if k == prev+1 {
			buf = append(buf, stores[k])
		} else {
			if len(buf) >= 3 {
				runs = append(runs, ByteRun{Start: start, Value: string(buf)})
			}
			start = k
			buf = []byte{stores[k]}
		}
		prev = k
	}
	if len(buf) >= 3 {
		runs = append(runs, ByteRun{Start: start, Value: string(buf)})
	}
	return runs
}

// ExtractCombinerFields inspects a preimage builder *Core function and returns
// the ordered struct field names (e.g., SSPQ, SSX, CTX, PKX) copied into dst
// in ascending offset order.
func ExtractCombinerFields(fn *ssa.Function) []string {
	if fn == nil {
		return nil
	}
	type fieldCopy struct {
		offset int
		name   string
	}
	var copies []fieldCopy
	seen := make(map[string]bool)
	for _, blk := range fn.Blocks {
		for _, instr := range blk.Instrs {
			st, ok := instr.(*ssa.Store)
			if !ok {
				continue
			}
			if _, ok := st.Addr.(*ssa.IndexAddr); !ok {
				continue
			}
			name, ok := sourceFieldName(st.Val)
			if !ok || seen[name] {
				continue
			}
			seen[name] = true
			copies = append(copies, fieldCopy{offset: storeOffsetHint(st.Addr), name: name})
		}
	}
	slices.SortStableFunc(copies, func(a, b fieldCopy) int {
		if a.offset < b.offset {
			return -1
		}
		if a.offset > b.offset {
			return 1
		}
		return 0
	})
	out := make([]string, 0, len(copies))
	for _, c := range copies {
		out = append(out, c.name)
	}
	return out
}

func sourceFieldName(v ssa.Value) (string, bool) {
	for range 8 {
		next, name, done := unwrapSourceFieldStep(v)
		if done {
			return name, name != ""
		}
		v = next
	}
	return "", false
}

func unwrapSourceFieldStep(v ssa.Value) (next ssa.Value, name string, done bool) {
	switch x := v.(type) {
	case *ssa.UnOp:
		return x.X, "", false
	case *ssa.IndexAddr:
		return x.X, "", false
	case *ssa.Index:
		return x.X, "", false
	case *ssa.Field:
		return nil, fieldNameFromValue(x.X, x.Field), true
	case *ssa.FieldAddr:
		n, _ := fieldNameFromPtrStruct(x.X.Type().Underlying(), x.Field)
		return nil, n, true
	case *ssa.Parameter:
		return nil, x.Name(), true
	default:
		return nil, "", true
	}
}

func fieldNameFromValue(v ssa.Value, idx int) string {
	if v == nil || v.Type() == nil {
		return ""
	}
	n, _ := fieldNameFromStruct(v.Type().Underlying(), idx)
	return n
}

func fieldNameFromStruct(u types.Type, idx int) (string, bool) {
	st, ok := u.(*types.Struct)
	if !ok || idx < 0 || idx >= st.NumFields() {
		return fmt.Sprintf("field_%d", idx), true
	}
	return st.Field(idx).Name(), true
}

func fieldNameFromPtrStruct(u types.Type, idx int) (string, bool) {
	if p, ok := u.(*types.Pointer); ok {
		return fieldNameFromStruct(p.Elem().Underlying(), idx)
	}
	return fmt.Sprintf("field_%d", idx), true
}

func constIntVal(v ssa.Value) (int, bool) {
	c, ok := v.(*ssa.Const)
	if !ok || c.Value == nil {
		return 0, false
	}
	n, ok := constant.Int64Val(c.Value)
	return int(n), ok
}

func storeOffsetHint(addr ssa.Value) int {
	ia, ok := addr.(*ssa.IndexAddr)
	if !ok {
		return 0
	}
	if n, ok := constIntVal(ia.Index); ok {
		return n
	}
	if bin, ok := ia.Index.(*ssa.BinOp); ok {
		if n, ok := constIntVal(bin.X); ok {
			return n
		}
		if n, ok := constIntVal(bin.Y); ok {
			return n
		}
	}
	return 0
}

// ExtractHKDFOutputDomains unrolls a constant []hkdfOutput slice literal passed
// to cascade.hkdfExpandDomains and returns the ordered domain strings stored in
// each element's field 0.
func ExtractHKDFOutputDomains(sliceArg ssa.Value) ([]string, bool) {
	if un, ok := sliceArg.(*ssa.UnOp); ok {
		sliceArg = un.X
	}
	sl, ok := sliceArg.(*ssa.Slice)
	if !ok {
		return nil, false
	}
	if out, ok := collectIndexedStringFields(sl.Referrers()); ok {
		return out, true
	}
	if alloc, ok := sl.X.(*ssa.Alloc); ok {
		return collectIndexedStringFields(alloc.Referrers())
	}
	return nil, false
}

func collectIndexedStringFields(refs *[]ssa.Instruction) ([]string, bool) {
	if refs == nil {
		return nil, false
	}
	byIdx := make(map[int]string)
	for _, r := range *refs {
		ia, ok := r.(*ssa.IndexAddr)
		if !ok {
			continue
		}
		_, idx, ok := constIndexAddr(ia)
		if !ok {
			continue
		}
		if s, ok := findStringFieldStore(ia); ok {
			byIdx[idx] = s
		}
	}
	if len(byIdx) == 0 {
		return nil, false
	}
	keys := slices.Sorted(maps.Keys(byIdx))
	out := make([]string, 0, len(keys))
	for _, k := range keys {
		out = append(out, byIdx[k])
	}
	return out, true
}

func findStringFieldStore(elemAddr *ssa.IndexAddr) (string, bool) {
	refs := elemAddr.Referrers()
	if refs == nil {
		return "", false
	}
	for _, r := range *refs {
		if fa, ok := r.(*ssa.FieldAddr); ok && fa.Field == 0 {
			if s, ok := storedConstString(fa); ok {
				return s, true
			}
		}
		if st, ok := r.(*ssa.Store); ok && st.Addr == elemAddr {
			if s, ok := findStructLiteralField0(st.Val); ok {
				return s, true
			}
		}
	}
	return "", false
}

func findStructLiteralField0(val ssa.Value) (string, bool) {
	un, ok := val.(*ssa.UnOp)
	if !ok {
		return "", false
	}
	alloc, ok := un.X.(*ssa.Alloc)
	if !ok || alloc.Referrers() == nil {
		return "", false
	}
	for _, r := range *alloc.Referrers() {
		if fa, ok := r.(*ssa.FieldAddr); ok && fa.Field == 0 {
			if s, ok := storedConstString(fa); ok {
				return s, true
			}
		}
	}
	return "", false
}

func storedConstString(addr *ssa.FieldAddr) (string, bool) {
	refs := addr.Referrers()
	if refs == nil {
		return "", false
	}
	for _, r := range *refs {
		st, ok := r.(*ssa.Store)
		if !ok {
			continue
		}
		if s, ok := constStringVal(st.Val); ok {
			return s, true
		}
	}
	return "", false
}

// constStringVal extracts a Go string constant from an SSA value, following
// trivial conversions or slice/load wrappers where constant.
func constStringVal(v ssa.Value) (string, bool) {
	switch x := v.(type) {
	case *ssa.Const:
		if x.Value != nil && x.Value.Kind() == constant.String {
			return constant.StringVal(x.Value), true
		}
	case *ssa.Convert:
		return constStringVal(x.X)
	case *ssa.ChangeType:
		return constStringVal(x.X)
	}
	return "", false
}
