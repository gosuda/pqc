package ir

import "encoding/json"

// Type identifies a fixed-width scalar or fixed-length array pointer parameter in Kernel IR.
type Type string

const (
	TypeI16      Type = "int16"
	TypeI32      Type = "int32"
	TypeI64      Type = "int64"
	TypeU8       Type = "uint8"
	TypeU16      Type = "uint16"
	TypeU32      Type = "uint32"
	TypeU64      Type = "uint64"
	TypePtr8U64  Type = "*[8]uint64"
	TypePtr25U64 Type = "*[25]uint64"
)

// Label classifies a parameter or value as public or secret for IR-level sanity checks.
type Label string

const (
	LabelPublic Label = "public"
	LabelSecret Label = "secret"
)

// Interval tracks a conservative inclusive range [Min, Max] (or [Min, MaxU64] when MaxU64 > 0).
type Interval struct {
	Min    int64  `json:"min"`
	Max    int64  `json:"max,omitempty"`
	MaxU64 uint64 `json:"max_u64,omitempty"`
}

// Param describes a kernel function parameter.
type Param struct {
	Name       string   `json:"name"`
	Type       Type     `json:"type"`
	Label      Label    `json:"label"`
	Range      Interval `json:"range,omitzero"`
	AliasGroup string   `json:"alias_group,omitempty"`
}

// OpKind identifies an IR operation emitted by the untrusted Go builder DSL.
type OpKind string

const (
	OpConst  OpKind = "const"
	OpAdd    OpKind = "add"
	OpSub    OpKind = "sub"
	OpMul    OpKind = "mul"
	OpMul64  OpKind = "mul64"
	OpShl    OpKind = "shl"
	OpAShr   OpKind = "ashr"
	OpLShr   OpKind = "lshr"
	OpAnd    OpKind = "and"
	OpOr     OpKind = "or"
	OpXor    OpKind = "xor"
	OpCast   OpKind = "cast"
	OpLoad   OpKind = "load"
	OpStore  OpKind = "store"
	OpRotL64 OpKind = "rotl64"
	OpNot    OpKind = "not"
)

// Inst represents one SSA instruction in a straight-line or unrolled kernel body.
type Inst struct {
	Dst    string   `json:"dst,omitempty"`
	Dst2   string   `json:"dst2,omitempty"`
	Op     OpKind   `json:"op"`
	Type   Type     `json:"type"`
	Args   []string `json:"args,omitempty"`
	Imm    int64    `json:"imm,omitempty"`
	ImmU64 uint64   `json:"imm_u64,omitempty"`
	Idx    int      `json:"idx,omitempty"`
}

// Kernel defines a canonical, JSON-serializable micro-kernel IR unit.
type Kernel struct {
	Name       string      `json:"name"`
	Package    string      `json:"package"`
	Params     []Param     `json:"params"`
	ReturnType Type        `json:"return_type,omitempty"`
	ReturnExpr string      `json:"return_expr,omitempty"`
	Disjoint   [][2]string `json:"disjoint,omitempty"`
	EmitUnsafe bool        `json:"emit_unsafe"`
	Body       []Inst      `json:"body"`
}

// MarshalCanonical serializes k as deterministic indented JSON with trailing newline.
func (k Kernel) MarshalCanonical() ([]byte, error) {
	raw, err := json.MarshalIndent(k, "", "  ")
	if err != nil {
		return nil, err
	}
	return append(raw, '\n'), nil
}
