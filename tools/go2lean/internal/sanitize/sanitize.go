// Package sanitize mangles Go identifiers and comments so emitted Lean 4.16 files
// contain zero Lean keyword collisions and zero forbidden proof-escape tokens.
package sanitize

import "strings"

type tokenReplacement struct {
	needle string
	repl   string
}

// forbiddenSubstrings lists forbidden proof-escape tokens (longest first) that
// must never appear even as case-insensitive substrings in emitted Lean files.
var forbiddenSubstrings = []tokenReplacement{
	{needle: "native_decide", repl: "nat_dec_m"},
	{needle: "implemented_by", repl: "impl_by_m"},
	{needle: "partial", repl: "par_tial_m"},
	{needle: "extern", repl: "ext_ern_m"},
	{needle: "unsafe", repl: "un_safe_m"},
	{needle: "sorry", repl: "sor_ry_m"},
	{needle: "axiom", repl: "ax_iom_m"},
}

// scanForbiddenTokens lists exact forbidden patterns checked post-emission.
var scanForbiddenTokens = []string{
	"partial def",
	"sorry",
	"axiom",
	"unsafe",
	"extern",
	"native_decide",
	"implemented_by",
}

// leanReserved lists Lean 4 keywords and Spec.GoModel.Runtime helper names that
// must be mangled when used as Go identifiers to avoid syntax errors or shadowing.
var leanReserved = map[string]bool{
	"abbrev": true, "as": true, "at": true, "attribute": true,
	"break": true, "by": true, "calc": true, "catch": true,
	"class": true, "continue": true, "decreasing_by": true, "def": true,
	"deriving": true, "do": true, "elab": true, "else": true,
	"end": true, "example": true, "exists": true, "export": true,
	"extends": true, "false": true, "finally": true, "for": true,
	"forall": true, "from": true, "fun": true, "have": true,
	"if": true, "import": true, "in": true, "inductive": true,
	"infix": true, "infixl": true, "infixr": true, "instance": true,
	"is": true, "lemma": true, "let": true, "local": true,
	"macro": true, "match": true, "mut": true, "mutual": true,
	"namespace": true, "nofun": true, "nomatch": true, "noncomputable": true,
	"notation": true, "of": true, "opaque": true, "open": true,
	"postfix": true, "prefix": true, "prelude": true, "private": true,
	"Prop": true, "protected": true, "rec": true, "return": true,
	"scoped": true, "section": true, "set_option": true, "show": true,
	"Sort": true, "structure": true, "syntax": true, "termination_by": true,
	"then": true, "theorem": true, "throw": true, "true": true,
	"try": true, "type": true, "Type": true, "universe": true,
	"variable": true, "where": true, "while": true, "with": true,
	// Builtin types and Runtime API helpers to avoid shadowing.
	"Unit": true, "Bool": true, "Int": true, "Nat": true, "Sum": true,
	"UInt8": true, "UInt16": true, "UInt32": true, "UInt64": true,
	"Int8": true, "Int16": true, "Int32": true, "Int64": true,
	"Array": true, "GoSlice": true, "LoopCtl": true,
	"u8": true, "u16": true, "u32": true, "u64": true,
	"i8": true, "i16": true, "i32": true, "i64": true,
	"boolToU8": true, "getArr": true, "setArr": true, "mkArr": true,
	"sliceOf": true, "subSlice": true, "sGet": true, "sSet": true,
	"sLen": true, "sCopy": true, "arrCopy": true,
	"sGetLE16": true, "sGetLE32": true, "sGetLE64": true,
	"sGetBE16": true, "sGetBE32": true, "sGetBE64": true,
	"sPutLE16": true, "sPutLE32": true, "sPutLE64": true,
	"sPutBE16": true, "sPutBE32": true, "sPutBE64": true,
	"forRange": true, "forRangeStep": true, "forDown": true, "forFuel": true,
	"forRangeCtl": true, "forRangeStepCtl": true, "forDownCtl": true, "forFuelCtl": true,
	"mul64": true, "add64": true, "sub64": true,
	"rotl32": true, "rotr32": true, "rotl64": true, "rotr64": true,
}

// Ident deterministically sanitizes a Go identifier for Lean 4 emission.
func Ident(name string) string {
	if name == "" || name == "_" {
		return "_"
	}
	out := mangleForbiddenSubstrings(name)
	if leanReserved[out] {
		out += "_go"
	}
	return out
}

// Comment sanitizes text placed inside Lean comments so zero forbidden tokens
// or em-dashes appear anywhere in generated Lean files.
func Comment(text string) string {
	cleaned := strings.ReplaceAll(text, "\u2014", "-")
	return mangleForbiddenSubstrings(cleaned)
}

// ScanForbidden checks emitted Lean source text for any forbidden proof-escape
// tokens or em-dashes and returns every matched token.
func ScanForbidden(src string) []string {
	lower := strings.ToLower(src)
	var hits []string
	for _, tok := range scanForbiddenTokens {
		if strings.Contains(lower, tok) {
			hits = append(hits, tok)
		}
	}
	if strings.ContainsRune(src, '\u2014') {
		hits = append(hits, "em-dash")
	}
	return hits
}

func mangleForbiddenSubstrings(s string) string {
	out := s
	for _, tr := range forbiddenSubstrings {
		out = replaceCaseInsensitive(out, tr.needle, tr.repl)
	}
	return out
}

func replaceCaseInsensitive(s, needle, repl string) string {
	nLen := len(needle)
	if nLen == 0 || len(s) < nLen {
		return s
	}
	lower := strings.ToLower(s)
	if !strings.Contains(lower, needle) {
		return s
	}
	var b strings.Builder
	i := 0
	for i < len(s) {
		idx := strings.Index(lower[i:], needle)
		if idx < 0 {
			b.WriteString(s[i:])
			break
		}
		b.WriteString(s[i : i+idx])
		b.WriteString(repl)
		i += idx + nLen
	}
	return b.String()
}
