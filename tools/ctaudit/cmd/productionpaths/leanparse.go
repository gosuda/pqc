package main

import (
	"fmt"
	"maps"
	"strings"
	"unicode"
	"unicode/utf8"
)

type leanTheorem struct {
	FullName   string
	Signature  string
	Conclusion string
}

type leanModule struct {
	OpenGoModel bool
	OpenUnits   map[string]map[string]bool
	Defs        map[string]string
	Theorems    map[string]leanTheorem
}

type leanScope struct {
	isSection bool
	name      string
}

type leanParser struct {
	lines    []string
	targetNS string
	scopes   []leanScope
	mod      *leanModule
}

func parseLeanModule(path, modName string) (*leanModule, error) {
	raw, err := readInput(path)
	if err != nil {
		return nil, fmt.Errorf("read lean module %s: %w", path, err)
	}
	return parseLeanModuleText(string(raw), modName), nil
}

func parseLeanModuleText(src, modName string) *leanModule {
	p := leanParser{
		lines:    strings.Split(stripLeanCommentsAndStrings(src), "\n"),
		targetNS: refinementPrefix + modName,
		mod: &leanModule{
			OpenUnits: make(map[string]map[string]bool),
			Defs:      make(map[string]string),
			Theorems:  make(map[string]leanTheorem),
		},
	}
	for i := 0; i < len(p.lines); {
		i = p.stepLine(i)
	}
	return p.mod
}

func (p *leanParser) stepLine(i int) int {
	line := p.lines[i]
	if len(line) == 0 || line[0] == ' ' || line[0] == '\t' {
		return i + 1
	}
	trimmed := strings.TrimSpace(line)
	if p.updateScope(trimmed) {
		return i + 1
	}
	if p.currentNamespace() != p.targetNS {
		return i + 1
	}
	if strings.HasPrefix(trimmed, "open ") {
		openBlock, next := consumeBalancedOpen(p.lines, i)
		parseLeanOpenDirective(openBlock, p.mod)
		return next
	}
	return p.parseDeclAt(i, trimmed)
}

func (p *leanParser) updateScope(trimmed string) bool {
	if ns, ok := cutKeywordArg(trimmed, "namespace"); ok {
		p.pushScope(ns, false)
		return true
	}
	if sec, ok := cutOptionalDirective(trimmed, "section"); ok {
		p.pushScope(sec, true)
		return true
	}
	if endArg, ok := cutOptionalDirective(trimmed, "end"); ok {
		p.scopes = popScope(p.scopes, endArg)
		return true
	}
	return false
}

func (p *leanParser) pushScope(arg string, isSection bool) {
	if arg == "" {
		p.scopes = append(p.scopes, leanScope{isSection: isSection})
		return
	}
	for part := range strings.SplitSeq(arg, ".") {
		p.scopes = append(p.scopes, leanScope{isSection: isSection, name: part})
	}
}

func (p *leanParser) currentNamespace() string {
	var parts []string
	for _, sc := range p.scopes {
		if !sc.isSection {
			parts = append(parts, sc.name)
		}
	}
	return strings.Join(parts, ".")
}

func (p *leanParser) parseDeclAt(i int, trimmed string) int {
	kind, name, isPrivate := parseDeclHeader(trimmed)
	if kind == "" {
		return i + 1
	}
	declText, next := collectTopLevelDecl(p.lines, i)
	p.recordDecl(kind, name, isPrivate, declText)
	return next
}

func (p *leanParser) recordDecl(kind, name string, isPrivate bool, declText string) {
	if kind == "def" || kind == "abbrev" {
		p.mod.Defs[name] = declText
		return
	}
	if isPrivate {
		return
	}
	sig := splitTheoremSignature(declText)
	fullName := p.targetNS + "." + name
	p.mod.Theorems[fullName] = leanTheorem{
		FullName:   fullName,
		Signature:  sig,
		Conclusion: extractTheoremConclusion(sig),
	}
}

type leanStripper struct {
	src        string
	b          strings.Builder
	blockDepth int
	inString   bool
}

func stripLeanCommentsAndStrings(src string) string {
	s := leanStripper{src: src}
	s.b.Grow(len(src))
	for i := 0; i < len(src); {
		i = s.step(i)
	}
	return s.b.String()
}

func (s *leanStripper) step(i int) int {
	if s.inString {
		return s.stepString(i)
	}
	if s.blockDepth > 0 {
		return s.stepBlockComment(i)
	}
	return s.stepCode(i)
}

func (s *leanStripper) stepString(i int) int {
	if s.src[i] == '\\' && i+1 < len(s.src) {
		s.b.WriteString("  ")
		return i + 2
	}
	if s.src[i] == '"' {
		s.inString = false
		s.b.WriteByte(' ')
		return i + 1
	}
	s.writeBlankOrNewline(s.src[i])
	return i + 1
}

func (s *leanStripper) stepBlockComment(i int) int {
	if strings.HasPrefix(s.src[i:], "/-") {
		s.blockDepth++
		s.b.WriteString("  ")
		return i + 2
	}
	if strings.HasPrefix(s.src[i:], "-/") {
		s.blockDepth--
		s.b.WriteString("  ")
		return i + 2
	}
	s.writeBlankOrNewline(s.src[i])
	return i + 1
}

func (s *leanStripper) stepCode(i int) int {
	if strings.HasPrefix(s.src[i:], "--") {
		return s.skipLineComment(i)
	}
	if strings.HasPrefix(s.src[i:], "/-") {
		s.blockDepth = 1
		s.b.WriteString("  ")
		return i + 2
	}
	if s.src[i] == '"' {
		s.inString = true
		s.b.WriteByte(' ')
		return i + 1
	}
	s.b.WriteByte(s.src[i])
	return i + 1
}

func (s *leanStripper) skipLineComment(i int) int {
	for i < len(s.src) && s.src[i] != '\n' {
		s.b.WriteByte(' ')
		i++
	}
	return i
}

func (s *leanStripper) writeBlankOrNewline(ch byte) {
	if ch == '\n' {
		s.b.WriteByte('\n')
		return
	}
	s.b.WriteByte(' ')
}

func cutKeywordArg(line, kw string) (string, bool) {
	rest, ok := strings.CutPrefix(line, kw+" ")
	if !ok {
		return "", false
	}
	fields := strings.Fields(rest)
	if len(fields) == 0 {
		return "", false
	}
	return fields[0], true
}

func cutOptionalDirective(line, kw string) (string, bool) {
	if line == kw {
		return "", true
	}
	return cutKeywordArg(line, kw)
}

func popScope(stack []leanScope, arg string) []leanScope {
	if len(stack) == 0 {
		return stack
	}
	if arg == "" {
		return stack[:len(stack)-1]
	}
	parts := strings.Split(arg, ".")
	if len(parts) <= len(stack) {
		return stack[:len(stack)-len(parts)]
	}
	return nil
}

func consumeBalancedOpen(lines []string, start int) (string, int) {
	var parts []string
	depth := 0
	i := start
	for i < len(lines) {
		line := lines[i]
		parts = append(parts, line)
		depth += strings.Count(line, "(") - strings.Count(line, ")")
		i++
		if depth <= 0 {
			break
		}
	}
	return strings.Join(parts, " "), i
}

func parseLeanOpenDirective(stmt string, mod *leanModule) {
	rest := strings.TrimSpace(strings.TrimPrefix(strings.TrimSpace(stmt), "open"))
	rest = strings.TrimSpace(strings.TrimPrefix(rest, "scoped"))
	for len(rest) > 0 {
		tok, tail := nextOpenToken(strings.TrimSpace(rest))
		if tok == "" {
			break
		}
		var selective map[string]bool
		selective, rest = parseOptionalSelectiveList(strings.TrimSpace(tail))
		applyLeanOpen(mod, tok, selective)
	}
}

func parseOptionalSelectiveList(s string) (map[string]bool, string) {
	inner, ok := strings.CutPrefix(s, "(")
	if !ok {
		return nil, s
	}
	body, tail, found := strings.Cut(inner, ")")
	if !found {
		return nil, s
	}
	selective := make(map[string]bool)
	for item := range strings.FieldsSeq(body) {
		selective[item] = true
	}
	return selective, strings.TrimSpace(tail)
}

func applyLeanOpen(mod *leanModule, tok string, selective map[string]bool) {
	if tok == "Spec.GoModel" {
		mod.OpenGoModel = true
		return
	}
	unit, ok := strings.CutPrefix(tok, "Spec.GoModel.")
	if !ok || unit == "" || strings.Contains(unit, ".") {
		return
	}
	if selective == nil {
		mod.OpenUnits[unit] = nil
		return
	}
	existing, exists := mod.OpenUnits[unit]
	if exists && existing == nil {
		return
	}
	if existing == nil {
		existing = make(map[string]bool)
	}
	maps.Copy(existing, selective)
	mod.OpenUnits[unit] = existing
}

func nextOpenToken(s string) (string, string) {
	i := 0
	for i < len(s) && !unicode.IsSpace(rune(s[i])) && s[i] != '(' {
		i++
	}
	return s[:i], s[i:]
}

func parseDeclHeader(trimmed string) (kind, name string, isPrivate bool) {
	rest, ok := stripLeanAttributes(trimmed)
	if !ok {
		return "", "", false
	}
	fields := strings.Fields(rest)
	idx, priv := consumeDeclModifiers(fields)
	if idx+1 >= len(fields) {
		return "", "", false
	}
	switch fields[idx] {
	case "theorem", "lemma", "def", "abbrev":
		return fields[idx], fields[idx+1], priv
	default:
		return "", "", false
	}
}

func stripLeanAttributes(s string) (string, bool) {
	for strings.HasPrefix(s, "@[") {
		_, tail, ok := strings.Cut(s, "]")
		if !ok {
			return "", false
		}
		s = strings.TrimSpace(tail)
	}
	return s, true
}

func consumeDeclModifiers(fields []string) (int, bool) {
	idx := 0
	isPrivate := false
	for idx < len(fields) {
		switch fields[idx] {
		case "private":
			isPrivate = true
			idx++
		case "protected", "noncomputable", "scoped", "local":
			idx++
		default:
			return idx, isPrivate
		}
	}
	return idx, isPrivate
}

func collectTopLevelDecl(lines []string, start int) (string, int) {
	i := start + 1
	for i < len(lines) {
		line := lines[i]
		if len(line) > 0 && line[0] != ' ' && line[0] != '\t' && isTopLevelBoundary(strings.TrimSpace(line)) {
			break
		}
		i++
	}
	return strings.Join(lines[start:i], "\n"), i
}

func isTopLevelBoundary(trimmed string) bool {
	if strings.HasPrefix(trimmed, "@[") || strings.HasPrefix(trimmed, "#") {
		return true
	}
	fields := strings.Fields(trimmed)
	if len(fields) == 0 {
		return false
	}
	switch fields[0] {
	case "theorem", "lemma", "def", "abbrev", "private", "protected", "noncomputable",
		"scoped", "local", "structure", "inductive", "class", "instance", "example",
		"namespace", "section", "end", "open", "set_option", "import", "variable",
		"universe", "attribute", "opaque", "axiom":
		return true
	default:
		return false
	}
}

type sigScanner struct {
	text       string
	depth      int
	pendingLet int
	seenColon  bool
}

func splitTheoremSignature(declText string) string {
	sc := sigScanner{text: declText}
	for i := skipDeclName(declText); i < len(declText); {
		next, done := sc.advance(i)
		if done {
			return declText[:i]
		}
		i = next
	}
	return declText
}

func (sc *sigScanner) advance(i int) (int, bool) {
	r, size := utf8.DecodeRuneInString(sc.text[i:])
	if sc.updateDepth(r) {
		return i + size, false
	}
	if sc.depth > 0 {
		return i + size, false
	}
	return sc.advanceDepthZero(i, size)
}

func (sc *sigScanner) updateDepth(r rune) bool {
	if isOpenBracket(r) {
		sc.depth++
		return true
	}
	if isCloseBracket(r) {
		if sc.depth > 0 {
			sc.depth--
		}
		return true
	}
	return false
}

func (sc *sigScanner) advanceDepthZero(i, size int) (int, bool) {
	if strings.HasPrefix(sc.text[i:], ":=") {
		if sc.pendingLet > 0 {
			sc.pendingLet--
			return i + 2, false
		}
		return i, true
	}
	if sc.text[i] == ':' && isStandaloneColon(sc.text, i) {
		sc.seenColon = true
		return i + 1, false
	}
	if sc.seenColon && sc.text[i] == '|' && isSinglePipe(sc.text, i) {
		return i, true
	}
	if isLeanIdentStart(sc.text[i]) {
		return sc.consumeKeyword(i), false
	}
	return i + size, false
}

func (sc *sigScanner) consumeKeyword(i int) int {
	j := i + 1
	for j < len(sc.text) && isLeanIdentPart(sc.text[j]) {
		j++
	}
	word := sc.text[i:j]
	if word == "let" || word == "have" {
		sc.pendingLet++
	}
	return j
}

func extractTheoremConclusion(sig string) string {
	sc := sigScanner{text: sig}
	for i := skipDeclName(sig); i < len(sig); {
		r, size := utf8.DecodeRuneInString(sig[i:])
		if sc.updateDepth(r) {
			i += size
			continue
		}
		if sc.depth == 0 && sig[i] == ':' && isStandaloneColon(sig, i) {
			return sig[i+1:]
		}
		i += size
	}
	return ""
}

func skipDeclName(text string) int {
	idx := findTheoremKeyword(text)
	if idx < 0 {
		return 0
	}
	i := skipNonSpace(text, idx)
	i = skipSpace(text, i)
	return skipNameToken(text, i)
}

func findTheoremKeyword(text string) int {
	for i := skipLeadingAttributes(text); i < len(text); {
		if !isLeanIdentStart(text[i]) {
			i++
			continue
		}
		j := scanLeanIdentEnd(text, i)
		if word := text[i:j]; word == "theorem" || word == "lemma" {
			return i
		}
		i = j
	}
	return -1
}

func skipLeadingAttributes(text string) int {
	i := skipSpace(text, 0)
	for strings.HasPrefix(text[i:], "@[") {
		end := strings.IndexByte(text[i+2:], ']')
		if end < 0 {
			return i
		}
		i = skipSpace(text, i+2+end+1)
	}
	return i
}

func scanLeanIdentEnd(text string, start int) int {
	j := start + 1
	for j < len(text) && isLeanIdentPart(text[j]) {
		j++
	}
	return j
}

func skipNonSpace(s string, i int) int {
	for i < len(s) && !unicode.IsSpace(rune(s[i])) {
		i++
	}
	return i
}

func skipSpace(s string, i int) int {
	for i < len(s) && unicode.IsSpace(rune(s[i])) {
		i++
	}
	return i
}

func skipNameToken(s string, i int) int {
	for i < len(s) && !unicode.IsSpace(rune(s[i])) && !isNameStopChar(s[i]) {
		i++
	}
	return i
}

func isNameStopChar(b byte) bool {
	return b == ':' || b == '(' || b == '{' || b == '['
}

func isOpenBracket(r rune) bool {
	return r == '(' || r == '[' || r == '{' || r == '⟨'
}

func isCloseBracket(r rune) bool {
	return r == ')' || r == ']' || r == '}' || r == '⟩'
}

func isStandaloneColon(s string, i int) bool {
	prev := i > 0 && s[i-1] == ':'
	next := i+1 < len(s) && (s[i+1] == ':' || s[i+1] == '=')
	return !prev && !next
}

func isSinglePipe(s string, i int) bool {
	prev := i > 0 && s[i-1] == '|'
	next := i+1 < len(s) && s[i+1] == '|'
	return !prev && !next
}

func isLeanIdentStart(b byte) bool {
	return (b >= 'A' && b <= 'Z') || (b >= 'a' && b <= 'z') || b == '_'
}

func isLeanIdentPart(b byte) bool {
	return isLeanIdentStart(b) || (b >= '0' && b <= '9') || b == '\''
}

func scanLeanTokens(text string) []string {
	var tokens []string
	n := len(text)
	for i := 0; i < n; {
		if tok, next, ok := scanDotToken(text, i); ok {
			tokens = append(tokens, tok)
			i = next
			continue
		}
		if isLeanIdentStart(text[i]) {
			j := scanDottedTail(text, i)
			tokens = append(tokens, text[i:j])
			i = j
			continue
		}
		i++
	}
	return tokens
}

func scanDotToken(text string, i int) (string, int, bool) {
	if text[i] != '.' || i+1 >= len(text) || !isLeanIdentStart(text[i+1]) {
		return "", i, false
	}
	if i > 0 && isLeanIdentPart(text[i-1]) {
		return "", i, false
	}
	j := scanDottedTail(text, i+1)
	return text[i:j], j, true
}

func scanDottedTail(text string, start int) int {
	n := len(text)
	j := start
	for j < n && isLeanIdentPart(text[j]) {
		j++
	}
	for j+1 < n && text[j] == '.' && isLeanIdentStart(text[j+1]) {
		j++
		for j < n && isLeanIdentPart(text[j]) {
			j++
		}
	}
	return j
}
