package audit

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"go/parser"
	"go/token"
	"io/fs"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

var (
	formalCacheIDRe  = regexp.MustCompile(`^cache-(?:.+-proofs|lean4-.+)$`)
	yamlKVRe         = regexp.MustCompile(`^([A-Za-z0-9_-]+):(?:\s+(.*)|)$`)
	yamlValPrefixRe  = regexp.MustCompile(`^(?:'(?:''|[^'])*'|"(?:\\.|[^"])*"|[^'"#]|[^'"\s]#)*`)
	blockScalarRe    = regexp.MustCompile(`^[|>][+-]?[1-9]?[+-]?$`)
	hashCallRe       = regexp.MustCompile(`(?:^|[^A-Za-z0-9_])hashFiles\(`)
	hashArgRe        = regexp.MustCompile(`^(?:'((?:''|[^'])*)'|"((?:\\.|[^"])*)")`)
	imageDigestRe    = regexp.MustCompile(`@sha256:([0-9a-fA-F]{64})$`)
	commitPinRe      = regexp.MustCompile(`^([0-9a-fA-F]{40}(?:[0-9a-fA-F]{24})?)$`)
	envExprRe        = regexp.MustCompile(`\$\{\{\s*env\.([A-Za-z0-9_]+)\s*\}\}`)
	pqctvKVRe        = regexp.MustCompile(`(?m)^\s*(?:-\s*)?(go_pkg|pkg|spec_smt|c_harness):\s*([^\n#]+)`)
	binsecSymPkgRe   = regexp.MustCompile(`gosuda\.org/pqc/([A-Za-z0-9_/-]+)\.`)
	smtAsmPkgRe      = regexp.MustCompile(`gosuda\.org/pqc/([A-Za-z0-9_/-]+)`)
	globMetaReplacer = strings.NewReplacer(`/\*\*/`, `/(?:.*/)?`, `\*\*/`, `(?:.*/)?`, `/\*\*`, `/.+`, `\*\*`, `.+`, `\*`, `[^/]*`, `\?`, `[^/]`)
	skippedWalkDirs  = map[string]bool{".git": true, ".lake": true, "__pycache__": true, ".mypy_cache": true, ".pytest_cache": true}
	requiredFixedIDs = []string{"cache-pqctv-proofs", "cache-proverif-proofs", "cache-cryptoverif-proofs", "cache-cryptoline-proofs", "cache-gobra-core-proofs", "cache-gobra-stateful-proofs", "cache-gobra-cascade-exp-proofs"}
	lean4ShardIDs    = []string{"cache-lean4-specs-build", "cache-lean4-refinement-build"}
	binsecShardIDs   = []string{"cache-binsec-core-proofs", "cache-binsec-conservative-proofs", "cache-binsec-exp-proofs"}
	gobraShardSpecs  = []gobraShardCacheSpec{
		{"core", "cache-gobra-core-proofs", []string{"spec/lean4/Spec/ExportGobra.lean", "spec/lean4/Spec/ExportBitopsRoot.lean"}},
		{"stateful", "cache-gobra-stateful-proofs", []string{"spec/lean4/Spec/ExportPhase2.lean", "spec/lean4/Spec/ExportBitopsRoot.lean"}},
		{"cascade_exp", "cache-gobra-cascade-exp-proofs", []string{"spec/lean4/Spec/ExportBitopsRoot.lean"}},
	}
	fixedCacheInputs = map[string]cacheInputs{
		"cache-proverif-proofs":    {files: []string{"go.work", "go.mod", "go.sum", "Makefile", "tools/ctaudit/go.mod", "tools/ctaudit/go.sum", "internal/cascade/cascade_gen.go", "cascade/protocol_gen.go", "hpke/domains_gen.go", "kem/hybrid/xwing/domains_gen.go", "kem/hybrid/mlkemecdh/domains_gen.go", "sign/hybrid/mldsaed25519/domains_gen.go", "sign/hybrid/mldsaed448/domains_gen.go", "aead/aegis256/domains_gen.go", "aead/xaes256gcm/domains_gen.go", "aead/aesgcmsiv/domains_gen.go", "internal/boxaead/domains_gen.go", "authbox/domains_gen.go", "scripts/check_protocol_traces.py", "scripts/test_check_protocol_traces.py", "scripts/protocol_roles.py", "scripts/protocol_overlay.py", "scripts/check_cascade_schedule.py", "scripts/test_check_cascade_schedule.py", "scripts/cv_replay.py", "suites/wire_cascade_test.go", "verify/deviations.json"}, dirs: []string{"tools/ctaudit/cmd/go2pv", "tools/ctaudit/internal/go2pv", "tools/ctaudit/internal/ssagraph", "spec/protocol", "tools/pqcgen", "verify/proverif", "scripts/testdata/protocol"}},
		"cache-cryptoverif-proofs": {files: []string{"go.work", "go.mod", "go.sum", "Makefile", "verify/proverif/generated/ssa-schedule.json", "verify/deviations.json", "cascade/protocol_gen.go", "scripts/check_cryptoverif_traces.py", "scripts/test_check_cryptoverif_traces.py", "scripts/check_deviations.py", "scripts/cv_inventory.py", "scripts/cv_syntax.py", "scripts/cv_handshake.py", "scripts/test_cv_handshake.py", "scripts/cv_header.py", "scripts/test_cv_header.py", "scripts/cv_replay.py", "scripts/cv_datagrams.py", "scripts/test_cv_datagrams.py", "scripts/protocol_overlay.py", "scripts/check_protocol_traces.py", "suites/wire_cascade_test.go"}, dirs: []string{"spec/protocol", "tools/pqcgen", "verify/cryptoverif"}},
		"cache-cryptoline-proofs":  {files: []string{"Makefile", "go.work", "go.mod", "go.sum", "spec/generated/simd_contracts.json"}, globs: []string{"spec/generated/*.cl"}, dirs: []string{"verify/cryptoline"}, pkgDirs: []string{"internal/kernels"}, envVar: "CRYPTOLINE_COMMIT"},
	}
)

type (
	compiledGlob struct {
		neg bool
		re  *regexp.Regexp
	}
	cacheInputs struct {
		files, globs, dirs, pkgDirs []string
		envVar                      string
		isImg                       bool
	}
	formalCacheStep struct {
		ID, Uses, Key  string
		JobEnv         map[string]string
		HashFilesCalls [][]string
		compiledCalls  [][]compiledGlob
	}
	yamlScan struct {
		steps                                                 map[string]formalCacheStep
		env                                                   map[string]string
		sec                                                   string
		jobsInd, jobInd, bodyInd, dashInd, stepKey, with, key int
		cur                                                   formalCacheStep
		err                                                   error
	}
	gobraShardCacheSpec struct {
		shard, stepID string
		leanFiles     []string
	}
	gobraShardManifest struct {
		IncludeDirs []string `json:"include_dirs"`
		Targets     []struct {
			ID      string   `json:"id"`
			Files   []string `json:"files"`
			Stubs   []string `json:"stubs"`
			Mirrors []struct {
				Stub    string   `json:"stub"`
				Sources []string `json:"sources"`
			} `json:"mirrors"`
		} `json:"targets"`
	}
)

// CheckCICache verifies .github/workflows/ci.yml formal cache steps hash all live proof inputs.
func CheckCICache(ctx context.Context, repoRoot string) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	raw, err := readRepoFile(repoRoot, ".github/workflows/ci.yml")
	if err != nil {
		return fmt.Errorf("ctaudit ci-cache: %w", err)
	}
	return checkCICacheWithYAML(repoRoot, string(raw))
}

func isStatKind(path string, wantDir bool) bool {
	info, err := os.Stat(path)
	return err == nil && info.IsDir() == wantDir
}

func checkCICacheWithYAML(repoRoot, ciYAML string) error {
	root := filepath.Clean(repoRoot)
	steps, err := parseFormalCacheSteps(ciYAML)
	if err == nil {
		err = validateCacheStepIDs(steps)
	}
	for _, fn := range []func(string, map[string]formalCacheStep) error{verifyPQCTVCache, verifyLean4Caches, verifyGobraCaches, verifyBinsecCaches} {
		if err == nil {
			err = fn(root, steps)
		}
	}
	for _, id := range []string{"cache-proverif-proofs", "cache-cryptoverif-proofs", "cache-cryptoline-proofs"} {
		if err == nil {
			err = verifyCacheInputs(root, steps[id], fixedCacheInputs[id])
		}
	}
	if err != nil {
		return fmt.Errorf("ctaudit ci-cache: %w", err)
	}
	return nil
}

func validateCacheStepIDs(steps map[string]formalCacheStep) error {
	unknown := slices.DeleteFunc(slices.Collect(maps.Keys(steps)), isKnownCacheStepID)
	if len(unknown) > 0 {
		slices.Sort(unknown)
		return fmt.Errorf("unrecognized formal cache step(s): %s", strings.Join(unknown, ", "))
	}
	missing := slices.Concat(missingStepIDs(steps, requiredFixedIDs), missingShardedIDs(steps, "cache-lean4-build", lean4ShardIDs, "cache-lean4-* (cache-lean4-build or sharded cache-lean4-{specs,refinement}-build)"), missingShardedIDs(steps, "cache-binsec-proofs", binsecShardIDs, "cache-binsec-proofs (or sharded cache-binsec-{core,conservative,exp}-proofs)"))
	if len(missing) > 0 {
		return fmt.Errorf("missing required formal cache step(s): %s", strings.Join(missing, ", "))
	}
	return nil
}

func isKnownCacheStepID(id string) bool {
	return slices.Contains(requiredFixedIDs, id) || id == "cache-lean4-build" || slices.Contains(lean4ShardIDs, id) || id == "cache-binsec-proofs" || slices.Contains(binsecShardIDs, id)
}

func missingShardedIDs(steps map[string]formalCacheStep, monolithic string, shards []string, label string) []string {
	if _, ok := steps[monolithic]; ok {
		return nil
	}
	m := missingStepIDs(steps, shards)
	if len(m) == len(shards) {
		return []string{label}
	}
	return m
}

func collectLean4Steps(steps map[string]formalCacheStep) []formalCacheStep {
	out := slices.DeleteFunc(slices.Collect(maps.Values(steps)), func(s formalCacheStep) bool { return !strings.HasPrefix(s.ID, "cache-lean4-") })
	slices.SortFunc(out, func(a, b formalCacheStep) int { return strings.Compare(a.ID, b.ID) })
	return out
}

func parseFormalCacheSteps(ciYAML string) (map[string]formalCacheStep, error) {
	s := &yamlScan{steps: make(map[string]formalCacheStep), jobsInd: -1, jobInd: -1, bodyInd: -1, dashInd: -1, stepKey: -1, with: -1, key: -1}
	for _, line := range filterYAMLNonKeyBlocks(ciYAML) {
		s.feed(leadingSpaces(line), strings.TrimSpace(line))
	}
	s.flush()
	return s.steps, s.err
}

func filterYAMLNonKeyBlocks(ciYAML string) []string {
	var kept []string
	blkInd, blkKeep := -1, false
	for line := range strings.SplitSeq(strings.ReplaceAll(strings.ReplaceAll(ciYAML, "\r\n", "\n"), "\t", "  "), "\n") {
		tr, ind := strings.TrimSpace(line), leadingSpaces(line)
		if tr == "" {
			continue
		}
		if blkInd >= 0 && ind > blkInd {
			if blkKeep {
				kept = append(kept, line)
			}
			continue
		}
		if blkInd, blkKeep = -1, false; tr[0] == '#' {
			continue
		}
		if k, v, ok := splitYAMLKV(tr); ok && blockScalarRe.MatchString(trimYAML(v)) {
			blkInd, blkKeep = ind, k == "key"
		}
		kept = append(kept, line)
	}
	return kept
}

func (s *yamlScan) feed(ind int, tr string) {
	if s.key >= 0 && ind > s.key {
		s.cur.Key += " " + trimYAML(tr)
		return
	}
	if s.key = -1; s.jobsInd >= 0 && ind <= s.jobsInd {
		s.flush()
		s.jobsInd, s.jobInd, s.bodyInd, s.sec = -1, -1, -1, ""
	}
	if s.jobsInd < 0 {
		if trimYAML(tr) == "jobs:" {
			s.jobsInd = ind
		}
		return
	}
	s.feedInJobs(ind, tr)
}

func (s *yamlScan) feedInJobs(ind int, tr string) {
	if s.jobInd < 0 || ind <= s.jobInd {
		s.flush()
		s.jobInd, s.bodyInd, s.sec, s.env = ind, -1, "", make(map[string]string)
		return
	}
	if s.bodyInd < 0 {
		s.bodyInd = ind
	}
	if ind <= s.bodyInd && (s.sec != "steps" || !isYAMLSeqLine(tr)) {
		s.flush()
		s.sec = ""
		if t := trimYAML(tr); t == "env:" || t == "steps:" {
			s.sec = t[:len(t)-1]
		}
		return
	}
	s.feedSection(ind, tr)
}

func (s *yamlScan) feedSection(ind int, tr string) {
	if s.sec == "env" {
		if k, v, ok := splitYAMLKV(tr); ok {
			s.env[k] = unquoteYAMLScalar(trimYAML(v))
		}
		return
	}
	if s.sec != "steps" {
		return
	}
	if isYAMLSeqLine(tr) && (s.dashInd < 0 || ind == s.dashInd) {
		s.flush()
		s.dashInd = ind
		if rest, ok := strings.CutPrefix(tr, "- "); ok {
			s.stepKey = ind + 2 + leadingSpaces(rest)
			s.applyKV(s.stepKey, strings.TrimSpace(rest))
		}
		return
	}
	if s.dashInd >= 0 {
		s.applyField(ind, tr)
	}
}

func (s *yamlScan) applyField(ind int, tr string) {
	if s.stepKey < 0 {
		s.stepKey = ind
	}
	if ind <= s.with {
		s.with = -1
	}
	if s.with < 0 && ind == s.stepKey {
		s.applyKV(ind, tr)
	} else if k, v, ok := splitYAMLKV(tr); s.with >= 0 && ok && k == "key" {
		s.cur.Key, s.key = trimYAML(v), ind
		if blockScalarRe.MatchString(s.cur.Key) {
			s.cur.Key = ""
		}
	}
}

func (s *yamlScan) applyKV(ind int, tr string) {
	if k, v, ok := splitYAMLKV(tr); ok {
		if val := trimYAML(v); k == "id" {
			s.cur.ID = unquoteYAMLScalar(val)
		} else if k == "uses" {
			s.cur.Uses = unquoteYAMLScalar(val)
		} else if k == "with" && val == "" {
			s.with = ind
		}
	}
}

func (s *yamlScan) flush() {
	if s.dashInd < 0 || s.err != nil {
		return
	}
	step := s.cur
	s.dashInd, s.stepKey, s.with, s.key, s.cur = -1, -1, -1, -1, formalCacheStep{}
	if !formalCacheIDRe.MatchString(step.ID) {
		return
	}
	step.Key = unquoteYAMLScalar(strings.TrimSpace(step.Key))
	if !strings.HasPrefix(step.Uses, "actions/cache") {
		s.err = fmt.Errorf("step %q uses %q instead of actions/cache", step.ID, step.Uses)
	} else if _, dup := s.steps[step.ID]; dup {
		s.err = fmt.Errorf("duplicate formal cache step id %q", step.ID)
	} else if calls, err := extractHashFilesCalls(step.Key); err != nil {
		s.err = fmt.Errorf("step %q cache key: %w", step.ID, err)
	} else if len(calls) == 0 {
		s.err = fmt.Errorf("step %q cache key contains no hashFiles(...) call", step.ID)
	} else {
		step.JobEnv, step.HashFilesCalls, step.compiledCalls = s.env, calls, compileHashFilesCalls(calls)
		s.steps[step.ID] = step
	}
}

func readRepoFile(root, rel string) ([]byte, error) {
	return os.ReadFile(filepath.Join(filepath.Clean(root), filepath.FromSlash(rel)))
}

func leadingSpaces(s string) int   { return len(s) - len(strings.TrimLeft(s, " ")) }
func isYAMLSeqLine(tr string) bool { return tr == "-" || strings.HasPrefix(tr, "- ") }
func isPkgSrc(n string) bool       { return strings.HasSuffix(n, ".go") || strings.HasSuffix(n, ".s") }

func trimYAML(s string) string            { return strings.TrimSpace(yamlValPrefixRe.FindString(s)) }
func matchHashFilesGlob(p, s string) bool { return hashFilesCallMatches([]string{p}, s) }

func hashFilesCallMatches(p []string, s string) bool {
	return compiledCallMatches(compileHashFilesCalls([][]string{p})[0], normalizeRelPath(s))
}

func missingStepIDs(s map[string]formalCacheStep, ids []string) []string {
	return slices.DeleteFunc(slices.Clone(ids), func(id string) bool { _, ok := s[id]; return ok })
}

func stepMatchesFile(step formalCacheStep, rel string) bool {
	return slices.ContainsFunc(step.compiledCalls, func(c []compiledGlob) bool { return compiledCallMatches(c, normalizeRelPath(rel)) })
}

func splitYAMLKV(tr string) (string, string, bool) {
	if m := yamlKVRe.FindStringSubmatch(tr); m != nil {
		return m[1], strings.TrimSpace(m[2]), true
	}
	return "", "", false
}

func unescapeQuoted(m []string, q byte) string {
	if q == '"' {
		return strings.ReplaceAll(strings.ReplaceAll(m[2], `\"`, `"`), `\\`, `\`)
	}
	return strings.ReplaceAll(m[1], "''", "'")
}

func unquoteYAMLScalar(s string) string {
	if m := hashArgRe.FindStringSubmatch(s); m != nil && len(m[0]) == len(s) {
		return unescapeQuoted(m, s[0])
	}
	return s
}

func extractHashFilesCalls(key string) ([][]string, error) {
	var calls [][]string
	for idx := 0; idx < len(key); {
		loc := hashCallRe.FindStringIndex(key[idx:])
		if loc == nil {
			return calls, nil
		}
		args, nextIdx, err := parseHashFilesArgList(key, idx+loc[1])
		if err != nil {
			return nil, err
		}
		calls, idx = append(calls, args), nextIdx
	}
	return calls, nil
}

func parseHashFilesArgList(s string, i int) ([]string, int, error) {
	var args []string
	for {
		rest := strings.TrimLeft(s[i:], " \t\n\r")
		m := hashArgRe.FindStringSubmatch(rest)
		if m == nil || unescapeQuoted(m, rest[0]) == "" {
			return nil, 0, errors.New("expected non-empty quoted glob in hashFiles(...)")
		}
		args = append(args, unescapeQuoted(m, rest[0]))
		tail := strings.TrimLeft(rest[len(m[0]):], " \t\n\r")
		if i = len(s) - len(tail); tail == "" || (tail[0] != ',' && tail[0] != ')') {
			return nil, 0, errors.New("unclosed or malformed hashFiles(...) call")
		}
		if tail[0] == ')' {
			return args, i + 1, nil
		}
		i++
	}
}

func normalizeRelPath(p string) string {
	p = strings.ReplaceAll(strings.TrimSpace(p), "\\", "/")
	for strings.HasPrefix(p, "./") {
		p = p[2:]
	}
	return strings.TrimPrefix(p, "/")
}

func compileHashFilesGlob(pattern string) *regexp.Regexp {
	pat := normalizeRelPath(pattern)
	if pat == "" {
		return nil
	}
	for strings.Contains(pat, "/**/**") {
		pat = strings.ReplaceAll(pat, "/**/**", "/**")
	}
	return regexp.MustCompile("^" + globMetaReplacer.Replace(regexp.QuoteMeta(pat)) + "$")
}

func compileHashFilesCalls(calls [][]string) [][]compiledGlob {
	out := make([][]compiledGlob, len(calls))
	for i, call := range calls {
		for _, pat := range call {
			raw, neg := strings.CutPrefix(pat, "!")
			if re := compileHashFilesGlob(raw); re != nil {
				out[i] = append(out[i], compiledGlob{neg: neg, re: re})
			}
		}
	}
	return out
}

func compiledCallMatches(globs []compiledGlob, path string) bool {
	matched := false
	for _, g := range globs {
		if path != "" && g.re != nil && g.re.MatchString(path) {
			matched = !g.neg
		}
	}
	return matched
}

func verifyCacheInputs(repoRoot string, step formalCacheStep, in cacheInputs) error {
	req, err := slices.Clone(in.files), verifyEnvPin(step, in.envVar, in.isImg)
	if err == nil {
		req, err = appendGlobFiles(req, repoRoot, in.globs...)
	}
	if err == nil {
		req, err = appendDirFiles(req, repoRoot, "", in.dirs...)
	}
	if err == nil && len(in.pkgDirs) > 0 {
		var pf []string
		pf, err = resolveTransitivePkgFiles(repoRoot, in.pkgDirs, false)
		req = append(req, pf...)
	}
	if err == nil {
		err = verifyStepCoversFiles(repoRoot, step, req)
	}
	return err
}

func resolveTransitivePkgFiles(repoRoot string, directPkgs []string, includeTests bool) ([]string, error) {
	seen, q, fset, files := make(map[string]bool), dedupSortedPaths(directPkgs), token.NewFileSet(), []string(nil)
	directCount := len(q)
	for i := 0; i < len(q); i++ {
		if !seen[q[i]] {
			seen[q[i]] = true
			pFiles, deps, err := scanGoPkgDir(fset, repoRoot, q[i], includeTests && i < directCount)
			if err != nil {
				return nil, err
			}
			files, q = append(files, pFiles...), append(q, deps...)
		}
	}
	return files, nil
}

func scanGoPkgDir(fset *token.FileSet, repoRoot, pkgDir string, includeTests bool) (files, deps []string, err error) {
	dirPath := filepath.Join(repoRoot, filepath.FromSlash(pkgDir))
	entries, err := os.ReadDir(dirPath)
	if err != nil {
		return nil, nil, fmt.Errorf("read Go package dir %s: %w", pkgDir, err)
	}
	for _, e := range entries {
		if n := e.Name(); !e.IsDir() && isPkgSrc(n) {
			files = append(files, normalizeRelPath(pkgDir+"/"+n))
			if deps, err = appendFileRepoImports(deps, fset, filepath.Join(dirPath, n), includeTests); err != nil {
				return nil, nil, err
			}
		}
	}
	if len(files) == 0 {
		return nil, nil, fmt.Errorf("Go package dir %s contains no .go or .s files", pkgDir)
	}
	return files, deps, nil
}

func appendFileRepoImports(dst []string, fset *token.FileSet, filePath string, includeTests bool) ([]string, error) {
	if !strings.HasSuffix(filePath, ".go") || (!includeTests && strings.HasSuffix(filePath, "_test.go")) {
		return dst, nil
	}
	f, err := parser.ParseFile(fset, filePath, nil, parser.ImportsOnly)
	if err != nil {
		return nil, fmt.Errorf("parse imports in %s: %w", filePath, err)
	}
	for _, spec := range f.Imports {
		if imp, uerr := strconv.Unquote(spec.Path.Value); uerr == nil && (imp == "gosuda.org/pqc" || strings.HasPrefix(imp, "gosuda.org/pqc/")) {
			dst = append(dst, modulePathToRepoDir(imp))
		}
	}
	return dst, nil
}

func verifyEnvPin(step formalCacheStep, envVar string, isImg bool) error {
	if envVar == "" {
		return nil
	}
	val, re := strings.TrimSpace(step.JobEnv[envVar]), commitPinRe
	if isImg {
		re = imageDigestRe
	}
	if m := re.FindStringSubmatch(val); m == nil {
		return fmt.Errorf("step %q job env %s=%q is missing or unpinned", step.ID, envVar, val)
	} else if pfx := strings.ToLower(m[1][:8]); !strings.Contains(strings.ToLower(step.Key), pfx) && !slices.ContainsFunc(envExprRe.FindAllStringSubmatch(step.Key, -1), func(em []string) bool { return em[1] == envVar }) {
		return fmt.Errorf("step %q cache key missing %s pin %q or ${{ env.%s }}", step.ID, envVar, pfx, envVar)
	}
	return nil
}

func verifyStepCoversFiles(repoRoot string, step formalCacheStep, files []string) error {
	unique := dedupSortedPaths(files)
	var missing, unmatched []string
	for _, rel := range unique {
		if !isStatKind(filepath.Join(repoRoot, filepath.FromSlash(rel)), false) {
			missing = append(missing, rel)
		} else if !stepMatchesFile(step, rel) {
			unmatched = append(unmatched, rel)
		}
	}
	if len(unique) == 0 || len(missing) > 0 {
		return fmt.Errorf("step %q references missing ground-truth file(s): %s", step.ID, formatPathList(missing))
	} else if len(unmatched) > 0 {
		return fmt.Errorf("step %q hashFiles globs do not match %d required input(s): %s", step.ID, len(unmatched), formatPathList(unmatched))
	}
	return nil
}

func dedupSortedPaths(paths []string) []string {
	out := slices.DeleteFunc(slices.Clone(paths), func(p string) bool { return normalizeRelPath(p) == "" })
	for i, p := range out {
		out[i] = normalizeRelPath(p)
	}
	slices.Sort(out)
	return slices.Compact(out)
}

func formatPathList(paths []string) string {
	if len(paths) > 10 {
		return fmt.Sprintf("%s (+%d more)", strings.Join(paths[:10], ", "), len(paths)-10)
	}
	return strings.Join(paths, ", ")
}

func walkSkip(d fs.DirEntry, err error) (bool, error) {
	if err != nil {
		return true, err
	}
	if n := d.Name(); d.IsDir() && skippedWalkDirs[n] {
		return true, filepath.SkipDir
	}
	n := d.Name()
	return d.IsDir() || n == ".DS_Store" || strings.HasSuffix(n, ".pyc") || strings.HasSuffix(n, ".pyo"), nil
}

func appendDirFiles(dst []string, repoRoot, suffix string, dirs ...string) ([]string, error) {
	for _, relDir := range dirs {
		dirPath, before := filepath.Join(repoRoot, filepath.FromSlash(relDir)), len(dst)
		if !isStatKind(dirPath, true) {
			return nil, fmt.Errorf("required directory %s missing or not a dir", relDir)
		}
		if err := filepath.WalkDir(dirPath, func(path string, d fs.DirEntry, walkErr error) error {
			if skip, skipErr := walkSkip(d, walkErr); skip {
				return skipErr
			}
			rel, relErr := filepath.Rel(repoRoot, path)
			if relErr == nil && (suffix == "" || strings.HasSuffix(rel, suffix)) {
				dst = append(dst, filepath.ToSlash(rel))
			}
			return relErr
		}); err != nil {
			return nil, err
		}
		if len(dst) == before {
			return nil, fmt.Errorf("required dir %s contains no matching files", relDir)
		}
	}
	return dst, nil
}

func appendGlobFiles(dst []string, repoRoot string, patterns ...string) ([]string, error) {
	for _, pattern := range patterns {
		matches, err := filepath.Glob(filepath.Join(repoRoot, filepath.FromSlash(pattern)))
		if err != nil {
			return nil, fmt.Errorf("glob %s: %w", pattern, err)
		}
		before := len(dst)
		for _, m := range matches {
			if rel, relErr := filepath.Rel(repoRoot, m); relErr == nil && isStatKind(m, false) {
				dst = append(dst, filepath.ToSlash(rel))
			}
		}
		if len(dst) == before {
			return nil, fmt.Errorf("glob %s matched 0 files", pattern)
		}
	}
	return dst, nil
}

func modulePathToRepoDir(p string) string {
	if p = strings.TrimSpace(p); p == "gosuda.org/pqc" {
		return "."
	}
	return normalizeRelPath(strings.TrimPrefix(p, "gosuda.org/pqc/"))
}

func verifyPQCTVCache(repoRoot string, steps map[string]formalCacheStep) error {
	cfgs, err := appendGlobFiles(nil, repoRoot, "verify/pqctv*.yml")
	if err != nil {
		return fmt.Errorf("pqctv configs: %w", err)
	}
	pkgDirs, extra, err := discoverPQCTVTargets(repoRoot, cfgs)
	if err != nil {
		return err
	}
	return verifyCacheInputs(repoRoot, steps["cache-pqctv-proofs"], cacheInputs{files: slices.Concat([]string{"Makefile", "go.work", "go.mod", "go.sum", "verify/cryptoline/elf_abi_check.py"}, cfgs, extra), globs: []string{"spec/generated/*.smt2"}, dirs: []string{"verify/c_harness", "verify/smt_asm", "tools/pqctv"}, pkgDirs: pkgDirs})
}

func discoverPQCTVTargets(repoRoot string, configFiles []string) ([]string, []string, error) {
	pkgDirs, extra := []string{"aead/aegis256", "internal/keccak"}, []string(nil)
	for _, cfgRel := range configFiles {
		raw, err := readRepoFile(repoRoot, cfgRel)
		if err != nil {
			return nil, nil, err
		}
		before := len(pkgDirs)
		for _, m := range pqctvKVRe.FindAllStringSubmatch(string(raw), -1) {
			if val := unquoteYAMLScalar(strings.TrimSpace(m[2])); m[1] == "go_pkg" || m[1] == "pkg" {
				pkgDirs = append(pkgDirs, modulePathToRepoDir(val))
			} else {
				extra = append(extra, normalizeRelPath(val))
			}
		}
		if len(pkgDirs) == before {
			return nil, nil, fmt.Errorf("pqctv config %s lists 0 go_pkg/pkg entries", cfgRel)
		}
	}
	raw, err := readRepoFile(repoRoot, "verify/smt_asm/verify_smt_asm.py")
	if err != nil {
		return nil, nil, err
	}
	for _, m := range smtAsmPkgRe.FindAllStringSubmatch(string(raw), -1) {
		pkgDirs = append(pkgDirs, m[1])
	}
	return dedupSortedPaths(pkgDirs), extra, nil
}

func lean4StepRequiredFiles(step formalCacheStep, totalSteps int, base, leanFiles []string) []string {
	if totalSteps == 1 || step.ID == "cache-lean4-build" || step.ID == "cache-lean4-refinement-build" {
		return slices.Concat(base, leanFiles)
	}
	if step.ID == "cache-lean4-specs-build" {
		return slices.Concat(base, slices.DeleteFunc(slices.Clone(leanFiles), func(f string) bool { return strings.HasPrefix(f, "spec/lean4/Spec/Refinement/") }))
	}
	return base
}

func verifyLean4Caches(repoRoot string, steps map[string]formalCacheStep) error {
	leanSteps, base := collectLean4Steps(steps), []string{"spec/lean4/lean-toolchain", "spec/lean4/lakefile.lean", "Makefile", "scripts/lean4_ci.sh", "scripts/check_lean_nonvacuity.py", "scripts/test_check_lean_nonvacuity.py", "verify/go2lean.yml"}
	leanFiles, err := appendDirFiles(nil, repoRoot, ".lean", "spec/lean4/Spec")
	if err == nil {
		base, err = appendDirFiles(base, repoRoot, "", "tools/go2lean")
	}
	if err != nil {
		return fmt.Errorf("lean4 inputs: %w", err)
	}
	for _, step := range leanSteps {
		if err := verifyStepCoversFiles(repoRoot, step, lean4StepRequiredFiles(step, len(leanSteps), base, leanFiles)); err != nil {
			return err
		}
		if !slices.ContainsFunc(leanFiles, func(f string) bool { return stepMatchesFile(step, f) }) {
			return fmt.Errorf("step %q hashFiles globs match 0 .lean files under spec/lean4/Spec", step.ID)
		}
	}
	if unc := slices.DeleteFunc(slices.Clone(leanFiles), func(f string) bool {
		return slices.ContainsFunc(leanSteps, func(s formalCacheStep) bool { return stepMatchesFile(s, f) })
	}); len(unc) > 0 {
		return fmt.Errorf("cache-lean4-* steps do not cover %d .lean file(s): %s", len(unc), formatPathList(unc))
	}
	return nil
}

func verifyGobraCaches(repoRoot string, steps map[string]formalCacheStep) error {
	for _, spec := range gobraShardSpecs {
		if files, err := collectGobraShardFiles(repoRoot, spec); err != nil {
			return err
		} else if err := verifyCacheInputs(repoRoot, steps[spec.stepID], cacheInputs{files: files, envVar: "GOBRA_IMAGE", isImg: true}); err != nil {
			return err
		}
	}
	return nil
}

func collectGobraShardFiles(repoRoot string, spec gobraShardCacheSpec) ([]string, error) {
	shardRel := "verify/gobra/shards/" + spec.shard + ".json"
	raw, err := readRepoFile(repoRoot, shardRel)
	if err != nil {
		return nil, err
	}
	var m gobraShardManifest
	if err := json.Unmarshal(raw, &m); err != nil {
		return nil, fmt.Errorf("parse %s: %w", shardRel, err)
	}
	if len(m.Targets) == 0 {
		return nil, fmt.Errorf("%s contains 0 targets", shardRel)
	}
	files := slices.Concat([]string{"verify/gobra/run_gobra.sh", "verify/gobra/validate_and_merge.py", "verify/gobra/manifest.json", "Makefile", "go.work", "go.mod", "go.sum", shardRel}, spec.leanFiles)
	for _, t := range m.Targets {
		if len(t.Files) == 0 {
			return nil, fmt.Errorf("%s target %q has 0 files", shardRel, t.ID)
		}
		files = slices.Concat(files, t.Files, t.Stubs)
		for _, mir := range t.Mirrors {
			files = append(append(files, mir.Stub), mir.Sources...)
		}
	}
	return appendDirFiles(files, repoRoot, ".gobra", m.IncludeDirs...)
}

func verifyBinsecCaches(repoRoot string, steps map[string]formalCacheStep) error {
	byShard, err := loadBinsecPackages(repoRoot)
	if err != nil {
		return err
	}
	for _, shard := range []string{"", "core", "conservative", "exp"} {
		id, pkgs := "cache-binsec-proofs", slices.Concat(byShard["core"], byShard["conservative"], byShard["exp"])
		if shard != "" {
			id, pkgs = "cache-binsec-"+shard+"-proofs", byShard[shard]
		}
		if step, ok := steps[id]; ok && err == nil {
			var pkgFiles []string
			if pkgFiles, err = resolveTransitivePkgFiles(repoRoot, dedupSortedPaths(pkgs), true); err == nil {
				err = verifyCacheInputs(repoRoot, step, cacheInputs{files: slices.Concat([]string{"Makefile", "go.work", "go.mod", "go.sum"}, pkgFiles), dirs: []string{"verify/binsec"}, envVar: "BINSEC_IMAGE", isImg: true})
			}
		}
	}
	return err
}

func loadBinsecPackages(repoRoot string) (map[string][]string, error) {
	res := make(map[string][]string, len(binsecShardNames))
	for _, shard := range binsecShardNames {
		rel := "verify/binsec/shards/" + shard + ".txt"
		raw, err := readRepoFile(repoRoot, rel)
		if err != nil {
			return nil, err
		}
		pkgs := extractBinsecShardTxtPackages(string(raw))
		if len(pkgs) == 0 {
			return nil, fmt.Errorf("%s contains 0 package entries", rel)
		}
		res[shard] = pkgs
	}
	return res, nil
}

func appendBinsecShardLinePkgs(dst []string, line string) []string {
	tr := strings.TrimSpace(strings.SplitN(line, "#", 2)[0])
	if tr == "" {
		return dst
	}
	if parts := strings.Split(tr, "|"); len(parts) == 5 {
		if norm := modulePathToRepoDir(parts[1]); norm != "" && norm != "." {
			dst = append(dst, norm)
		}
		if m := binsecSymPkgRe.FindStringSubmatch(parts[3]); m != nil {
			dst = append(dst, m[1])
		}
		return dst
	}
	if m := binsecSymPkgRe.FindStringSubmatch(tr); m != nil {
		return append(dst, m[1])
	}
	if norm := modulePathToRepoDir(strings.SplitN(strings.Fields(tr)[0], "|", 2)[0]); norm != "" && norm != "." {
		return append(dst, norm)
	}
	return dst
}

func extractBinsecShardTxtPackages(content string) []string {
	var pkgs []string
	for line := range strings.SplitSeq(content, "\n") {
		pkgs = appendBinsecShardLinePkgs(pkgs, line)
	}
	return dedupSortedPaths(pkgs)
}
