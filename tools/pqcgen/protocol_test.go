package main

import (
	"bytes"
	"go/parser"
	"go/token"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"
	"time"

	"gosuda.org/pqc/tools/pqcgen/emit"
)

func cloneProtocolSet(in loadedProtocolSet) loadedProtocolSet {
	out := in
	out.iesSpec.Domains = maps.Clone(in.iesSpec.Domains)
	out.pqsSpec.Domains = maps.Clone(in.pqsSpec.Domains)
	out.hpkeSpec.Domains = maps.Clone(in.hpkeSpec.Domains)
	out.hybridKEMSpec.Domains = maps.Clone(in.hybridKEMSpec.Domains)
	out.hybridSignSpec.Domains = maps.Clone(in.hybridSignSpec.Domains)
	out.aeadCommitSpec.Domains = maps.Clone(in.aeadCommitSpec.Domains)
	out.authBoxStreamSpec.Domains = maps.Clone(in.authBoxStreamSpec.Domains)
	out.present = maps.Clone(in.present)
	out.scenarios = append([]string(nil), in.scenarios...)
	return out
}

func indexGeneratedFiles(files []generatedFile) map[string][]byte {
	out := make(map[string][]byte, len(files))
	for _, f := range files {
		out[filepath.ToSlash(f.relPath)] = f.data
	}
	return out
}

func indexProVerifArtifacts(arts []emit.ProVerifArtifact) map[string][]byte {
	out := make(map[string][]byte, len(arts))
	for _, a := range arts {
		out[a.Filename] = a.Content
	}
	return out
}

var (
	pvConstLineRe = regexp.MustCompile(`(?m)^const\s+([^:]+)\s*:\s*bitstring\.\s*$`)
	pvCommentRe   = regexp.MustCompile(`(?s)\(\*.*?\*\)`)
	pvIdentRe     = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]*$`)
	pvAcceptEvRe  = regexp.MustCompile(`(?m)^event\s+[A-Za-z0-9_]*(?:Accepted|Verified|Opened|Confirmed|Done|Recv)[A-Za-z0-9_]*\s*\([^)]*\)\s*\.`)
)

// stripPVConstsAndComments returns the active ProVerif body with const declaration lines
// and (* ... *) comments removed so assertions verify semantic usage, not decorative declarations.
func stripPVConstsAndComments(content []byte) string {
	noComments := pvCommentRe.ReplaceAllString(string(content), "")
	return pvConstLineRe.ReplaceAllString(noComments, "")
}

func shouldAuditDeadProVerifConsts(filename string) bool {
	return strings.HasPrefix(filename, "cascade_v3_") ||
		strings.HasPrefix(filename, "hpke_") ||
		strings.HasPrefix(filename, "hybrid_kem_") ||
		strings.HasPrefix(filename, "hybrid_sign_") ||
		strings.HasPrefix(filename, "aead_cmt4_") ||
		strings.HasPrefix(filename, "authbox_stream_")
}

type pvConstAudit struct {
	filename   string
	activeBody string
	seen       map[string]bool
}

func (a pvConstAudit) checkName(t *testing.T, name string) {
	t.Helper()
	if !pvIdentRe.MatchString(name) {
		t.Fatalf("%s declares invalid ProVerif identifier %q", a.filename, name)
	}
	if a.seen[name] {
		t.Fatalf("%s declares duplicate ProVerif constant %q", a.filename, name)
	}
	a.seen[name] = true
	if !shouldAuditDeadProVerifConsts(a.filename) {
		return
	}
	useRe := regexp.MustCompile(`\b` + regexp.QuoteMeta(name) + `\b`)
	if !useRe.MatchString(a.activeBody) {
		t.Fatalf("%s declares dead/unreferenced ProVerif constant %q", a.filename, name)
	}
}

func assertValidProVerifConstsAndEvents(t *testing.T, filename string, content []byte) {
	t.Helper()
	text := string(content)
	for _, bad := range []string{"__CONST_DECL__", "__DOM_", "__SUITE_", "__ALG_"} {
		if strings.Contains(text, bad) {
			t.Fatalf("%s still contains unreplaced placeholder %q", filename, bad)
		}
	}
	aud := pvConstAudit{
		filename:   filename,
		activeBody: stripPVConstsAndComments(content),
		seen:       make(map[string]bool),
	}
	for _, m := range pvConstLineRe.FindAllStringSubmatch(text, -1) {
		for rawName := range strings.SplitSeq(m[1], ",") {
			aud.checkName(t, strings.TrimSpace(rawName))
		}
	}
	if !pvAcceptEvRe.MatchString(text) {
		t.Fatalf("%s declares 0 acceptance reachability events", filename)
	}
}

func TestProtocolYAMLScalarUnquoting(t *testing.T) {
	raw := []byte(`schema_version: 1 # inline comment
family: hybrid_kem
domain_prefix: gosuda.org/pqc/kem/hybrid # trailing comment
kdf: SHA3-256
hash: SHA3-256
domains:
  xwing_double: "\\.//^\\" # comment after double-quoted scalar
  xwing_single: '\.//^\' # comment after single-quoted scalar
  single_esc: 'a''b'
  colon_val: urn:example:pqc:v1
  yaml_esc: "a\/b\0\x41"
  hash_quoted: "keep # hash"
stages:
  - index: 0
    role: classical
    kind: dh
    optional: false
security_scenarios:
  - hybrid_kem_pq_broken
`)
	spec, err := parseProtocolYAML(raw)
	if err != nil {
		t.Fatalf("parseProtocolYAML: %v", err)
	}
	wantXWing := string([]byte{0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c})
	wantDomains := map[string]string{
		"xwing_double": wantXWing,
		"xwing_single": wantXWing,
		"single_esc":   "a'b",
		"colon_val":    "urn:example:pqc:v1",
		"yaml_esc":     "a/b\x00A",
		"hash_quoted":  "keep # hash",
	}
	for k, want := range wantDomains {
		if spec.Domains[k] != want {
			t.Fatalf("domain %s = %q, want %q", k, spec.Domains[k], want)
		}
	}
	if spec.DomainPrefix != "gosuda.org/pqc/kem/hybrid" {
		t.Fatalf("DomainPrefix = %q, inline comment leaked", spec.DomainPrefix)
	}
	goSrc, err := emit.XWingDomainsGo(map[string]string{"xwing_label": spec.Domains["xwing_double"]})
	if err != nil {
		t.Fatalf("XWingDomainsGo: %v", err)
	}
	if !bytes.Contains(goSrc, []byte(strconv.Quote(wantXWing))) {
		t.Fatalf("XWingDomainsGo did not preserve exact 6-byte X-Wing label:\n%s", string(goSrc))
	}
}

func TestProtocolYAMLValidationErrors(t *testing.T) {
	for _, bad := range []string{
		"\"unterminated",
		"'unterminated",
		"'foo' 'bar'",
		"'a'b'",
		"\"foo\" bar",
		"\"\\101\"",
		"\"\\q\"",
		"\"\\xZZ\"",
	} {
		if got, err := unquoteYAMLScalar(bad); err == nil {
			t.Fatalf("unquoteYAMLScalar(%s) unexpectedly succeeded with %q", bad, got)
		}
	}

	badDocs := []struct {
		name string
		doc  string
	}{
		{
			name: "tab-indent",
			doc:  "schema_version: 1\nfamily: hpke\ndomains:\n\tversion: HPKE-v1\nstages:\n  - index: 0\n    role: r\n    kind: kem\n    optional: false\nsecurity_scenarios:\n  - hpke_base\n",
		},
		{
			name: "section-inline-value",
			doc:  "schema_version: 1\nfamily: hpke\ndomains: bogus\nstages:\n  - index: 0\n    role: r\n    kind: kem\n    optional: false\nsecurity_scenarios:\n  - hpke_base\n",
		},
		{
			name: "duplicate-domain-key",
			doc:  "schema_version: 1\nfamily: hpke\ndomains:\n  version: a\n  version: b\nstages:\n  - index: 0\n    role: r\n    kind: kem\n    optional: false\nsecurity_scenarios:\n  - hpke_base\n",
		},
		{
			name: "empty-domain-key",
			doc:  "schema_version: 1\nfamily: hpke\ndomains:\n  : val\nstages:\n  - index: 0\n    role: r\n    kind: kem\n    optional: false\nsecurity_scenarios:\n  - hpke_base\n",
		},
		{
			name: "duplicate-top-key",
			doc:  "schema_version: 1\nfamily: hpke\nfamily: hpke\ndomains:\n  version: a\nstages:\n  - index: 0\n    role: r\n    kind: kem\n    optional: false\nsecurity_scenarios:\n  - hpke_base\n",
		},
	}
	for _, tc := range badDocs {
		if _, err := parseProtocolYAML([]byte(tc.doc)); err == nil {
			t.Fatalf("parseProtocolYAML(%s) unexpectedly succeeded", tc.name)
		}
	}
}

func TestProVerifDomainConstInjectiveAndSyntax(t *testing.T) {
	samples := []string{
		"",
		"_",
		"__",
		"HPKE-v1",
		"HPKE",
		"hpke",
		"GPQC-HPKE-v1",
		string([]byte{0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c}),
		"MLKEM768-P256",
		"MLKEM1024-P384",
		"a_b",
		"a5fb",
		"a_5fb",
		"a.b",
		"a/b",
		"(*comment*)",
		"with space",
	}
	identRe := regexp.MustCompile(`^DOM_[A-Za-z0-9_]+$`)
	seen := make(map[string]string, len(samples))
	for _, s := range samples {
		id := emit.ProVerifDomainConst(s)
		if !identRe.MatchString(id) {
			t.Fatalf("ProVerifDomainConst(%q) = %q, does not match %s", s, id, identRe)
		}
		if prev, dup := seen[id]; dup {
			t.Fatalf("ProVerifDomainConst collision: %q and %q both mapped to %q", prev, s, id)
		}
		seen[id] = s
	}
}

type propagationCase struct {
	name    string
	orig    string
	mutate  func(s *loadedProtocolSet, val string)
	goPaths []string
	pvFiles []string
}

func buildPropagationCases(base loadedProtocolSet) []propagationCase {
	return []propagationCase{
		// hpke.yml (3/3)
		{
			name: "hpke/version", orig: base.hpkeSpec.Domains["version"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hpkeSpec.Domains["version"] = v },
			goPaths: []string{"hpke/domains_gen.go"},
			pvFiles: []string{"hpke_base.pv", "hpke_auth.pv", "hpke_psk.pv", "hpke_auth_psk.pv"},
		},
		{
			name: "hpke/suite_std", orig: base.hpkeSpec.Domains["suite_std"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hpkeSpec.Domains["suite_std"] = v },
			goPaths: []string{"hpke/domains_gen.go"},
			pvFiles: []string{"hpke_base.pv", "hpke_auth.pv", "hpke_psk.pv"},
		},
		{
			name: "hpke/suite_private", orig: base.hpkeSpec.Domains["suite_private"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hpkeSpec.Domains["suite_private"] = v },
			goPaths: []string{"hpke/domains_gen.go"},
			pvFiles: []string{"hpke_base.pv", "hpke_auth_psk.pv"},
		},
		// hybrid_kem.yml (3/3)
		{
			name: "hybrid_kem/xwing_label", orig: base.hybridKEMSpec.Domains["xwing_label"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hybridKEMSpec.Domains["xwing_label"] = v },
			goPaths: []string{"kem/hybrid/xwing/domains_gen.go"},
			pvFiles: []string{"hybrid_kem_pq_broken.pv", "hybrid_kem_downgrade_resist.pv"},
		},
		{
			name: "hybrid_kem/mlkem_ecdh_p256", orig: base.hybridKEMSpec.Domains["mlkem_ecdh_p256"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hybridKEMSpec.Domains["mlkem_ecdh_p256"] = v },
			goPaths: []string{"kem/hybrid/mlkemecdh/domains_gen.go"},
			pvFiles: []string{"hybrid_kem_classical_broken.pv", "hybrid_kem_downgrade_resist.pv"},
		},
		{
			name: "hybrid_kem/mlkem_ecdh_p384", orig: base.hybridKEMSpec.Domains["mlkem_ecdh_p384"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hybridKEMSpec.Domains["mlkem_ecdh_p384"] = v },
			goPaths: []string{"kem/hybrid/mlkemecdh/domains_gen.go"},
			pvFiles: []string{"hybrid_kem_downgrade_resist.pv"},
		},
		// hybrid_sign.yml (4/4)
		{
			name: "hybrid_sign/prefix", orig: base.hybridSignSpec.Domains["prefix"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hybridSignSpec.Domains["prefix"] = v },
			goPaths: []string{"sign/hybrid/mldsaed25519/domains_gen.go", "sign/hybrid/mldsaed448/domains_gen.go"},
			pvFiles: []string{"hybrid_sign_classical_broken.pv", "hybrid_sign_pq_broken.pv", "hybrid_sign_cross_alg_resist.pv"},
		},
		{
			name: "hybrid_sign/mldsa65_ed25519", orig: base.hybridSignSpec.Domains["mldsa65_ed25519"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hybridSignSpec.Domains["mldsa65_ed25519"] = v },
			goPaths: []string{"sign/hybrid/mldsaed25519/domains_gen.go"},
			pvFiles: []string{"hybrid_sign_classical_broken.pv", "hybrid_sign_cross_alg_resist.pv"},
		},
		{
			name: "hybrid_sign/mldsa87_ed448", orig: base.hybridSignSpec.Domains["mldsa87_ed448"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hybridSignSpec.Domains["mldsa87_ed448"] = v },
			goPaths: []string{"sign/hybrid/mldsaed448/domains_gen.go"},
			pvFiles: []string{"hybrid_sign_pq_broken.pv", "hybrid_sign_cross_alg_resist.pv"},
		},
		{
			name: "hybrid_sign/skgen", orig: base.hybridSignSpec.Domains["skgen"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hybridSignSpec.Domains["skgen"] = v },
			goPaths: []string{"sign/hybrid/mldsaed25519/domains_gen.go", "sign/hybrid/mldsaed448/domains_gen.go"},
			pvFiles: []string{"hybrid_sign_classical_broken.pv", "hybrid_sign_pq_broken.pv"},
		},
		// aead_commit.yml (9/9)
		{
			name: "aead_commit/aegis256_cmt_ad", orig: base.aeadCommitSpec.Domains["aegis256_cmt_ad"],
			mutate:  func(s *loadedProtocolSet, v string) { s.aeadCommitSpec.Domains["aegis256_cmt_ad"] = v },
			goPaths: []string{"aead/aegis256/domains_gen.go"},
			pvFiles: []string{"aead_cmt4_key_context_binding.pv", "aead_cmt4_sealbox_authbox.pv"},
		},
		{
			name: "aead_commit/standalone_ctx_xaes", orig: base.aeadCommitSpec.Domains["standalone_ctx_xaes"],
			mutate:  func(s *loadedProtocolSet, v string) { s.aeadCommitSpec.Domains["standalone_ctx_xaes"] = v },
			goPaths: []string{"aead/xaes256gcm/domains_gen.go"},
		},
		{
			name: "aead_commit/standalone_ctx_gcmsiv", orig: base.aeadCommitSpec.Domains["standalone_ctx_gcmsiv"],
			mutate:  func(s *loadedProtocolSet, v string) { s.aeadCommitSpec.Domains["standalone_ctx_gcmsiv"] = v },
			goPaths: []string{"aead/aesgcmsiv/domains_gen.go"},
		},
		{
			name: "aead_commit/ctx_xaes", orig: base.aeadCommitSpec.Domains["ctx_xaes"],
			mutate:  func(s *loadedProtocolSet, v string) { s.aeadCommitSpec.Domains["ctx_xaes"] = v },
			goPaths: []string{"internal/boxaead/domains_gen.go"},
			pvFiles: []string{"aead_cmt4_key_context_binding.pv"},
		},
		{
			name: "aead_commit/ctx_gcmsiv", orig: base.aeadCommitSpec.Domains["ctx_gcmsiv"],
			mutate:  func(s *loadedProtocolSet, v string) { s.aeadCommitSpec.Domains["ctx_gcmsiv"] = v },
			goPaths: []string{"internal/boxaead/domains_gen.go"},
			pvFiles: []string{"aead_cmt4_key_context_binding.pv"},
		},
		{
			name: "aead_commit/ctx_xchacha", orig: base.aeadCommitSpec.Domains["ctx_xchacha"],
			mutate:  func(s *loadedProtocolSet, v string) { s.aeadCommitSpec.Domains["ctx_xchacha"] = v },
			goPaths: []string{"internal/boxaead/domains_gen.go"},
			pvFiles: []string{"aead_cmt4_key_context_binding.pv"},
		},
		{
			name: "aead_commit/stream_init", orig: base.aeadCommitSpec.Domains["stream_init"],
			mutate:  func(s *loadedProtocolSet, v string) { s.aeadCommitSpec.Domains["stream_init"] = v },
			goPaths: []string{"internal/boxaead/domains_gen.go"},
			pvFiles: []string{"aead_cmt4_key_context_binding.pv", "authbox_stream_chunks.pv", "authbox_stream_direct_rekey.pv", "authbox_stream_delegate_rekey.pv"},
		},
		{
			name: "aead_commit/stream_ctx", orig: base.aeadCommitSpec.Domains["stream_ctx"],
			mutate:  func(s *loadedProtocolSet, v string) { s.aeadCommitSpec.Domains["stream_ctx"] = v },
			goPaths: []string{"internal/boxaead/domains_gen.go"},
			pvFiles: []string{"aead_cmt4_key_context_binding.pv", "authbox_stream_direct_rekey.pv", "authbox_stream_delegate_rekey.pv"},
		},
		{
			name: "aead_commit/stream_rekey", orig: base.aeadCommitSpec.Domains["stream_rekey"],
			mutate:  func(s *loadedProtocolSet, v string) { s.aeadCommitSpec.Domains["stream_rekey"] = v },
			goPaths: []string{"internal/boxaead/domains_gen.go"},
			pvFiles: []string{"aead_cmt4_key_context_binding.pv", "authbox_stream_rekey_fs.pv", "authbox_stream_direct_rekey.pv", "authbox_stream_delegate_rekey.pv"},
		},
		// authbox_stream.yml (6/6)
		{
			name: "authbox_stream/init", orig: base.authBoxStreamSpec.Domains["init"],
			mutate:  func(s *loadedProtocolSet, v string) { s.authBoxStreamSpec.Domains["init"] = v },
			goPaths: []string{"authbox/domains_gen.go"},
			pvFiles: []string{"authbox_stream_chunks.pv", "authbox_stream_direct_rekey.pv", "authbox_stream_delegate_rekey.pv"},
		},
		{
			name: "authbox_stream/delegate", orig: base.authBoxStreamSpec.Domains["delegate"],
			mutate:  func(s *loadedProtocolSet, v string) { s.authBoxStreamSpec.Domains["delegate"] = v },
			goPaths: []string{"authbox/domains_gen.go"},
			pvFiles: []string{"authbox_stream_chunks.pv", "authbox_stream_delegate_rekey.pv"},
		},
		{
			name: "authbox_stream/delegate_sig", orig: base.authBoxStreamSpec.Domains["delegate_sig"],
			mutate:  func(s *loadedProtocolSet, v string) { s.authBoxStreamSpec.Domains["delegate_sig"] = v },
			goPaths: []string{"authbox/domains_gen.go"},
			pvFiles: []string{"authbox_stream_chunks.pv", "authbox_stream_delegate_rekey.pv"},
		},
		{
			name: "authbox_stream/chunk_msg", orig: base.authBoxStreamSpec.Domains["chunk_msg"],
			mutate:  func(s *loadedProtocolSet, v string) { s.authBoxStreamSpec.Domains["chunk_msg"] = v },
			goPaths: []string{"authbox/domains_gen.go"},
			pvFiles: []string{"authbox_stream_chunks.pv", "authbox_stream_rekey_fs.pv", "authbox_stream_rekey_pcs.pv", "authbox_stream_direct_rekey.pv", "authbox_stream_delegate_rekey.pv"},
		},
		{
			name: "authbox_stream/chunk_sig", orig: base.authBoxStreamSpec.Domains["chunk_sig"],
			mutate:  func(s *loadedProtocolSet, v string) { s.authBoxStreamSpec.Domains["chunk_sig"] = v },
			goPaths: []string{"authbox/domains_gen.go"},
			pvFiles: []string{"authbox_stream_chunks.pv", "authbox_stream_rekey_fs.pv", "authbox_stream_rekey_pcs.pv", "authbox_stream_direct_rekey.pv", "authbox_stream_delegate_rekey.pv"},
		},
		{
			name: "authbox_stream/chain", orig: base.authBoxStreamSpec.Domains["chain"],
			mutate:  func(s *loadedProtocolSet, v string) { s.authBoxStreamSpec.Domains["chain"] = v },
			goPaths: []string{"authbox/domains_gen.go"},
			pvFiles: []string{"authbox_stream_chunks.pv", "authbox_stream_direct_rekey.pv", "authbox_stream_delegate_rekey.pv"},
		},
	}
}

type propagationBaseline struct {
	specs loadedProtocolSet
	goMap map[string][]byte
	pvMap map[string][]byte
}

func (b propagationBaseline) assertMutatedGoFiles(t *testing.T, mutMap map[string][]byte, tc propagationCase, probe string) {
	t.Helper()
	wantGoLit := []byte(strconv.Quote(probe))
	origGoLit := []byte(strconv.Quote(tc.orig))
	for _, gp := range tc.goPaths {
		got := mutMap[gp]
		if bytes.Equal(got, b.goMap[gp]) {
			t.Fatalf("mutating %s did not change Go output %s", tc.name, gp)
		}
		if !bytes.Contains(got, wantGoLit) || bytes.Contains(got, origGoLit) {
			t.Fatalf("Go output %s did not replace %s with %s", gp, origGoLit, wantGoLit)
		}
		if _, err := parser.ParseFile(token.NewFileSet(), gp, got, parser.ParseComments); err != nil {
			t.Fatalf("Go output %s failed to parse: %v", gp, err)
		}
	}
}

func (b propagationBaseline) assertMutatedPVFiles(t *testing.T, mutMap map[string][]byte, tc propagationCase, probe string) {
	t.Helper()
	wantPVConst := emit.ProVerifDomainConst(probe)
	origPVConst := emit.ProVerifDomainConst(tc.orig)
	wantPVRe := regexp.MustCompile(`\b` + regexp.QuoteMeta(wantPVConst) + `\b`)
	origPVRe := regexp.MustCompile(`\b` + regexp.QuoteMeta(origPVConst) + `\b`)
	for _, pv := range tc.pvFiles {
		got := mutMap[pv]
		if bytes.Equal(got, b.pvMap[pv]) {
			t.Fatalf("mutating %s did not change ProVerif output %s", tc.name, pv)
		}
		if !wantPVRe.MatchString(stripPVConstsAndComments(got)) || origPVRe.Match(got) {
			t.Fatalf("ProVerif output %s did not replace %s with active %s", pv, origPVConst, wantPVConst)
		}
		assertValidProVerifConstsAndEvents(t, pv, got)
	}
}

func verifySingleSourceCase(t *testing.T, base propagationBaseline, tc propagationCase) {
	t.Helper()
	mut := cloneProtocolSet(base.specs)
	probe := "mutated.probe/" + tc.name
	tc.mutate(&mut, probe)

	mutGoList, err := emitAllProtocolGoFiles(mut)
	if err != nil {
		t.Fatalf("emitAllProtocolGoFiles(%s): %v", tc.name, err)
	}
	mutPVList, err := emit.ProVerifModels(mut.scenarios, mut.domainSet())
	if err != nil {
		t.Fatalf("ProVerifModels(%s): %v", tc.name, err)
	}
	base.assertMutatedGoFiles(t, indexGeneratedFiles(mutGoList), tc, probe)
	base.assertMutatedPVFiles(t, indexProVerifArtifacts(mutPVList), tc, probe)
}

func verifyHybridKEMPrefixPropagation(t *testing.T, base propagationBaseline) {
	t.Helper()
	mut := cloneProtocolSet(base.specs)
	probe := "mutated.probe/hybrid_kem/prefix"
	mut.hybridKEMSpec.DomainPrefix = probe
	mutPVList, err := emit.ProVerifModels(mut.scenarios, mut.domainSet())
	if err != nil {
		t.Fatalf("ProVerifModels(domain_prefix): %v", err)
	}
	tc := propagationCase{
		name:    "hybrid_kem/domain_prefix",
		orig:    base.specs.hybridKEMSpec.DomainPrefix,
		pvFiles: []string{"hybrid_kem_classical_broken.pv", "hybrid_kem_pq_broken.pv", "hybrid_kem_downgrade_resist.pv"},
	}
	base.assertMutatedPVFiles(t, indexProVerifArtifacts(mutPVList), tc, probe)
}

func loadPropagationBaseline(t *testing.T) propagationBaseline {
	t.Helper()
	specDir := filepath.Join("..", "..", "spec", "protocol")
	specs, err := loadAllProtocolSpecs(specDir)
	if err != nil {
		t.Fatalf("loadAllProtocolSpecs: %v", err)
	}
	goList, err := emitAllProtocolGoFiles(specs)
	if err != nil {
		t.Fatalf("emitAllProtocolGoFiles base: %v", err)
	}
	pvList, err := emit.ProVerifModels(specs.scenarios, specs.domainSet())
	if err != nil {
		t.Fatalf("ProVerifModels base: %v", err)
	}
	pvMap := indexProVerifArtifacts(pvList)
	for name, content := range pvMap {
		assertValidProVerifConstsAndEvents(t, name, content)
	}
	return propagationBaseline{specs: specs, goMap: indexGeneratedFiles(goList), pvMap: pvMap}
}

func TestProtocolSingleSourcePropagation(t *testing.T) {
	base := loadPropagationBaseline(t)
	cases := buildPropagationCases(base.specs)
	totalSpecDomains := len(base.specs.hpkeSpec.Domains) + len(base.specs.hybridKEMSpec.Domains) +
		len(base.specs.hybridSignSpec.Domains) + len(base.specs.aeadCommitSpec.Domains) + len(base.specs.authBoxStreamSpec.Domains)
	if len(cases) != totalSpecDomains {
		t.Fatalf("propagation test covers %d domains, but the 5 non-cascade YAML specs define %d domains", len(cases), totalSpecDomains)
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			verifySingleSourceCase(t, base, tc)
		})
	}
	t.Run("hybrid_kem/domain_prefix", func(t *testing.T) {
		verifyHybridKEMPrefixPropagation(t, base)
	})
}

func TestProtocolDomainCollisions(t *testing.T) {
	specDir := filepath.Join("..", "..", "spec", "protocol")
	base, err := loadAllProtocolSpecs(specDir)
	if err != nil {
		t.Fatalf("loadAllProtocolSpecs: %v", err)
	}
	coll := cloneProtocolSet(base)
	shared := "COLLIDING-DOMAIN-TAG"
	coll.hpkeSpec.Domains["suite_std"] = shared
	coll.hpkeSpec.Domains["suite_private"] = shared
	coll.hybridSignSpec.Domains["mldsa65_ed25519"] = shared
	coll.hybridSignSpec.Domains["mldsa87_ed448"] = shared
	coll.hybridKEMSpec.Domains["xwing_label"] = shared
	coll.hybridKEMSpec.Domains["mlkem_ecdh_p256"] = shared
	coll.hybridKEMSpec.Domains["mlkem_ecdh_p384"] = shared
	coll.aeadCommitSpec.Domains["ctx_xchacha"] = shared
	coll.aeadCommitSpec.Domains["ctx_xaes"] = shared

	arts, err := emit.ProVerifModels(coll.scenarios, coll.domainSet())
	if err != nil {
		t.Fatalf("ProVerifModels with colliding domains: %v", err)
	}
	byName := indexProVerifArtifacts(arts)
	sharedID := emit.ProVerifDomainConst(shared)
	checks := []struct {
		pv    string
		roles []string
	}{
		{"hpke_base.pv", []string{"ROLE_HPKE_STD", "ROLE_HPKE_PRIV"}},
		{"hybrid_sign_cross_alg_resist.pv", []string{"ROLE_MLDSA65_ED25519", "ROLE_MLDSA87_ED448"}},
		{"hybrid_kem_downgrade_resist.pv", []string{"ROLE_XWING", "ROLE_MLKEM_P256", "ROLE_MLKEM_P384"}},
		{"aead_cmt4_key_context_binding.pv", []string{"ROLE_CTX_XCHACHA", "ROLE_CTX_XAES"}},
	}
	for _, cc := range checks {
		assertValidProVerifConstsAndEvents(t, cc.pv, byName[cc.pv])
		active := stripPVConstsAndComments(byName[cc.pv])
		for _, role := range cc.roles {
			if !strings.Contains(active, role) {
				t.Fatalf("%s missing distinct logical role %s", cc.pv, role)
			}
		}
		if strings.Count(active, sharedID) < 4 {
			t.Fatalf("%s expected collapsed shared domain constant %s across colliding roles", cc.pv, sharedID)
		}
	}
}

func TestProtocolFailClosedValidation(t *testing.T) {
	specDir := filepath.Join("..", "..", "spec", "protocol")
	base, err := loadAllProtocolSpecs(specDir)
	if err != nil {
		t.Fatalf("loadAllProtocolSpecs: %v", err)
	}
	for _, tc := range buildPropagationCases(base) {
		missing := cloneProtocolSet(base)
		tc.mutate(&missing, "")
		if _, err := emitAllProtocolGoFiles(missing); err == nil {
			t.Fatalf("emitAllProtocolGoFiles unexpectedly succeeded with empty %s", tc.name)
		}
		_, err := emit.ProVerifModels(missing.scenarios, missing.domainSet())
		if (err != nil) != (len(tc.pvFiles) != 0) {
			t.Fatalf("ProVerifModels with empty %s: unexpected error result %v", tc.name, err)
		}
	}
	assertProtocolMetadataFailClosed(t, specDir, base)
}

func assertProtocolMetadataFailClosed(t *testing.T, specDir string, base loadedProtocolSet) {
	t.Helper()
	noPrefix := cloneProtocolSet(base)
	noPrefix.hybridKEMSpec.DomainPrefix = ""
	if err := noPrefix.validateComplete(specDir); err == nil {
		t.Fatal("validateComplete accepted empty hybrid_kem domain_prefix")
	}
	if _, err := emit.ProVerifModels(noPrefix.scenarios, noPrefix.domainSet()); err == nil {
		t.Fatal("ProVerifModels accepted empty hybrid_kem domain_prefix")
	}
	for _, reqFile := range []string{"hpke.yml", "hybrid_kem.yml", "hybrid_sign.yml", "aead_commit.yml", "authbox_stream.yml"} {
		incomplete := cloneProtocolSet(base)
		delete(incomplete.present, reqFile)
		if err := incomplete.validateComplete(specDir); err == nil {
			t.Fatalf("validateComplete unexpectedly succeeded without %s", reqFile)
		}
	}
	extraKey := cloneProtocolSet(base)
	extraKey.hpkeSpec.Domains["unknown_extra_key"] = "bogus"
	if err := extraKey.validateComplete(specDir); err == nil {
		t.Fatal("validateComplete unexpectedly accepted unknown extra domain key in hpke.yml")
	}
	extraIESKey := cloneProtocolSet(base)
	extraIESKey.iesSpec.Domains["unknown_ies_key"] = "bogus"
	if err := extraIESKey.validateComplete(specDir); err == nil {
		t.Fatal("validateComplete unexpectedly accepted unknown extra domain key in cascade_ies.yml")
	}
	extraPQSKey := cloneProtocolSet(base)
	extraPQSKey.pqsSpec.Domains["unknown_pqs_key"] = "bogus"
	if err := extraPQSKey.validateComplete(specDir); err == nil {
		t.Fatal("validateComplete unexpectedly accepted unknown extra domain key in cascade_pqs.yml")
	}
	var badSet loadedProtocolSet
	badSpec := base.hpkeSpec
	badSpec.Family = "hybrid_kem"
	if err := badSet.recordSpec("hpke.yml", badSpec, make(map[string]string)); err == nil {
		t.Fatal("recordSpec unexpectedly accepted hpke.yml with family hybrid_kem")
	}
}

func mustStatModTime(t *testing.T, path string) time.Time {
	t.Helper()
	st, err := os.Stat(path)
	if err != nil {
		t.Fatalf("Stat(%s): %v", path, err)
	}
	return st.ModTime()
}

func TestWriteFileIfChangedPreservesMtime(t *testing.T) {
	target := filepath.Join(t.TempDir(), "generated.txt")
	initial := []byte("deterministic-content-v1\n")
	if err := writeFileIfChanged(target, initial); err != nil {
		t.Fatalf("initial writeFileIfChanged: %v", err)
	}
	past := time.Date(2020, 1, 2, 3, 4, 5, 0, time.UTC)
	if err := os.Chtimes(target, past, past); err != nil {
		t.Fatalf("Chtimes: %v", err)
	}
	if err := writeFileIfChanged(target, initial); err != nil {
		t.Fatalf("identical writeFileIfChanged: %v", err)
	}
	if gotTime := mustStatModTime(t, target); !gotTime.Equal(past) {
		t.Fatalf("writeFileIfChanged modified mtime on identical bytes: got %v, want %v", gotTime, past)
	}

	updated := []byte("deterministic-content-v2\n")
	if err := writeFileIfChanged(target, updated); err != nil {
		t.Fatalf("updated writeFileIfChanged: %v", err)
	}
	got, err := os.ReadFile(target)
	if err != nil || !bytes.Equal(got, updated) {
		t.Fatalf("ReadFile after update = (%q, %v), want %q", got, err, updated)
	}
	if mustStatModTime(t, target).Equal(past) {
		t.Fatal("writeFileIfChanged did not update file on changed bytes")
	}
}

func assertEqualGeneratedFiles(t *testing.T, a, b []generatedFile) {
	t.Helper()
	if len(a) != len(b) {
		t.Fatalf("Go file count non-deterministic: %d vs %d", len(a), len(b))
	}
	for i := range a {
		if a[i].relPath != b[i].relPath || !bytes.Equal(a[i].data, b[i].data) {
			t.Fatalf("Go emission non-deterministic for %s", a[i].relPath)
		}
	}
}

func assertEqualProVerifArtifacts(t *testing.T, a, b []emit.ProVerifArtifact) {
	t.Helper()
	if len(a) != len(b) {
		t.Fatalf("ProVerif count non-deterministic: %d vs %d", len(a), len(b))
	}
	for i := range a {
		if a[i].Filename != b[i].Filename || a[i].ExpectedTrues != b[i].ExpectedTrues || !bytes.Equal(a[i].Content, b[i].Content) {
			t.Fatalf("ProVerif emission non-deterministic for %s", a[i].Filename)
		}
	}
}

func TestProtocolSecurityQueryInventory(t *testing.T) {
	specs, err := loadAllProtocolSpecs(filepath.Join("..", "..", "spec", "protocol"))
	if err != nil {
		t.Fatal(err)
	}
	models, err := emit.ProVerifModels(specs.scenarios, specs.domainSet())
	if err != nil {
		t.Fatal(err)
	}
	required := map[string]int{
		"cascade_v3_ik_3stage.pv":          4,
		"authbox_stream_direct_rekey.pv":   4,
		"authbox_stream_delegate_rekey.pv": 4,
	}
	total := 0
	for _, model := range models {
		total += model.ExpectedTrues
		if n, ok := required[model.Filename]; ok {
			if model.ExpectedTrues != n {
				t.Errorf("%s: want %d security queries, got %d", model.Filename, n, model.ExpectedTrues)
			}
			delete(required, model.Filename)
		}
	}
	if len(required) != 0 || total != 124 {
		t.Fatalf("missing scenarios %v, total security queries %d, want 124", required, total)
	}
}

func TestProtocolEmitterDeterminism(t *testing.T) {
	specDir := filepath.Join("..", "..", "spec", "protocol")
	loaded, err := loadAllProtocolSpecs(specDir)
	if err != nil {
		t.Fatalf("loadAllProtocolSpecs: %v", err)
	}
	go1, err := emitAllProtocolGoFiles(loaded)
	if err != nil {
		t.Fatalf("emitAllProtocolGoFiles #1: %v", err)
	}
	go2, err := emitAllProtocolGoFiles(loaded)
	if err != nil {
		t.Fatalf("emitAllProtocolGoFiles #2: %v", err)
	}
	assertEqualGeneratedFiles(t, go1, go2)

	pv1, err := emit.ProVerifModels(loaded.scenarios, loaded.domainSet())
	if err != nil {
		t.Fatalf("ProVerifModels #1: %v", err)
	}
	pv2, err := emit.ProVerifModels(loaded.scenarios, loaded.domainSet())
	if err != nil {
		t.Fatalf("ProVerifModels #2: %v", err)
	}
	assertEqualProVerifArtifacts(t, pv1, pv2)

	cv1, err := emit.CryptoVerifModels(loaded.pqsSpec.Domains)
	if err != nil {
		t.Fatalf("CryptoVerifModels #1: %v", err)
	}
	cv2, err := emit.CryptoVerifModels(loaded.pqsSpec.Domains)
	if err != nil {
		t.Fatalf("CryptoVerifModels #2: %v", err)
	}
	assertEqualCryptoVerifArtifacts(t, cv1, cv2)
	if !bytes.Equal(emit.CryptoVerifManifest(cv1), emit.CryptoVerifManifest(cv2)) {
		t.Fatal("CryptoVerifManifest is non-deterministic")
	}
}

func assertEqualCryptoVerifArtifacts(t *testing.T, a, b []emit.CryptoVerifArtifact) {
	t.Helper()
	if len(a) != len(b) {
		t.Fatalf("CryptoVerif count non-deterministic: %d vs %d", len(a), len(b))
	}
	for i := range a {
		if a[i].Filename != b[i].Filename || a[i].Lib != b[i].Lib || a[i].ExpectedProved != b[i].ExpectedProved || !bytes.Equal(a[i].Content, b[i].Content) {
			t.Fatalf("CryptoVerif emission non-deterministic for %s", a[i].Filename)
		}
	}
}

func pqsPropagationCase(base loadedProtocolSet, key string, pvFiles ...string) propagationCase {
	return propagationCase{
		name:    "cascade_pqs/" + key,
		orig:    base.pqsSpec.Domains[key],
		mutate:  func(s *loadedProtocolSet, v string) { s.pqsSpec.Domains[key] = v },
		goPaths: []string{"cascade/protocol_gen.go"},
		pvFiles: pvFiles,
	}
}

func buildCascadePQSPropagationCases(base loadedProtocolSet) []propagationCase {
	return []propagationCase{
		pqsPropagationCase(base, "ctx_handshake", "cascade_v3_xx_normal_fs.pv", "cascade_v3_ik_normal_fs.pv", "cascade_v3_ik_3stage.pv"),
		pqsPropagationCase(base, "h", "cascade_v3_xx_normal_fs.pv", "cascade_v3_ik_normal_fs.pv", "cascade_v3_ik_3stage.pv"),
		pqsPropagationCase(base, "k", "cascade_v3_xx_normal_fs.pv", "cascade_v3_ik_normal_fs.pv", "cascade_v3_ik_3stage.pv"),
		pqsPropagationCase(base, "confirm", "cascade_v3_xx_normal_fs.pv", "cascade_v3_ik_normal_fs.pv", "cascade_v3_ik_3stage.pv"),
		pqsPropagationCase(base, "psk_salt", "cascade_v3_xx_weakpsk.pv", "cascade_v3_xx_weakpsk_active.pv", "cascade_v3_xx_auth_before_decaps.pv", "cascade_v3_downgrade.pv", "cascade_v3_ik_3stage.pv"),
		pqsPropagationCase(base, "cpace", "cascade_v3_xx_weakpsk.pv", "cascade_v3_xx_weakpsk_active.pv", "cascade_v3_xx_auth_before_decaps.pv", "cascade_v3_ik_weakpsk.pv", "cascade_v3_downgrade.pv", "cascade_v3_ik_3stage.pv"),
		pqsPropagationCase(base, "sym", "cascade_v3_xx_weakpsk.pv", "cascade_v3_xx_weakpsk_active.pv", "cascade_v3_downgrade.pv", "cascade_v3_xx_to_ik_resume.pv", "cascade_v3_ik_3stage.pv"),
		pqsPropagationCase(base, "cpace_ci", "cascade_v3_xx_weakpsk.pv", "cascade_v3_xx_weakpsk_active.pv", "cascade_v3_xx_auth_before_decaps.pv", "cascade_v3_ik_weakpsk.pv", "cascade_v3_downgrade.pv", "cascade_v3_ik_3stage.pv"),
		pqsPropagationCase(base, "cpace_ad", "cascade_v3_xx_weakpsk.pv", "cascade_v3_xx_weakpsk_active.pv", "cascade_v3_xx_auth_before_decaps.pv", "cascade_v3_ik_weakpsk.pv", "cascade_v3_downgrade.pv", "cascade_v3_ik_3stage.pv"),
		pqsPropagationCase(base, "h0", "cascade_v3_xx_normal_fs.pv", "cascade_v3_ik_normal_fs.pv", "cascade_v3_3stage.pv", "cascade_v3_ik_3stage.pv"),
		pqsPropagationCase(base, "ck0", "cascade_v3_xx_normal_fs.pv", "cascade_v3_ik_normal_fs.pv", "cascade_v3_3stage.pv", "cascade_v3_ik_3stage.pv"),
		pqsPropagationCase(base, "id", "cascade_v3_xx_normal_fs.pv", "cascade_v3_ik_normal_fs.pv", "cascade_v3_3stage.pv"),
		pqsPropagationCase(base, "tr_i2r", "cascade_v3_xx_normal_fs.pv", "cascade_v3_pcs_2epoch.pv", "cascade_v3_ik_3stage.pv"),
		pqsPropagationCase(base, "tr_r2i", "cascade_v3_xx_normal_fs.pv", "cascade_v3_pcs_2epoch.pv", "cascade_v3_ik_3stage.pv"),
		pqsPropagationCase(base, "hp_i2r", "cascade_v3_pcs_2epoch.pv"),
		pqsPropagationCase(base, "hp_r2i", "cascade_v3_pcs_2epoch.pv"),
		pqsPropagationCase(base, "ratchet_0", "cascade_v3_pcs_2epoch.pv"),
		pqsPropagationCase(base, "psk_next", "cascade_v3_xx_to_ik_resume.pv"),
		pqsPropagationCase(base, "psk_id", "cascade_v3_xx_to_ik_resume.pv"),
		pqsPropagationCase(base, "seg_k", "cascade_v3_pcs_2epoch.pv"),
		pqsPropagationCase(base, "seg_iv", "cascade_v3_pcs_2epoch.pv"),
		pqsPropagationCase(base, "seg_nxt", "cascade_v3_pcs_2epoch.pv"),
		pqsPropagationCase(base, "ratchet_h", "cascade_v3_pcs_2epoch.pv"),
		pqsPropagationCase(base, "ratchet_confirm", "cascade_v3_pcs_2epoch.pv"),
		pqsPropagationCase(base, "ratchet_c_i2r", "cascade_v3_pcs_2epoch.pv"),
		pqsPropagationCase(base, "ratchet_c_r2i", "cascade_v3_pcs_2epoch.pv"),
		pqsPropagationCase(base, "ratchet_hp_i2r", "cascade_v3_pcs_2epoch.pv"),
		pqsPropagationCase(base, "ratchet_hp_r2i", "cascade_v3_pcs_2epoch.pv"),
		pqsPropagationCase(base, "ratchet_root", "cascade_v3_pcs_2epoch.pv"),
	}
}

func TestCascadePQSV3PropagationAndScenarios(t *testing.T) {
	base := loadPropagationBaseline(t)
	cases := buildCascadePQSPropagationCases(base.specs)
	if len(cases) != 29 || len(base.specs.pqsSpec.Domains) != 29 {
		t.Fatalf("expected 29 CascadePQS v3 domains, got spec=%d cases=%d", len(base.specs.pqsSpec.Domains), len(cases))
	}
	if len(base.pvMap) != 40 {
		t.Fatalf("expected 40 total ProVerif models, got %d", len(base.pvMap))
	}
	for name := range base.pvMap {
		if strings.HasPrefix(name, "cascade_pqs_") {
			t.Fatalf("legacy v1 ProVerif model still emitted: %s", name)
		}
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			verifySingleSourceCase(t, base, tc)
			missing := cloneProtocolSet(base.specs)
			tc.mutate(&missing, "")
			if _, err := emitAllProtocolGoFiles(missing); err == nil {
				t.Fatalf("emitAllProtocolGoFiles succeeded with empty %s", tc.name)
			}
			if _, err := emit.ProVerifModels(missing.scenarios, missing.domainSet()); err == nil {
				t.Fatalf("ProVerifModels succeeded with empty %s", tc.name)
			}
		})
	}
}

func TestCryptoVerifModelsAndManifest(t *testing.T) {
	specDir := filepath.Join("..", "..", "spec", "protocol")
	loaded, err := loadAllProtocolSpecs(specDir)
	if err != nil {
		t.Fatalf("loadAllProtocolSpecs: %v", err)
	}
	arts, err := emit.CryptoVerifModels(loaded.pqsSpec.Domains)
	if err != nil {
		t.Fatalf("CryptoVerifModels: %v", err)
	}
	if len(arts) != 5 {
		t.Fatalf("expected 5 CryptoVerif models, got %d", len(arts))
	}
	assertValidCryptoVerifArtifacts(t, arts)
	assertValidCryptoVerifManifest(t, emit.CryptoVerifManifest(arts), len(arts))

	missing := maps.Clone(loaded.pqsSpec.Domains)
	missing["ctx_handshake"] = ""
	if _, err := emit.CryptoVerifModels(missing); err == nil {
		t.Fatal("CryptoVerifModels succeeded with empty ctx_handshake domain")
	}
}

func assertValidCryptoVerifArtifacts(t *testing.T, arts []emit.CryptoVerifArtifact) {
	t.Helper()
	for _, a := range arts {
		if !strings.HasSuffix(a.Filename, ".ocv") {
			t.Fatalf("unexpected CryptoVerif filename %q", a.Filename)
		}
		if a.Lib != "default" && a.Lib != "pq" {
			t.Fatalf("%s has invalid CryptoVerif lib %q", a.Filename, a.Lib)
		}
		if a.ExpectedProved < 1 {
			t.Fatalf("%s expects %d queries, want >= 1", a.Filename, a.ExpectedProved)
		}
		text := string(a.Content)
		if !strings.Contains(text, "proof {") || !strings.Contains(text, "query ") {
			t.Fatalf("%s missing proof script or query", a.Filename)
		}
	}
}

func assertValidCryptoVerifManifest(t *testing.T, manifest []byte, wantCount int) {
	t.Helper()
	entries := 0
	for line := range strings.SplitSeq(string(manifest), "\n") {
		line = strings.TrimSpace(line)
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		fields := strings.Fields(line)
		if len(fields) != 3 {
			t.Fatalf("CryptoVerif manifest line %q does not have 3 columns", line)
		}
		n, err := strconv.Atoi(fields[2])
		if err != nil || n < 1 {
			t.Fatalf("CryptoVerif manifest line %q has invalid expected count", line)
		}
		entries++
	}
	if entries != wantCount {
		t.Fatalf("CryptoVerif manifest entries = %d, want %d", entries, wantCount)
	}
}
