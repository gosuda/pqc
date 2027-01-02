package main

import (
	"bytes"
	"go/parser"
	"go/token"
	"maps"
	"os"
	"path/filepath"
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

type propagationCase struct {
	name    string
	orig    string
	mutate  func(s *loadedProtocolSet, val string)
	goPaths []string
}

func buildPropagationCases(base loadedProtocolSet) []propagationCase {
	return []propagationCase{
		// hpke.yml (3/3)
		{
			name: "hpke/version", orig: base.hpkeSpec.Domains["version"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hpkeSpec.Domains["version"] = v },
			goPaths: []string{"hpke/domains_gen.go"},
		},
		{
			name: "hpke/suite_std", orig: base.hpkeSpec.Domains["suite_std"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hpkeSpec.Domains["suite_std"] = v },
			goPaths: []string{"hpke/domains_gen.go"},
		},
		{
			name: "hpke/suite_private", orig: base.hpkeSpec.Domains["suite_private"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hpkeSpec.Domains["suite_private"] = v },
			goPaths: []string{"hpke/domains_gen.go"},
		},
		// hybrid_kem.yml (3/3)
		{
			name: "hybrid_kem/xwing_label", orig: base.hybridKEMSpec.Domains["xwing_label"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hybridKEMSpec.Domains["xwing_label"] = v },
			goPaths: []string{"kem/hybrid/xwing/domains_gen.go"},
		},
		{
			name: "hybrid_kem/mlkem_ecdh_p256", orig: base.hybridKEMSpec.Domains["mlkem_ecdh_p256"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hybridKEMSpec.Domains["mlkem_ecdh_p256"] = v },
			goPaths: []string{"kem/hybrid/mlkemecdh/domains_gen.go"},
		},
		{
			name: "hybrid_kem/mlkem_ecdh_p384", orig: base.hybridKEMSpec.Domains["mlkem_ecdh_p384"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hybridKEMSpec.Domains["mlkem_ecdh_p384"] = v },
			goPaths: []string{"kem/hybrid/mlkemecdh/domains_gen.go"},
		},
		// hybrid_sign.yml (4/4)
		{
			name: "hybrid_sign/prefix", orig: base.hybridSignSpec.Domains["prefix"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hybridSignSpec.Domains["prefix"] = v },
			goPaths: []string{"sign/hybrid/mldsaed25519/domains_gen.go", "sign/hybrid/mldsaed448/domains_gen.go"},
		},
		{
			name: "hybrid_sign/mldsa65_ed25519", orig: base.hybridSignSpec.Domains["mldsa65_ed25519"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hybridSignSpec.Domains["mldsa65_ed25519"] = v },
			goPaths: []string{"sign/hybrid/mldsaed25519/domains_gen.go"},
		},
		{
			name: "hybrid_sign/mldsa87_ed448", orig: base.hybridSignSpec.Domains["mldsa87_ed448"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hybridSignSpec.Domains["mldsa87_ed448"] = v },
			goPaths: []string{"sign/hybrid/mldsaed448/domains_gen.go"},
		},
		{
			name: "hybrid_sign/skgen", orig: base.hybridSignSpec.Domains["skgen"],
			mutate:  func(s *loadedProtocolSet, v string) { s.hybridSignSpec.Domains["skgen"] = v },
			goPaths: []string{"sign/hybrid/mldsaed25519/domains_gen.go", "sign/hybrid/mldsaed448/domains_gen.go"},
		},
		// aead_commit.yml (9/9)
		{
			name: "aead_commit/aegis256_cmt_ad", orig: base.aeadCommitSpec.Domains["aegis256_cmt_ad"],
			mutate:  func(s *loadedProtocolSet, v string) { s.aeadCommitSpec.Domains["aegis256_cmt_ad"] = v },
			goPaths: []string{"aead/aegis256/domains_gen.go"},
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
		},
		{
			name: "aead_commit/ctx_gcmsiv", orig: base.aeadCommitSpec.Domains["ctx_gcmsiv"],
			mutate:  func(s *loadedProtocolSet, v string) { s.aeadCommitSpec.Domains["ctx_gcmsiv"] = v },
			goPaths: []string{"internal/boxaead/domains_gen.go"},
		},
		{
			name: "aead_commit/ctx_xchacha", orig: base.aeadCommitSpec.Domains["ctx_xchacha"],
			mutate:  func(s *loadedProtocolSet, v string) { s.aeadCommitSpec.Domains["ctx_xchacha"] = v },
			goPaths: []string{"internal/boxaead/domains_gen.go"},
		},
		{
			name: "aead_commit/stream_init", orig: base.aeadCommitSpec.Domains["stream_init"],
			mutate:  func(s *loadedProtocolSet, v string) { s.aeadCommitSpec.Domains["stream_init"] = v },
			goPaths: []string{"internal/boxaead/domains_gen.go"},
		},
		{
			name: "aead_commit/stream_ctx", orig: base.aeadCommitSpec.Domains["stream_ctx"],
			mutate:  func(s *loadedProtocolSet, v string) { s.aeadCommitSpec.Domains["stream_ctx"] = v },
			goPaths: []string{"internal/boxaead/domains_gen.go"},
		},
		{
			name: "aead_commit/stream_rekey", orig: base.aeadCommitSpec.Domains["stream_rekey"],
			mutate:  func(s *loadedProtocolSet, v string) { s.aeadCommitSpec.Domains["stream_rekey"] = v },
			goPaths: []string{"internal/boxaead/domains_gen.go"},
		},
		// authbox_stream.yml (6/6)
		{
			name: "authbox_stream/init", orig: base.authBoxStreamSpec.Domains["init"],
			mutate:  func(s *loadedProtocolSet, v string) { s.authBoxStreamSpec.Domains["init"] = v },
			goPaths: []string{"authbox/domains_gen.go"},
		},
		{
			name: "authbox_stream/delegate", orig: base.authBoxStreamSpec.Domains["delegate"],
			mutate:  func(s *loadedProtocolSet, v string) { s.authBoxStreamSpec.Domains["delegate"] = v },
			goPaths: []string{"authbox/domains_gen.go"},
		},
		{
			name: "authbox_stream/delegate_sig", orig: base.authBoxStreamSpec.Domains["delegate_sig"],
			mutate:  func(s *loadedProtocolSet, v string) { s.authBoxStreamSpec.Domains["delegate_sig"] = v },
			goPaths: []string{"authbox/domains_gen.go"},
		},
		{
			name: "authbox_stream/chunk_msg", orig: base.authBoxStreamSpec.Domains["chunk_msg"],
			mutate:  func(s *loadedProtocolSet, v string) { s.authBoxStreamSpec.Domains["chunk_msg"] = v },
			goPaths: []string{"authbox/domains_gen.go"},
		},
		{
			name: "authbox_stream/chunk_sig", orig: base.authBoxStreamSpec.Domains["chunk_sig"],
			mutate:  func(s *loadedProtocolSet, v string) { s.authBoxStreamSpec.Domains["chunk_sig"] = v },
			goPaths: []string{"authbox/domains_gen.go"},
		},
		{
			name: "authbox_stream/chain", orig: base.authBoxStreamSpec.Domains["chain"],
			mutate:  func(s *loadedProtocolSet, v string) { s.authBoxStreamSpec.Domains["chain"] = v },
			goPaths: []string{"authbox/domains_gen.go"},
		},
	}
}

type propagationBaseline struct {
	specs loadedProtocolSet
	goMap map[string][]byte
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

func verifySingleSourceCase(t *testing.T, base propagationBaseline, tc propagationCase) {
	t.Helper()
	mut := cloneProtocolSet(base.specs)
	probe := "mutated.probe/" + tc.name
	tc.mutate(&mut, probe)

	mutGoList, err := emitAllProtocolGoFiles(mut)
	if err != nil {
		t.Fatalf("emitAllProtocolGoFiles(%s): %v", tc.name, err)
	}
	base.assertMutatedGoFiles(t, indexGeneratedFiles(mutGoList), tc, probe)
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
	return propagationBaseline{specs: specs, goMap: indexGeneratedFiles(goList)}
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

func pqsPropagationCase(base loadedProtocolSet, key string) propagationCase {
	return propagationCase{
		name:    "cascade_pqs/" + key,
		orig:    base.pqsSpec.Domains[key],
		mutate:  func(s *loadedProtocolSet, v string) { s.pqsSpec.Domains[key] = v },
		goPaths: []string{"cascade/protocol_gen.go"},
	}
}

func TestCascadePQSV3PropagationAndScenarios(t *testing.T) {
	base := loadPropagationBaseline(t)
	if len(base.specs.pqsSpec.Domains) != 29 {
		t.Fatalf("expected 29 CascadePQS v3 domains, got %d", len(base.specs.pqsSpec.Domains))
	}
	if len(base.specs.scenarios) != 40 {
		t.Fatalf("expected 40 shipped protocol scenarios across YAML specs, got %d", len(base.specs.scenarios))
	}
	for k := range base.specs.pqsSpec.Domains {
		tc := pqsPropagationCase(base.specs, k)
		t.Run(tc.name, func(t *testing.T) {
			verifySingleSourceCase(t, base, tc)
			missing := cloneProtocolSet(base.specs)
			tc.mutate(&missing, "")
			if _, err := emitAllProtocolGoFiles(missing); err == nil {
				t.Fatalf("emitAllProtocolGoFiles succeeded with empty %s", tc.name)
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
