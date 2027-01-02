package main

import (
	"bytes"
	"io/fs"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/emit"
	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/extract"
	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/ir"
)

func repoRootPath(t *testing.T) string {
	t.Helper()
	abs, err := filepath.Abs(filepath.Join("..", "..", "..", ".."))
	if err != nil {
		t.Fatalf("resolve repo root: %v", err)
	}
	return abs
}

var (
	pvConstLineRe = regexp.MustCompile(`(?m)^const\s+([^:]+)\s*:\s*bitstring\.\s*$`)
	pvCommentRe   = regexp.MustCompile(`(?s)\(\*.*?\*\)`)
	pvIdentRe     = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]*$`)
	pvAcceptEvRe  = regexp.MustCompile(`(?m)^event\s+[A-Za-z0-9_]*(?:Accepted|Verified|Opened|Confirmed|Done|Recv)[A-Za-z0-9_]*\s*\([^)]*\)\s*\.`)
)

func stripPVConstsAndComments(content []byte) string {
	noComments := pvCommentRe.ReplaceAllString(string(content), "")
	return pvConstLineRe.ReplaceAllString(noComments, "")
}

func assertValidPVConsts(t *testing.T, filename, text, activeBody string) {
	t.Helper()
	seen := make(map[string]bool)
	for _, m := range pvConstLineRe.FindAllStringSubmatch(text, -1) {
		for rawName := range strings.SplitSeq(m[1], ",") {
			name := strings.TrimSpace(rawName)
			if !pvIdentRe.MatchString(name) {
				t.Fatalf("%s declares invalid ProVerif identifier %q", filename, name)
			}
			if seen[name] {
				t.Fatalf("%s declares duplicate ProVerif constant %q", filename, name)
			}
			seen[name] = true
			useRe := regexp.MustCompile(`\b` + regexp.QuoteMeta(name) + `\b`)
			if !useRe.MatchString(activeBody) {
				t.Fatalf("%s declares dead/unreferenced ProVerif constant %q", filename, name)
			}
		}
	}
}

func assertValidEmittedPV(t *testing.T, filename string, content []byte) {
	t.Helper()
	text := string(content)
	for _, bad := range []string{"__CONST_DECL__", "__DOM_", "__SUITE_", "__ALG_", "__AEAD_", "__CHAIN__", "__DELEGATE__"} {
		if strings.Contains(text, bad) {
			t.Fatalf("%s still contains unreplaced placeholder %q", filename, bad)
		}
	}
	assertValidPVConsts(t, filename, text, stripPVConstsAndComments(content))
	if !pvAcceptEvRe.MatchString(text) {
		t.Fatalf("%s declares 0 acceptance reachability events", filename)
	}
}

func TestGo2PVDeterminismAndFreshness(t *testing.T) {
	root := repoRootPath(t)
	specDir := filepath.Join(root, "spec", "protocol")

	prog1, specs1, err := extract.Extract(root, specDir)
	if err != nil {
		t.Fatalf("Extract #1: %v", err)
	}
	out1, err := emit.EmitAll(prog1, specs1)
	if err != nil {
		t.Fatalf("EmitAll #1: %v", err)
	}
	prog2, specs2, err := extract.Extract(root, specDir)
	if err != nil {
		t.Fatalf("Extract #2: %v", err)
	}
	out2, err := emit.EmitAll(prog2, specs2)
	if err != nil {
		t.Fatalf("EmitAll #2: %v", err)
	}
	assertOutputsEqual(t, out1, out2)
	if bytes.Contains(out1.ScheduleJSON, []byte(`"source_pos": "/`)) || bytes.Contains(out1.ScheduleJSON, []byte(`:\`)) {
		t.Fatal("ssa-schedule.json contains an absolute host path in source_pos")
	}

	if err := run([]string{"verify", "--repo-root", root}); err != nil {
		t.Fatalf("go2pv verify failed on committed repo: %v", err)
	}
}

func assertOutputsEqual(t *testing.T, a, b *emit.Output) {
	t.Helper()
	if len(a.Models) != len(b.Models) {
		t.Fatalf("model count mismatch: %d vs %d", len(a.Models), len(b.Models))
	}
	for i := range a.Models {
		if a.Models[i].Filename != b.Models[i].Filename || !bytes.Equal(a.Models[i].Content, b.Models[i].Content) {
			t.Fatalf("non-deterministic model output for %s", a.Models[i].Filename)
		}
	}
	if !bytes.Equal(a.Manifest, b.Manifest) {
		t.Fatal("non-deterministic manifest.txt")
	}
	if !bytes.Equal(a.ScheduleJSON, b.ScheduleJSON) {
		t.Fatal("non-deterministic ssa-schedule.json")
	}
}

func TestGo2PVOrphanAndNestedRejection(t *testing.T) {
	root := repoRootPath(t)
	tmpOut := t.TempDir()
	if err := run([]string{"generate", "--repo-root", root, "--out", tmpOut}); err != nil {
		t.Fatalf("generate into tmpOut: %v", err)
	}
	if err := run([]string{"verify", "--repo-root", root, "--out", tmpOut}); err != nil {
		t.Fatalf("verify clean tmpOut: %v", err)
	}
	orphan := filepath.Join(tmpOut, "stale_orphan.pv")
	if err := os.WriteFile(orphan, []byte("(* orphan *)\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := run([]string{"verify", "--repo-root", root, "--out", tmpOut}); err == nil {
		t.Fatal("verify unexpectedly succeeded with orphan .pv file")
	}
	if err := os.Remove(orphan); err != nil {
		t.Fatal(err)
	}
	nestedDir := filepath.Join(tmpOut, "nested")
	if err := os.MkdirAll(nestedDir, 0o750); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(nestedDir, "x.pv"), []byte("(* nested *)\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := run([]string{"verify", "--repo-root", root, "--out", tmpOut}); err == nil {
		t.Fatal("verify unexpectedly succeeded with nested directory")
	}
}

func TestGo2PVDomainConstInjectiveAndSyntax(t *testing.T) {
	samples := []string{
		"", "_", "__", "HPKE-v1", "HPKE", "hpke", "GPQC-HPKE-v1",
		string([]byte{0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c}),
		"MLKEM768-P256", "MLKEM1024-P384", "a_b", "a5fb", "a_5fb",
		"a.b", "a/b", "(*comment*)", "with space",
	}
	identRe := regexp.MustCompile(`^DOM_[A-Za-z0-9_]+$`)
	seen := make(map[string]string, len(samples))
	for _, s := range samples {
		id := ir.ProVerifDomainConst(s)
		if !identRe.MatchString(id) {
			t.Fatalf("ProVerifDomainConst(%q) = %q, invalid identifier", s, id)
		}
		if prev, dup := seen[id]; dup {
			t.Fatalf("ProVerifDomainConst collision: %q and %q -> %q", prev, s, id)
		}
		seen[id] = s
	}
}

func TestGo2PVQueryInventoryAndStaticAudit(t *testing.T) {
	root := repoRootPath(t)
	prog, specs, err := extract.Extract(root, filepath.Join(root, "spec", "protocol"))
	if err != nil {
		t.Fatalf("Extract: %v", err)
	}
	out, err := emit.EmitAll(prog, specs)
	if err != nil {
		t.Fatalf("EmitAll: %v", err)
	}
	if len(out.Models) != 40 {
		t.Fatalf("model count = %d, want 40", len(out.Models))
	}
	required := map[string]int{
		"cascade_v3_ik_3stage.pv":          4,
		"cascade_v3_ik_psk_resolver.pv":    4,
		"cascade_v3_stream.pv":             3,
		"sealbox_stream.pv":                4,
		"authbox_stream_direct_rekey.pv":   4,
		"authbox_stream_delegate_rekey.pv": 4,
	}
	total := 0
	for _, m := range out.Models {
		assertValidEmittedPV(t, m.Filename, m.Content)
		total += m.Spec.ExpectedTrues
		if want, ok := required[m.Filename]; ok {
			if m.Spec.ExpectedTrues != want {
				t.Errorf("%s: ExpectedTrues = %d, want %d", m.Filename, m.Spec.ExpectedTrues, want)
			}
			delete(required, m.Filename)
		}
	}
	if len(required) != 0 || total != 127 {
		t.Fatalf("missing required models %v, total queries = %d, want 127", required, total)
	}
}

func cloneProgramIR(in *ir.ProgramIR) *ir.ProgramIR {
	out := &ir.ProgramIR{
		SchemaVersion: in.SchemaVersion,
		AllGoFiles:    append([]ir.GoFileDigest(nil), in.AllGoFiles...),
		Families:      make(map[string]*ir.FamilyIR, len(in.Families)),
	}
	for k, f := range in.Families {
		cp := *f
		cp.Domains = maps.Clone(f.Domains)
		cp.Roles = make([]ir.RoleIR, len(f.Roles))
		for i, r := range f.Roles {
			rc := r
			rc.Steps = append([]ir.Step(nil), r.Steps...)
			cp.Roles[i] = rc
		}
		out.Families[k] = &cp
	}
	return out
}

const collidingDomainTag = "COLLIDING-DOMAIN-TAG"

func rewriteFamilyDomain(fam *ir.FamilyIR, key string) {
	oldVal := fam.Domains[key]
	fam.Domains[key] = collidingDomainTag
	for ri := range fam.Roles {
		for si := range fam.Roles[ri].Steps {
			if fam.Roles[ri].Steps[si].DomainConst == oldVal {
				fam.Roles[ri].Steps[si].DomainConst = collidingDomainTag
			}
		}
	}
}

func TestGo2PVDomainCollisionsPreserveLogicalRoles(t *testing.T) {
	root := repoRootPath(t)
	prog, specs, err := extract.Extract(root, filepath.Join(root, "spec", "protocol"))
	if err != nil {
		t.Fatalf("Extract: %v", err)
	}
	coll := cloneProgramIR(prog)
	shared := collidingDomainTag
	rewriteFamilyDomain(coll.Families["hpke"], "suite_std")
	rewriteFamilyDomain(coll.Families["hpke"], "suite_private")
	rewriteFamilyDomain(coll.Families["mldsaed25519"], "mldsa65_ed25519")
	rewriteFamilyDomain(coll.Families["mldsaed448"], "mldsa87_ed448")
	rewriteFamilyDomain(coll.Families["xwing"], "xwing_label")
	rewriteFamilyDomain(coll.Families["mlkemecdh"], "mlkem_ecdh_p256")
	rewriteFamilyDomain(coll.Families["mlkemecdh"], "mlkem_ecdh_p384")
	rewriteFamilyDomain(coll.Families["aead_commit"], "ctx_xchacha")
	rewriteFamilyDomain(coll.Families["aead_commit"], "ctx_xaes")

	out, err := emit.EmitAll(coll, specs)
	if err != nil {
		t.Fatalf("EmitAll with colliding domains: %v", err)
	}
	byName := make(map[string][]byte, len(out.Models))
	for _, m := range out.Models {
		byName[m.Filename] = m.Content
	}
	sharedID := ir.ProVerifDomainConst(shared)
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
		assertValidEmittedPV(t, cc.pv, byName[cc.pv])
		active := stripPVConstsAndComments(byName[cc.pv])
		for _, role := range cc.roles {
			if !strings.Contains(active, role) {
				t.Fatalf("%s missing distinct logical role %s", cc.pv, role)
			}
		}
		if strings.Count(active, sharedID) < 4 {
			t.Fatalf("%s expected collapsed shared constant %s across colliding roles", cc.pv, sharedID)
		}
	}
}

func TestGo2PVScenarioContractNegativeGuards(t *testing.T) {
	hdr := "(* Code generated by tools/ctaudit/cmd/go2pv; DO NOT EDIT. *)\n"
	spec := ir.ScenarioSpec{
		Name: "neg_preguard", Family: "sealbox", DHEncoding: ir.DHEquational,
		AcceptanceEvents: []string{"BoxAccepted"}, ExpectedTrues: 1,
	}
	badCases := []struct {
		name  string
		spec  ir.ScenarioSpec
		model string
	}{
		{"pre_guard", spec, hdr + "let Recipient(k : key) =\n  event BoxAccepted(k);\n  let m = aead_dec(k) in 0.\n"},
		{"multiline_let_pre_guard", spec, hdr + "let Recipient(\n    k : key) =\n  event BoxAccepted(k);\n  let m = aead_dec(k) in 0.\n"},
		{"else_branch_unguarded", spec, hdr + "let Recipient(k : key) =\n  let m = aead_dec(k) in\n  if m = m then 0\n  else (event BoxAccepted(k)).\n"},
		{"peer_kind_not_crypto_guard", spec, hdr + "let Recipient(peer_kind : bitstring, k : key) =\n  if peer_kind = PEER_HONEST then\n  event BoxAccepted(k).\n"},
	}
	for _, tc := range badCases {
		if err := ir.ValidateEmittedModel(tc.spec, tc.model); err == nil {
			t.Fatalf("ValidateEmittedModel unexpectedly accepted %s", tc.name)
		}
	}
	pqSpec := spec
	pqSpec.PQ1Broken = true
	badKEMBreak := hdr + "fun kem1_break(bitstring) : bitstring.\nlet R(k : key) = if k = k then event BoxAccepted(k).\n"
	if err := ir.ValidateEmittedModel(pqSpec, badKEMBreak); err == nil {
		t.Fatal("ValidateEmittedModel accepted kem1_break in PQ1Broken scenario")
	}
	badDHPair := spec
	badDHPair.DHEncoding = ir.DHPair
	if err := ir.ValidateScenarioSpec(badDHPair, &ir.FamilyIR{Family: "sealbox"}); err == nil {
		t.Fatal("ValidateScenarioSpec accepted unauthorized dh_pair scenario")
	}
	fbSpec := ir.ScenarioSpec{
		Name: "fb_witness", Family: "cascade_pqs", DHEncoding: ir.DHEquational,
		AcceptanceEvents:      []string{"InitAccepted"},
		FallbackWitnessEvents: []string{"RespFallbackDone"},
		RequiredGuards:        []string{"ErrPSKNotFound"},
		ExpectedTrues:         1,
	}
	goodFB := hdr + "event InitAccepted(key).\nevent RespFallbackDone(key).\nlet R(k : key) =\n  let m = aead_dec_hs(k) in\n  if m = m then (event InitAccepted(k))\n  else (event RespFallbackDone(k)).\n"
	if err := ir.ValidateEmittedModel(fbSpec, goodFB); err != nil {
		t.Fatalf("ValidateEmittedModel rejected valid dominated fallback witness: %v", err)
	}
	badFB := hdr + "event InitAccepted(key).\nevent RespFallbackDone(key).\nlet R(k : key) =\n  if k = k then (let m = aead_dec_hs(k) in event InitAccepted(k))\n  else (event RespFallbackDone(k)).\n"
	if err := ir.ValidateEmittedModel(fbSpec, badFB); err == nil {
		t.Fatal("ValidateEmittedModel accepted fallback witness without dominating pre-if decryption guard")
	}
}

type go2pvRepoCopier struct {
	srcRoot  string
	dstRoot  string
	skipDirs map[string]bool
}

func (c go2pvRepoCopier) visit(path string, d fs.DirEntry, walkErr error) error {
	if walkErr != nil {
		return walkErr
	}
	rel, err := filepath.Rel(c.srcRoot, path)
	if err != nil || rel == "." {
		return err
	}
	if d.IsDir() {
		return c.visitDir(rel, d.Name())
	}
	if !shouldCopyForGo2PV(rel) {
		return nil
	}
	raw, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	return os.WriteFile(filepath.Join(c.dstRoot, rel), raw, 0o600)
}

func (c go2pvRepoCopier) visitDir(rel, name string) error {
	if c.skipDirs[name] || rel == "spec/lean4" || rel == "spec/generated" {
		return filepath.SkipDir
	}
	return os.MkdirAll(filepath.Join(c.dstRoot, rel), 0o750)
}

func copyRepoGoSources(t *testing.T, srcRoot string) string {
	t.Helper()
	copier := go2pvRepoCopier{
		srcRoot: srcRoot,
		dstRoot: t.TempDir(),
		skipDirs: map[string]bool{
			".git": true, ".lake": true, "tools": true, "test": true,
			"verify": true, "docs": true, "scripts": true, "benchmarks": true,
		},
	}
	if err := filepath.WalkDir(srcRoot, copier.visit); err != nil {
		t.Fatalf("copyRepoGoSources: %v", err)
	}
	return copier.dstRoot
}

func shouldCopyForGo2PV(rel string) bool {
	rel = filepath.ToSlash(rel)
	if rel == "go.mod" || rel == "go.sum" {
		return true
	}
	if strings.HasPrefix(rel, "spec/protocol/") && strings.HasSuffix(rel, ".yml") {
		return true
	}
	if strings.HasSuffix(rel, "_test.go") {
		return false
	}
	return strings.HasSuffix(rel, ".go") || strings.HasSuffix(rel, ".s")
}

type fileMutation struct {
	relPath string
	oldStr  string
	newStr  string
}

func mutateFileInCopy(t *testing.T, copyRoot string, m fileMutation) {
	t.Helper()
	full := filepath.Join(copyRoot, filepath.FromSlash(m.relPath))
	raw, err := os.ReadFile(full)
	if err != nil {
		t.Fatalf("read %s: %v", m.relPath, err)
	}
	if !strings.Contains(string(raw), m.oldStr) {
		t.Fatalf("%s does not contain mutation target %q", m.relPath, m.oldStr)
	}
	updated := strings.Replace(string(raw), m.oldStr, m.newStr, 1)
	if err := os.WriteFile(full, []byte(updated), 0o600); err != nil {
		t.Fatalf("write %s: %v", m.relPath, err)
	}
}

type go2pvMutationCase struct {
	name    string
	relPath string
	oldStr  string
	newStr  string
	wantSub string
}

var go2pvMutationCases = []go2pvMutationCase{
	{
		name:    "missing_ik_f1c",
		relPath: "cascade/handshake_ik.go",
		oldStr:  `stTmp.mixHash("ik.f1c", outerCT)`,
		newStr:  `_ = outerCT`,
		wantSub: "ik.f1c",
	},
	{
		name:    "dropped_ik_mixdh_se",
		relPath: "cascade/handshake_ik_f2.go",
		oldStr:  `if err := h.st.mixDH(s0.dhSE); err != nil {`,
		newStr:  `if err := error(nil); err != nil { _ = s0.dhSE`,
		wantSub: "ik_mix_f2_pre",
	},
	{
		name:    "dropped_ik_mixkey_ksym",
		relPath: "cascade/handshake_ik_f2.go",
		oldStr:  `err := h.st.mixKey(h.kSym[:])`,
		newStr:  `var err error`,
		wantSub: "ik_mix_f2_pre",
	},
	{
		name:    "dropped_sealbox_mix_psk_final",
		relPath: "internal/cascade/header.go",
		oldStr:  `*ctx.finalKey, *ctx.finalNonce = ctx.st.MixPSKFinal(ctx.params.PSK, ctx.nonceLen)`,
		newStr:  `_ = ctx.params.PSK`,
		wantSub: "MixPSKFinal",
	},
	{
		name:    "reordered_authbox_verify_before_aead",
		relPath: "authbox/authbox.go",
		oldStr:  `d1 := decideAfterAEAD(hErr == nil && aeadErr == nil)`,
		newStr:  `_, _ = verifyAndExtractSingle(dst, verifyExtractArgs{senderVK: sender, pkHash: sk.pub.raw.PKHash, hFinal: or.TranscriptHash, inner: inner}); d1 := decideAfterAEAD(hErr == nil && aeadErr == nil)`,
		wantSub: "required strict ordering",
	},
	{
		name:    "dropped_resolver_fallback_rand",
		relPath: "cascade/handshake_ik.go",
		oldStr:  `_, _ = rand.Read(fallback[:])`,
		newStr:  `_ = rand.Reader; _ = fallback`,
		wantSub: "crypto/rand.Read",
	},
	{
		name:    "mutated_mldsaed448_prehash_alg",
		relPath: "sign/hybrid/mldsaed448/mldsaed448.go",
		oldStr:  `xof := keccak.NewSHAKE256()`,
		newStr:  `xof := keccak.NewSHA3512()`,
		wantSub: "unsupported composite pre-hash callee",
	},
	{
		name:    "mutated_mlkemecdh_combiner_order",
		relPath: "kem/hybrid/mlkemecdh/core_verified.go",
		oldStr:  "ssPQ := args.SSPQ\n\tssT := args.SST",
		newStr:  "ssPQ := args.SST\n\tssT := args.SSPQ",
		wantSub: "mlkemecdh_combine",
	},
	{
		name:    "mutated_domain_constant",
		relPath: "cascade/protocol_gen.go",
		oldStr:  `"cascade.v3.h0"`,
		newStr:  `"cascade.v3.h0.mutated"`,
		wantSub: `domain "h0"`,
	},
	{
		name:    "mutated_xwing_byte_label",
		relPath: "kem/hybrid/xwing/core_verified.go",
		oldStr:  `xwingCoreLabel0 byte = 0x5C`,
		newStr:  `xwingCoreLabel0 byte = 0x5D`,
		wantSub: "xwing_label",
	},
	{
		name:    "mutated_authbox_delegate_frame_type",
		relPath: "authbox/stream.go",
		oldStr:  `sw.state.WriteFrame(sw.w, boxaead.FrameDelegate, payload)`,
		newStr:  `sw.state.WriteFrame(sw.w, boxaead.FrameData, payload)`,
		wantSub: "3:uint8",
	},
	{
		name:    "injected_unknown_callee",
		relPath: "sealbox/sealbox.go",
		oldStr:  `if err := checkAppendAlias(dst, needed, args.plaintext, args.aad); err != nil {`,
		newStr:  `unknownProbeHelper(); if err := checkAppendAlias(dst, needed, args.plaintext, args.aad); err != nil {`,
		wantSub: "unclassified static callee",
	},
	{
		name:    "fips140_dual_arm_divergence",
		relPath: "kem/hybrid/xwing/xwing.go",
		oldStr:  `h := sha3.New256()`,
		newStr:  `h := sha3.New512()`,
		wantSub: "fips140.Enabled() branch divergence",
	},
	{
		name:    "fips140_operand_swap",
		relPath: "internal/boxaead/stream.go",
		oldStr:  "_, _ = xof.Write(cfg.StreamHeader)\n\t\t_, _ = xof.Write(cfg.StreamKey)",
		newStr:  "_, _ = xof.Write(cfg.StreamKey)\n\t\t_, _ = xof.Write(cfg.StreamHeader)",
		wantSub: "fips140.Enabled() branch divergence",
	},
	{
		name:    "unknown_callee_in_indirect_closure",
		relPath: "authbox/suite.go",
		oldStr:  `return k.SignWithOptions(msg, mldsaed448.Options{Context: context})`,
		newStr:  `unknownIndirectProbe(); return k.SignWithOptions(msg, mldsaed448.Options{Context: context})`,
		wantSub: "unclassified static callee",
	},
}

func TestGo2PVNegativeGoSourceMutations(t *testing.T) {
	srcRoot := repoRootPath(t)
	for _, tc := range go2pvMutationCases {
		t.Run(tc.name, func(t *testing.T) {
			runGo2PVMutationCase(t, srcRoot, tc)
		})
	}
}

func runGo2PVMutationCase(t *testing.T, srcRoot string, tc go2pvMutationCase) {
	t.Helper()
	copyRoot := copyRepoGoSources(t, srcRoot)
	if tc.name == "injected_unknown_callee" {
		mutateFileInCopy(t, copyRoot, fileMutation{
			relPath: "sealbox/sealbox.go",
			oldStr:  "func (pk *PublicKey) appendSeal(",
			newStr:  "func unknownProbeHelper() {}\n\nfunc (pk *PublicKey) appendSeal(",
		})
	}
	if tc.name == "unknown_callee_in_indirect_closure" {
		mutateFileInCopy(t, copyRoot, fileMutation{
			relPath: "authbox/suite.go",
			oldStr:  "func mldsa87Ed448Signer()",
			newStr:  "func unknownIndirectProbe() {}\n\nfunc mldsa87Ed448Signer()",
		})
	}
	mutateFileInCopy(t, copyRoot, fileMutation{relPath: tc.relPath, oldStr: tc.oldStr, newStr: tc.newStr})
	prog, specs, err := extract.Extract(copyRoot, filepath.Join(copyRoot, "spec", "protocol"))
	if err == nil {
		_, err = emit.EmitAll(prog, specs)
	}
	if err == nil {
		t.Fatalf("mutation %s unexpectedly passed extraction and emission", tc.name)
	}
	if !strings.Contains(err.Error(), tc.wantSub) {
		t.Fatalf("mutation %s error = %q, want substring %q", tc.name, err.Error(), tc.wantSub)
	}
}
