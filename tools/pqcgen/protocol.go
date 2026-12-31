package main

import (
	"bytes"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"gosuda.org/pqc/tools/pqcgen/emit"
)

func loadProtocolSpec(specRoot *os.Root, filename string) (ProtocolSpec, error) {
	raw, err := specRoot.ReadFile(filename)
	if err != nil {
		return ProtocolSpec{}, fmt.Errorf("read %s: %w", filename, err)
	}
	spec, err := parseProtocolYAML(raw)
	if err != nil {
		return ProtocolSpec{}, fmt.Errorf("parse %s: %w", filename, err)
	}
	return spec, nil
}

type loadedProtocolSet struct {
	iesSpec           ProtocolSpec
	pqsSpec           ProtocolSpec
	hpkeSpec          ProtocolSpec
	hybridKEMSpec     ProtocolSpec
	hybridSignSpec    ProtocolSpec
	aeadCommitSpec    ProtocolSpec
	authBoxStreamSpec ProtocolSpec
	present           map[string]bool
	scenarios         []string
}

func expectedFamilyForSpecFile(name string) (string, bool) {
	families := map[string]string{
		"cascade_ies.yml":    "ies",
		"cascade_pqs.yml":    "pqs",
		"hpke.yml":           "hpke",
		"hybrid_kem.yml":     "hybrid_kem",
		"hybrid_sign.yml":    "hybrid_sign",
		"aead_commit.yml":    "aead_commit",
		"authbox_stream.yml": "authbox_stream",
	}
	fam, ok := families[name]
	return fam, ok
}

func (s *loadedProtocolSet) specSlot(name string) *ProtocolSpec {
	slots := map[string]*ProtocolSpec{
		"cascade_ies.yml":    &s.iesSpec,
		"cascade_pqs.yml":    &s.pqsSpec,
		"hpke.yml":           &s.hpkeSpec,
		"hybrid_kem.yml":     &s.hybridKEMSpec,
		"hybrid_sign.yml":    &s.hybridSignSpec,
		"aead_commit.yml":    &s.aeadCommitSpec,
		"authbox_stream.yml": &s.authBoxStreamSpec,
	}
	return slots[name]
}

func (s *loadedProtocolSet) recordSpec(name string, spec ProtocolSpec, seen map[string]string) error {
	if s.present == nil {
		s.present = make(map[string]bool)
	}
	if wantFamily, ok := expectedFamilyForSpecFile(name); ok && spec.Family != wantFamily {
		return fmt.Errorf("%s declares family %q, want %q", name, spec.Family, wantFamily)
	}
	s.present[name] = true
	if dst := s.specSlot(name); dst != nil {
		*dst = spec
	}
	var err error
	s.scenarios, err = appendUniqueScenarios(s.scenarios, seen, name, spec.SecurityScenarios)
	return err
}

func (s loadedProtocolSet) domainSet() emit.ProtocolDomainSet {
	return emit.ProtocolDomainSet{
		IES:             s.iesSpec.Domains,
		PQS:             s.pqsSpec.Domains,
		HPKE:            s.hpkeSpec.Domains,
		HybridKEM:       s.hybridKEMSpec.Domains,
		HybridKEMPrefix: s.hybridKEMSpec.DomainPrefix,
		HybridSign:      s.hybridSignSpec.Domains,
		AEADCommit:      s.aeadCommitSpec.Domains,
		AuthBoxStream:   s.authBoxStreamSpec.Domains,
	}
}

func validateExactDomainKeys(file string, domains map[string]string, allowed ...string) error {
	allowSet := make(map[string]bool, len(allowed))
	for _, k := range allowed {
		allowSet[k] = true
		if domains[k] == "" {
			return fmt.Errorf("%s missing required domain %q", file, k)
		}
	}
	var extras []string
	for k := range domains {
		if !allowSet[k] {
			extras = append(extras, k)
		}
	}
	if len(extras) > 0 {
		sort.Strings(extras)
		return fmt.Errorf("%s contains unknown domain key(s): %s", file, strings.Join(extras, ", "))
	}
	return nil
}

func (s loadedProtocolSet) validateComplete(specDir string) error {
	required := []string{
		"cascade_ies.yml",
		"cascade_pqs.yml",
		"hpke.yml",
		"hybrid_kem.yml",
		"hybrid_sign.yml",
		"aead_commit.yml",
		"authbox_stream.yml",
	}
	for _, name := range required {
		if !s.present[name] {
			return fmt.Errorf("spec dir %s missing required %s", specDir, name)
		}
	}
	domainChecks := []struct {
		file    string
		domains map[string]string
		allowed []string
	}{
		{"cascade_ies.yml", s.iesSpec.Domains, []string{
			"pkhash", "h0", "ck0", "ck0_psk", "hi", "step",
			"psk_final", "stream", "keygen", "authbox_sig", "authbox_ctx",
		}},
		{"cascade_pqs.yml", s.pqsSpec.Domains, []string{
			"ctx_handshake", "h", "k", "confirm", "psk_salt", "cpace", "sym",
			"cpace_ci", "cpace_ad", "h0", "ck0", "id",
			"tr_i2r", "tr_r2i", "hp_i2r", "hp_r2i", "ratchet_0", "psk_next", "psk_id",
			"seg_k", "seg_iv", "seg_nxt",
			"ratchet_h", "ratchet_confirm", "ratchet_c_i2r", "ratchet_c_r2i",
			"ratchet_hp_i2r", "ratchet_hp_r2i", "ratchet_root",
		}},
		{"hpke.yml", s.hpkeSpec.Domains, []string{"version", "suite_std", "suite_private"}},
		{"hybrid_kem.yml", s.hybridKEMSpec.Domains, []string{"xwing_label", "mlkem_ecdh_p256", "mlkem_ecdh_p384"}},
		{"hybrid_sign.yml", s.hybridSignSpec.Domains, []string{"prefix", "mldsa65_ed25519", "mldsa87_ed448", "skgen"}},
		{"aead_commit.yml", s.aeadCommitSpec.Domains, []string{
			"aegis256_cmt_ad", "standalone_ctx_xaes", "standalone_ctx_gcmsiv",
			"ctx_xaes", "ctx_gcmsiv", "ctx_xchacha",
			"stream_init", "stream_rekey", "stream_ctx",
		}},
		{"authbox_stream.yml", s.authBoxStreamSpec.Domains, []string{
			"init", "delegate", "delegate_sig", "chunk_msg", "chunk_sig", "chain",
		}},
	}
	for _, dc := range domainChecks {
		if err := validateExactDomainKeys(dc.file, dc.domains, dc.allowed...); err != nil {
			return err
		}
	}
	if s.hybridKEMSpec.DomainPrefix == "" {
		return fmt.Errorf("hybrid_kem.yml missing required domain_prefix")
	}
	return nil
}

func discoverProtocolYAMLFiles(specDir string) ([]string, error) {
	entries, err := os.ReadDir(specDir)
	if err != nil {
		return nil, fmt.Errorf("read spec dir %s: %w", specDir, err)
	}
	names := make([]string, 0, len(entries))
	for _, e := range entries {
		if !e.IsDir() && strings.HasSuffix(e.Name(), ".yml") {
			names = append(names, e.Name())
		}
	}
	sort.Strings(names)
	return names, nil
}

func appendUniqueScenarios(dst []string, seen map[string]string, file string, scenarios []string) ([]string, error) {
	for _, sc := range scenarios {
		if prev, dup := seen[sc]; dup {
			return nil, fmt.Errorf("duplicate proverif scenario %q in %s and %s", sc, prev, file)
		}
		seen[sc] = file
		dst = append(dst, sc)
	}
	return dst, nil
}

func loadAllProtocolSpecs(specDir string) (loadedProtocolSet, error) {
	names, err := discoverProtocolYAMLFiles(specDir)
	if err != nil {
		return loadedProtocolSet{}, err
	}
	specRoot, err := os.OpenRoot(specDir)
	if err != nil {
		return loadedProtocolSet{}, fmt.Errorf("open spec dir %s: %w", specDir, err)
	}
	defer func() {
		_ = specRoot.Close()
	}()

	var out loadedProtocolSet
	seen := make(map[string]string)
	for _, name := range names {
		spec, err := loadProtocolSpec(specRoot, name)
		if err != nil {
			return loadedProtocolSet{}, err
		}
		if err := out.recordSpec(name, spec, seen); err != nil {
			return loadedProtocolSet{}, err
		}
	}
	if err := out.validateComplete(specDir); err != nil {
		return loadedProtocolSet{}, err
	}
	return out, nil
}

type generatedFile struct {
	relPath string
	data    []byte
}

func emitAllProtocolGoFiles(loaded loadedProtocolSet) ([]generatedFile, error) {
	emitters := []struct {
		relPath string
		fn      func() ([]byte, error)
	}{
		{filepath.Join("internal", "cascade", "cascade_gen.go"), func() ([]byte, error) { return emit.CascadeIESGo(loaded.iesSpec.Domains) }},
		{filepath.Join("cascade", "protocol_gen.go"), func() ([]byte, error) { return emit.CascadePQSGo(loaded.pqsSpec.Domains) }},
		{filepath.Join("hpke", "domains_gen.go"), func() ([]byte, error) { return emit.HPKEDomainsGo(loaded.hpkeSpec.Domains) }},
		{filepath.Join("kem", "hybrid", "xwing", "domains_gen.go"), func() ([]byte, error) { return emit.XWingDomainsGo(loaded.hybridKEMSpec.Domains) }},
		{filepath.Join("kem", "hybrid", "mlkemecdh", "domains_gen.go"), func() ([]byte, error) { return emit.MLKEMECDHDomainsGo(loaded.hybridKEMSpec.Domains) }},
		{filepath.Join("sign", "hybrid", "mldsaed25519", "domains_gen.go"), func() ([]byte, error) { return emit.MLDSAEd25519DomainsGo(loaded.hybridSignSpec.Domains) }},
		{filepath.Join("sign", "hybrid", "mldsaed448", "domains_gen.go"), func() ([]byte, error) { return emit.MLDSAEd448DomainsGo(loaded.hybridSignSpec.Domains) }},
		{filepath.Join("aead", "aegis256", "domains_gen.go"), func() ([]byte, error) { return emit.AEGIS256DomainsGo(loaded.aeadCommitSpec.Domains) }},
		{filepath.Join("aead", "xaes256gcm", "domains_gen.go"), func() ([]byte, error) { return emit.XAES256GCMDomainsGo(loaded.aeadCommitSpec.Domains) }},
		{filepath.Join("aead", "aesgcmsiv", "domains_gen.go"), func() ([]byte, error) { return emit.AESGCMSIVDomainsGo(loaded.aeadCommitSpec.Domains) }},
		{filepath.Join("internal", "boxaead", "domains_gen.go"), func() ([]byte, error) { return emit.BoxAEADDomainsGo(loaded.aeadCommitSpec.Domains) }},
		{filepath.Join("authbox", "domains_gen.go"), func() ([]byte, error) { return emit.AuthBoxDomainsGo(loaded.authBoxStreamSpec.Domains) }},
	}
	out := make([]generatedFile, 0, len(emitters))
	for _, e := range emitters {
		data, err := e.fn()
		if err != nil {
			return nil, fmt.Errorf("emit %s: %w", e.relPath, err)
		}
		out = append(out, generatedFile{relPath: e.relPath, data: data})
	}
	return out, nil
}

// writeFileIfChanged skips rewriting path when its existing bytes are already identical,
// avoiding unnecessary mtime churn on untouched generated artifacts.
func writeFileIfChanged(path string, data []byte) error {
	if existing, err := os.ReadFile(path); err == nil && bytes.Equal(existing, data) { //nolint:gosec // CLI generator target file
		return nil
	}
	return os.WriteFile(path, data, 0o600) //nolint:gosec // CLI generator output
}

func writeProtocolGoFiles(cleanRoot string, loaded loadedProtocolSet) error {
	files, err := emitAllProtocolGoFiles(loaded)
	if err != nil {
		return err
	}
	for _, f := range files {
		fullPath := filepath.Join(cleanRoot, f.relPath)
		dir := filepath.Dir(fullPath)
		if err := os.MkdirAll(dir, 0o750); err != nil { //nolint:gosec // CLI generator target directory
			return fmt.Errorf("mkdir %s: %w", dir, err)
		}
		if err := writeFileIfChanged(fullPath, f.data); err != nil {
			return fmt.Errorf("write %s: %w", f.relPath, err)
		}
	}
	return nil
}

func writeProVerifModels(cleanRoot string, loaded loadedProtocolSet) (int, error) {
	pvDir := filepath.Join(cleanRoot, "verify", "proverif", "generated")
	if err := os.MkdirAll(pvDir, 0o750); err != nil { //nolint:gosec // CLI generator target directory
		return 0, fmt.Errorf("mkdir %s: %w", pvDir, err)
	}
	arts, err := emit.ProVerifModels(loaded.scenarios, loaded.domainSet())
	if err != nil {
		return 0, fmt.Errorf("emit proverif models: %w", err)
	}
	for _, a := range arts {
		if err := writeFileIfChanged(filepath.Join(pvDir, a.Filename), a.Content); err != nil {
			return 0, fmt.Errorf("write %s: %w", a.Filename, err)
		}
	}
	manifest := emit.ProVerifManifest(arts)
	if err := writeFileIfChanged(filepath.Join(pvDir, "manifest.txt"), manifest); err != nil {
		return 0, fmt.Errorf("write manifest.txt: %w", err)
	}
	return len(arts), nil
}

func writeCryptoVerifModels(cleanRoot string, loaded loadedProtocolSet) (int, error) {
	cvDir := filepath.Join(cleanRoot, "verify", "cryptoverif", "generated")
	if err := os.MkdirAll(cvDir, 0o750); err != nil { //nolint:gosec // CLI generator target directory
		return 0, fmt.Errorf("mkdir %s: %w", cvDir, err)
	}
	arts, err := emit.CryptoVerifModels(loaded.pqsSpec.Domains)
	if err != nil {
		return 0, fmt.Errorf("emit cryptoverif models: %w", err)
	}
	for _, a := range arts {
		if err := writeFileIfChanged(filepath.Join(cvDir, a.Filename), a.Content); err != nil {
			return 0, fmt.Errorf("write %s: %w", a.Filename, err)
		}
	}
	manifest := emit.CryptoVerifManifest(arts)
	if err := writeFileIfChanged(filepath.Join(cvDir, "manifest.txt"), manifest); err != nil {
		return 0, fmt.Errorf("write cryptoverif manifest.txt: %w", err)
	}
	return len(arts), nil
}

func generateProtocols(cleanRoot, specDir string) (int, error) {
	loaded, err := loadAllProtocolSpecs(specDir)
	if err != nil {
		return 0, err
	}
	if err := writeProtocolGoFiles(cleanRoot, loaded); err != nil {
		return 0, err
	}
	nPV, err := writeProVerifModels(cleanRoot, loaded)
	if err != nil {
		return 0, err
	}
	if _, err := writeCryptoVerifModels(cleanRoot, loaded); err != nil {
		return 0, err
	}
	return nPV, nil
}
