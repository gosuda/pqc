package audit

import (
	"bytes"
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
)

type linkedBinarySpec struct {
	ctSymbols             []string
	zeroizeLeafSymbols    []string
	zeroizeDestroySymbols []string
}

var (
	linkedSmokeTargets = []auditTarget{
		{goos: "darwin", goarch: "arm64"},
		{goos: "windows", goarch: "amd64"},
	}

	defaultLinkedSmokeSpec = linkedBinarySpec{
		ctSymbols: []string{
			"gosuda.org/pqc/internal/kernels.MontgomeryReduce",
			"gosuda.org/pqc/internal/kernels.BarrettReduce",
			"gosuda.org/pqc/internal/kernels.MLDSAFreeze",
			"gosuda.org/pqc/internal/kernels.X448CarryWeak",
			"gosuda.org/pqc/internal/kernels.X448CSwapLimb",
			"gosuda.org/pqc/internal/kernels.X448FeMul",
			"gosuda.org/pqc/internal/kernels.SNTRUPFqReduce64_4591",
			"gosuda.org/pqc/internal/kernels.HQCGFMul",
			"gosuda.org/pqc/internal/kernels.HQCBarrettReduce17669",
			"gosuda.org/pqc/aead/xaes256gcm.cmacDeriveK1",
			"gosuda.org/pqc/aead/xaes256gcm.xaesPrepareKDFBlocks",
		},
		zeroizeLeafSymbols: []string{
			"gosuda.org/pqc/internal/subtleext.Clear32",
			"gosuda.org/pqc/internal/subtleext.ClearBytes",
			"gosuda.org/pqc/internal/subtleext.ClearU64",
			"gosuda.org/pqc/aead/aegis256.(*Cipher).Clear",
		},
		zeroizeDestroySymbols: []string{
			"gosuda.org/pqc/kem/mlkem.(*PrivateKey).Destroy",
			"gosuda.org/pqc/sign/mldsa.(*PrivateKey).Destroy",
			"gosuda.org/pqc/curve/x448.(*PrivateKey).Destroy",
			"gosuda.org/pqc/curve/decaf448.(*Scalar).Destroy",
			"gosuda.org/pqc/aead/aegis256.(*aeadCipher).Destroy",
			"gosuda.org/pqc/aead/xaes256gcm.(*xaesCipher).Destroy",
			"gosuda.org/pqc/kem/sntrup.(*PrivateKey).Destroy",
			"gosuda.org/pqc/kem/hqc.(*PrivateKey).Destroy",
		},
	}

	// linkedArm64ST1Re captures ARM64 ST1/VST1 vector register list and memory base operand
	// so hasLinkedZeroStore only accepts stores whose source registers are proven zero.
	linkedArm64ST1Re = regexp.MustCompile(`\bV?ST1\s+\{([^}\n]+)\},\s*\[([^\]]+)\]`)
)

const linkedSmokeMainSrc = `package main

import (
	"fmt"
	"io"
	"os"

	"gosuda.org/pqc/aead/aegis256"
	"gosuda.org/pqc/aead/xaes256gcm"
	"gosuda.org/pqc/curve/decaf448"
	"gosuda.org/pqc/curve/x448"
	"gosuda.org/pqc/kem/hqc"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/kem/sntrup"
	"gosuda.org/pqc/sign/mldsa"
)

func main() {
	msg := []byte("ctaudit-linked-binary-smoke")
	if len(os.Args) > 1 {
		msg = []byte(os.Args[1])
	}
	var sink byte
	sink ^= runMLKEM()
	sink ^= runMLDSA(msg)
	sink ^= runCurves()
	sink ^= runAEADs(msg)
	sink ^= runSNTRUPAndHQC()
	_, _ = fmt.Fprintln(io.Discard, sink)
}

func runMLKEM() byte {
	sk, err := mlkem.GenerateKey(mlkem.MLKEM768())
	if err != nil {
		return 1
	}
	defer sk.Destroy()
	ss1, ct, err := sk.PublicKey().Encapsulate()
	if err != nil { return 1 }
	ss2, err := sk.Decapsulate(ct)
	if err != nil || len(ss1) == 0 || len(ss2) == 0 {
		return 2
	}
	return ss1[0] ^ ss2[0]
}

func runMLDSA(msg []byte) byte {
	sk, err := mldsa.GenerateKey(mldsa.MLDSA65())
	if err != nil {
		return 1
	}
	defer sk.Destroy()
	sig, err := sk.SignDeterministic(msg)
	if err != nil || len(sig) == 0 {
		return 2
	}
	if err := sk.PublicKey().Verify(msg, sig); err != nil {
		return 3
	}
	return sig[0]
}

func runCurves() byte {
	xk1, err := x448.GenerateKey()
	if err != nil {
		return 1
	}
	defer xk1.Destroy()
	xk2, err := x448.GenerateKey()
	if err != nil {
		return 2
	}
	defer xk2.Destroy()
	xss, err := xk1.ECDH(xk2.PublicKey())
	if err != nil || len(xss) == 0 {
		return 3
	}

	s1, err := decaf448.GenerateScalar()
	if err != nil {
		return 4
	}
	defer s1.Destroy()
	s2, err := decaf448.GenerateScalar()
	if err != nil {
		return 5
	}
	defer s2.Destroy()
	dh, err := s1.DH(s2.BasePublicKey())
	if err != nil {
		return 6
	}
	return xss[0] ^ dh[0]
}

func runAEADs(msg []byte) byte {
	var key [aegis256.KeySize]byte
	var nonce [aegis256.NonceSize]byte
	copy(key[:], msg)
	c := aegis256.NewCipher(&key)
	ct, err := c.SealCMT(nil, &nonce, msg, msg)
	if err != nil {
		c.Clear()
		return 1
	}
	pt, err := c.OpenCMT(nil, &nonce, ct, msg)
	c.Clear()
	if err != nil || len(pt) == 0 {
		return 2
	}

	aa, err := aegis256.New(key[:])
	if err != nil {
		return 2
	}
	defer aa.Destroy()
	act := aa.Seal(nil, nonce[:], msg, msg)
	apt, err := aa.Open(nil, nonce[:], act, msg)
	if err != nil || len(apt) == 0 {
		return 2
	}

	var xkey [xaes256gcm.KeySize]byte
	var xnonce [xaes256gcm.NonceSize]byte
	copy(xkey[:], msg)
	xa, err := xaes256gcm.New(xkey[:])
	if err != nil {
		return 3
	}
	defer xa.Destroy()
	xct := xa.Seal(nil, xnonce[:], msg, msg)
	xpt, err := xa.Open(nil, xnonce[:], xct, msg)
	if err != nil || len(xpt) == 0 {
		return 4
	}
	return pt[0] ^ apt[0] ^ xpt[0]
}

func runSNTRUPAndHQC() byte {
	ssk, err := sntrup.GenerateKey(sntrup.SNTRUP761())
	if err != nil {
		return 1
	}
	defer ssk.Destroy()
	sss1, sct, err := ssk.PublicKey().Encapsulate()
	if err != nil { return 1 }
	sss2, err := ssk.Decapsulate(sct)
	if err != nil || len(sss1) == 0 || len(sss2) == 0 {
		return 2
	}

	hsk, err := hqc.GenerateKey(hqc.HQC1())
	if err != nil {
		return 3
	}
	defer hsk.Destroy()
	hss1, hct, err := hsk.PublicKey().Encapsulate()
	if err != nil { return 1 }
	hss2, err := hsk.Decapsulate(hct)
	if err != nil || len(hss1) == 0 || len(hss2) == 0 {
		return 4
	}
	return sss1[0] ^ sss2[0] ^ hss1[0] ^ hss2[0]
}
`

// CheckLinkedBinarySmoke cross-compiles and links a temporary Go main binary exercising
// core constant-time primitives for both darwin/arm64 (Mach-O) and windows/amd64 (PE)
// with unstripped symbols, then runs go tool objdump -s over the final linked machine code
// to enforce symbol presence (non-vacuous), hardware DIV-freedom, and live zero-store preservation.
func CheckLinkedBinarySmoke(ctx context.Context, repoRoot string) error {
	absRoot, err := filepath.Abs(repoRoot)
	if err != nil {
		return fmt.Errorf("ctaudit linked-binary: resolve repoRoot: %w", err)
	}
	if realRoot, err := filepath.EvalSymlinks(absRoot); err == nil {
		absRoot = realRoot
	}
	tmpDir, err := os.MkdirTemp("", "ctaudit-linked-smoke-*")
	if err != nil {
		return fmt.Errorf("ctaudit linked-binary: create temp dir: %w", err)
	}
	defer os.RemoveAll(tmpDir)
	if realTmp, err := filepath.EvalSymlinks(tmpDir); err == nil {
		tmpDir = realTmp
	}

	if err := writeLinkedSmokeWorkspace(tmpDir, absRoot); err != nil {
		return err
	}
	return runAuditTargets(ctx, linkedSmokeTargets, 2, func(runCtx context.Context, tgt auditTarget) error {
		binPath, err := buildLinkedBinary(runCtx, tmpDir, tgt, true)
		if err != nil {
			return err
		}
		return auditLinkedBinary(runCtx, binPath, tgt, defaultLinkedSmokeSpec)
	})
}

func writeLinkedSmokeWorkspace(tmpDir, absRepoRoot string) error {
	goVer := readGoVersionFromGoMod(absRepoRoot)
	goMod := fmt.Sprintf("module example.com/ctaudit_linked_smoke\n\ngo %s\n", goVer)
	goWork := fmt.Sprintf("go %s\n\nuse (\n\t%s\n\t.\n)\n", goVer, strconv.Quote(absRepoRoot))
	if err := os.WriteFile(filepath.Join(tmpDir, "go.mod"), []byte(goMod), 0o600); err != nil {
		return fmt.Errorf("ctaudit linked-binary: write go.mod: %w", err)
	}
	if err := os.WriteFile(filepath.Join(tmpDir, "go.work"), []byte(goWork), 0o600); err != nil {
		return fmt.Errorf("ctaudit linked-binary: write go.work: %w", err)
	}
	if err := os.WriteFile(filepath.Join(tmpDir, "main.go"), []byte(linkedSmokeMainSrc), 0o600); err != nil {
		return fmt.Errorf("ctaudit linked-binary: write main.go: %w", err)
	}
	return nil
}

func readGoVersionFromGoMod(repoRoot string) string {
	raw, err := os.ReadFile(filepath.Join(repoRoot, "go.mod")) //nolint:gosec // repo root go.mod
	if err != nil {
		return "1.26.0"
	}
	for line := range strings.SplitSeq(string(raw), "\n") {
		if rest, ok := strings.CutPrefix(strings.TrimSpace(line), "go "); ok {
			if fields := strings.Fields(rest); len(fields) > 0 {
				return fields[0]
			}
		}
	}
	return "1.26.0"
}

func buildLinkedBinary(ctx context.Context, buildDir string, tgt auditTarget, useLocalGoWork bool) (string, error) {
	ext := ""
	if tgt.effectiveGOOS() == "windows" {
		ext = ".exe"
	}
	binPath := filepath.Join(buildDir, fmt.Sprintf("smoke_%s_%s%s", tgt.effectiveGOOS(), tgt.goarch, ext))
	// Keep symbols unstripped (no -s -w) so go tool objdump -s inspects the final linked machine code.
	args := []string{"build", "-o", binPath, "."}
	cmd := exec.CommandContext(ctx, "go", args...) //nolint:gosec // fixed go build invocation
	cmd.Dir = buildDir
	env := append(tgt.env(), "GOPROXY=off")
	if useLocalGoWork {
		env = append(env, "GOWORK="+filepath.Join(buildDir, "go.work"))
	} else {
		env = append(env, "GOWORK=off")
	}
	cmd.Env = env
	if out, err := cmd.CombinedOutput(); err != nil {
		return "", fmt.Errorf("ctaudit linked-binary (%s): build failed: %w\n%s", tgt.label(), err, string(out))
	}
	if err := verifyLinkedBinaryHeader(binPath, tgt); err != nil {
		return "", err
	}
	return binPath, nil
}

func verifyLinkedBinaryHeader(binPath string, tgt auditTarget) error {
	f, err := os.Open(binPath) //nolint:gosec // temp binary built by ctaudit
	if err != nil {
		return fmt.Errorf("ctaudit linked-binary (%s): open binary: %w", tgt.label(), err)
	}
	defer f.Close()
	var magic [4]byte
	if _, err := f.Read(magic[:]); err != nil {
		return fmt.Errorf("ctaudit linked-binary (%s): read header: %w", tgt.label(), err)
	}
	switch tgt.effectiveGOOS() {
	case "darwin":
		// 64-bit little-endian Mach-O magic (MH_MAGIC_64 = 0xfeedfacf -> cf fa ed fe).
		if !bytes.Equal(magic[:], []byte{0xcf, 0xfa, 0xed, 0xfe}) {
			return fmt.Errorf("ctaudit linked-binary (%s): unexpected Mach-O magic %x", tgt.label(), magic)
		}
	case "windows":
		if magic[0] != 'M' || magic[1] != 'Z' {
			return fmt.Errorf("ctaudit linked-binary (%s): unexpected PE magic %x", tgt.label(), magic[:2])
		}
	}
	return nil
}

func auditLinkedBinary(ctx context.Context, binPath string, tgt auditTarget, spec linkedBinarySpec) error {
	pattern := buildLinkedSymbolPattern(spec)
	cmd := exec.CommandContext(ctx, "go", "tool", "objdump", "-s", pattern, binPath) //nolint:gosec // temp linked binary
	out, err := cmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("ctaudit linked-binary (%s): objdump failed: %w\n%s", tgt.label(), err, string(out))
	}
	blocksBySym := indexLinkedObjdumpBlocks(string(out))
	if err := auditLinkedCTSymbols(blocksBySym, tgt, spec.ctSymbols); err != nil {
		return err
	}
	if err := auditLinkedZeroizeLeaves(blocksBySym, tgt, spec.zeroizeLeafSymbols); err != nil {
		return err
	}
	return auditLinkedZeroizeDestructors(blocksBySym, tgt, spec.zeroizeDestroySymbols)
}

func buildLinkedSymbolPattern(spec linkedBinarySpec) string {
	total := len(spec.ctSymbols) + len(spec.zeroizeLeafSymbols) + len(spec.zeroizeDestroySymbols)
	quoted := make([]string, 0, total)
	for _, sym := range spec.ctSymbols {
		quoted = append(quoted, regexp.QuoteMeta(sym))
	}
	for _, sym := range spec.zeroizeLeafSymbols {
		quoted = append(quoted, regexp.QuoteMeta(sym))
	}
	for _, sym := range spec.zeroizeDestroySymbols {
		quoted = append(quoted, regexp.QuoteMeta(sym))
	}
	return "^(" + strings.Join(quoted, "|") + ")$"
}

func indexLinkedObjdumpBlocks(dump string) map[string][]string {
	blocksBySym := make(map[string][]string)
	for _, blk := range parseObjdumpBlocks(dump) {
		blocksBySym[blk.name] = append(blocksBySym[blk.name], blk.lines...)
	}
	return blocksBySym
}

func auditLinkedCTSymbols(blocksBySym map[string][]string, tgt auditTarget, syms []string) error {
	divRe := divAmd64Re
	if tgt.goarch == "arm64" {
		divRe = divArm64Re
	}
	for _, sym := range syms {
		lines, ok := blocksBySym[sym]
		if !ok || len(lines) == 0 {
			return fmt.Errorf("ctaudit linked-binary (%s): expected CT symbol %s missing from linked binary", tgt.label(), sym)
		}
		for _, line := range lines {
			if divRe.MatchString(line) {
				return fmt.Errorf("ctaudit linked-binary (%s): forbidden hardware division in linked symbol %s: %s", tgt.label(), sym, strings.TrimSpace(line))
			}
		}
	}
	return nil
}

func auditLinkedZeroizeLeaves(blocksBySym map[string][]string, tgt auditTarget, syms []string) error {
	for _, sym := range syms {
		lines, ok := blocksBySym[sym]
		if !ok || len(lines) == 0 {
			return fmt.Errorf("ctaudit linked-binary (%s): expected zeroize leaf %s missing from linked binary", tgt.label(), sym)
		}
		if !hasLinkedZeroStore(lines, tgt.goarch) {
			return fmt.Errorf("ctaudit linked-binary (%s): zero-stores eliminated in linked symbol %s", tgt.label(), sym)
		}
	}
	return nil
}

func auditLinkedZeroizeDestructors(blocksBySym map[string][]string, tgt auditTarget, syms []string) error {
	for _, sym := range syms {
		lines, ok := blocksBySym[sym]
		if !ok || len(lines) == 0 {
			return fmt.Errorf("ctaudit linked-binary (%s): expected destructor %s missing from linked binary", tgt.label(), sym)
		}
		if blockCallsClearLeaf(sym, lines) || blockDelegatesDestroy(sym, lines) || hasLinkedZeroStore(lines, tgt.goarch) {
			continue
		}
		return fmt.Errorf("ctaudit linked-binary (%s): zeroization eliminated in linked destructor %s", tgt.label(), sym)
	}
	return nil
}

func hasLinkedZeroStore(lines []string, goarch string) bool {
	if hasZeroMemoryStore(lines, goarch) {
		return true
	}
	if goarch != "arm64" {
		return false
	}
	return hasProvenArm64ST1ZeroStore(lines)
}

func hasProvenArm64ST1ZeroStore(lines []string) bool {
	if len(lines) == 0 {
		return false
	}
	pcToIdx := make(map[string]int, len(lines))
	for i, line := range lines {
		if pc := extractLinePC(line); pc != "" {
			pcToIdx[pc] = i
		}
	}
	morestack := findMorestackLandingPCs(lines)
	preds := buildLinePredecessors(lines, pcToIdx, morestack, "arm64")
	inSets := solveMustZeroRegs(lines, preds)
	for i, line := range lines {
		if isProvenArm64ST1ZeroLine(line, inSets[i]) {
			return true
		}
	}
	return false
}

func isProvenArm64ST1ZeroLine(line string, zeroRegs map[string]bool) bool {
	m := linkedArm64ST1Re.FindStringSubmatch(line)
	if m == nil || isStackBaseOperand(m[2]) {
		return false
	}
	regs := strings.Split(m[1], ",")
	if len(regs) == 0 {
		return false
	}
	for _, rawReg := range regs {
		reg := normRegName(rawReg)
		if reg == "" || !zeroRegs[reg] {
			return false
		}
	}
	return true
}

func isStackBaseOperand(operand string) bool {
	base, _, _ := strings.Cut(operand, ",")
	switch strings.TrimSpace(strings.ToUpper(base)) {
	case "SP", "RSP", "BP", "RBP", "R29":
		return true
	default:
		return false
	}
}
