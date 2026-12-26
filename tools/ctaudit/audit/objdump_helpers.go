package audit

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

var (
	directZeroMemRe    = regexp.MustCompile(`runtime\.memclr|\bSTOS[BWLQ]?\b|\bMOV[BWLQ]\s+\$0x0,\s*[^,\n]*\(|\bSTP(?:\.[PW])?\s+\(ZR,\s*ZR\)|\bSTR[BHW]?\s+ZR,|\bMOV[BHWDU](?:\.[PW])?\s+ZR,`)
	stackFrameStoreRe  = regexp.MustCompile(`,\s*[^,\n]*\((?:R?SP)\)\s*$`)
	selfZero2OpRe      = regexp.MustCompile(`\b(?:XOR[BWLQ]?|XORPS|XORPD|PXOR)\s+([A-Z0-9]+),\s*([A-Z0-9]+)\b`)
	selfZero3OpRe      = regexp.MustCompile(`\b(?:VPXOR|VXORPS|VEOR)\s+([A-Z0-9.]+),\s*([A-Z0-9.]+),\s*([A-Z0-9.]+)\b`)
	immZeroRegRe       = regexp.MustCompile(`\b(?:MOV[BWLQD]|V?MOVI|FMOV[DQ])\s+\$0x0?,\s*([A-Z0-9.]+)\b`)
	copyZero2OpRe      = regexp.MustCompile(`\b(?:MOV[BWLQD]|VMOVQ|VMOVD|VMOVDQA|VMOV|VPBROADCAST[BWDQ]|VDUP)\s+([A-Z0-9.\[\]]+),\s*([A-Z][A-Z0-9.\[\]]+)\s*$`)
	amd64StoreRe       = regexp.MustCompile(`\b(?:MOV[BWLQ]|MOVUPS|MOVAPS|MOVDQU|MOVDQA|VMOVDQU|VMOVDQA|VMOVUPS)\s+([A-Z0-9]+),\s*[^,\n]*\(`)
	arm64StoreRe       = regexp.MustCompile(`\b(?:VST1|VST2|STP(?:\.[PW])?|STR[BHW]?|MOV[BHWDU](?:\.[PW])?|FMOV[DQ])\s+(?:\[?([A-Z0-9.]+)(?:,\s*([A-Z0-9.]+))?\]?|\(([A-Z0-9.]+),\s*([A-Z0-9.]+)\)),\s*[^,\n]*\(`)
	trailingRegWriteRe = regexp.MustCompile(`,\s*\[?([A-Z][A-Z0-9.\[\]]+)\]?\s*$`)
	unaryRegWriteRe    = regexp.MustCompile(`\b(?:INC[BWLQ]?|DEC[BWLQ]?|NEG[BWLQ]?|NOT[BWLQ]?|POP[LQ]?)\s+([A-Z][A-Z0-9]+)\s*$`)
)

// extractArchiveObjects unpacks every .o member from a Go ar archive so go tool objdump
// audits both _go_.o and every assembled .s object file (go tool objdump on .a only reads _go_.o).
func extractArchiveObjects(archivePath, tmpDir, prefix string) ([]string, error) {
	raw, err := os.ReadFile(archivePath) //nolint:gosec // temp archive built by ctaudit
	if err != nil {
		return nil, err
	}
	const magic = "!<arch>\n"
	if len(raw) < len(magic) || string(raw[:len(magic)]) != magic {
		return []string{archivePath}, nil
	}
	objs, err := scanArchiveMembers(raw[len(magic):], archivePath, tmpDir, prefix)
	if err != nil {
		return nil, err
	}
	if len(objs) == 0 {
		return []string{archivePath}, nil
	}
	return objs, nil
}

func scanArchiveMembers(bodyData []byte, archivePath, tmpDir, prefix string) ([]string, error) {
	var objs []string
	off := 0
	for off+60 <= len(bodyData) {
		name, size, err := parseArHeader(bodyData[off:off+60], len(bodyData)-off-60)
		if err != nil {
			return nil, fmt.Errorf("malformed ar header in %s at offset %d: %w", archivePath, off, err)
		}
		body := bodyData[off+60 : off+60+size]
		if strings.HasSuffix(name, ".o") {
			outPath := filepath.Join(tmpDir, fmt.Sprintf("%s_%d.o", prefix, len(objs)))
			if err := os.WriteFile(outPath, body, 0o600); err != nil { //nolint:gosec // controlled temp directory
				return nil, err
			}
			objs = append(objs, outPath)
		}
		off += 60 + size
		if off%2 == 1 {
			off++
		}
	}
	return objs, nil
}

func parseArHeader(hdr []byte, remaining int) (string, int, error) {
	name := strings.TrimSpace(strings.TrimRight(string(hdr[0:16]), "/ "))
	size64, err := strconv.ParseInt(strings.TrimSpace(string(hdr[48:58])), 10, 64)
	if err != nil || size64 < 0 || int(size64) > remaining {
		return "", 0, fmt.Errorf("invalid member size")
	}
	return name, int(size64), nil
}

func verifyClearNotEliminated(normSym string, lines []string) error {
	if strings.HasSuffix(normSym, ".Destroy") {
		if slices.ContainsFunc(lines, lineCallsClearLeaf) {
			return nil
		}
		return fmt.Errorf("ctaudit objdump: Destroy method %s does not invoke a verified clearing leaf", normSym)
	}
	if slices.ContainsFunc(lines, lineCallsClearLeaf) || hasZeroMemoryStore(lines) {
		return nil
	}
	return fmt.Errorf("ctaudit objdump: zeroing stores eliminated by DSE in %s", normSym)
}

var amd64GPRAliases = map[string]string{
	"EAX": "AX", "AX": "AX", "AL": "AX",
	"EBX": "BX", "BX": "BX", "BL": "BX",
	"ECX": "CX", "CX": "CX", "CL": "CX",
	"EDX": "DX", "DX": "DX", "DL": "DX",
	"ESI": "SI", "SI": "SI",
	"EDI": "DI", "DI": "DI",
}

func normRegName(r string) string {
	r = strings.TrimSpace(strings.ToUpper(r))
	if base, _, ok := strings.Cut(r, "."); ok {
		r = base
	}
	if len(r) >= 2 && r[1] >= '0' && r[1] <= '9' {
		if r[0] == 'Y' {
			return "X" + r[1:]
		}
		if r[0] == 'F' {
			return "V" + r[1:]
		}
	}
	if canon, ok := amd64GPRAliases[r]; ok {
		return canon
	}
	return r
}

// hasZeroMemoryStore verifies that a zeroization leaf actually writes zero to caller memory
// (excluding register-only zeroing and compiler prologue stack-slot zeroing via SP/RSP).
func hasZeroMemoryStore(lines []string) bool {
	// ABIInternal guarantees X15 == 0 on amd64 and ZR == 0 on arm64.
	zeroRegs := map[string]bool{"X15": true, "ZR": true}
	for _, line := range lines {
		if isDirectZeroMemStore(line) {
			return true
		}
		if isStoreFromZeroReg(line, zeroRegs) {
			return true
		}
		updateZeroRegs(line, zeroRegs)
	}
	return false
}

func isDirectZeroMemStore(line string) bool {
	if !directZeroMemRe.MatchString(line) {
		return false
	}
	if strings.Contains(line, "runtime.memclr") || strings.Contains(line, "STOS") {
		return true
	}
	return !stackFrameStoreRe.MatchString(line)
}

func updateZeroRegs(line string, zeroRegs map[string]bool) bool {
	if callInstRe.MatchString(line) {
		clear(zeroRegs)
		zeroRegs["X15"] = true
		zeroRegs["ZR"] = true
		return false
	}
	if dst := matchedSelfZeroDst(line); dst != "" {
		zeroRegs[dst] = true
		return true
	}
	if m := copyZero2OpRe.FindStringSubmatch(line); m != nil {
		src, dst := normRegName(m[1]), normRegName(m[2])
		if zeroRegs[src] {
			zeroRegs[dst] = true
			return true
		}
		clobberZeroReg(zeroRegs, dst)
		return false
	}
	// Default-clobber: any other instruction whose destination is a register invalidates its zero status.
	if m := trailingRegWriteRe.FindStringSubmatch(line); m != nil {
		clobberZeroReg(zeroRegs, normRegName(m[1]))
	} else if m := unaryRegWriteRe.FindStringSubmatch(line); m != nil {
		clobberZeroReg(zeroRegs, normRegName(m[1]))
	}
	return false
}

func clobberZeroReg(zeroRegs map[string]bool, dst string) {
	if dst != "" && dst != "X15" && dst != "ZR" {
		delete(zeroRegs, dst)
	}
}

func matchedSelfZeroDst(line string) string {
	if m := selfZero2OpRe.FindStringSubmatch(line); m != nil && normRegName(m[1]) == normRegName(m[2]) {
		return normRegName(m[2])
	}
	if m := selfZero3OpRe.FindStringSubmatch(line); m != nil && normRegName(m[1]) == normRegName(m[2]) {
		return normRegName(m[3])
	}
	if m := immZeroRegRe.FindStringSubmatch(line); m != nil {
		return normRegName(m[1])
	}
	return ""
}

func isStoreFromZeroReg(line string, zeroRegs map[string]bool) bool {
	if stackFrameStoreRe.MatchString(line) {
		return false
	}
	if m := amd64StoreRe.FindStringSubmatch(line); m != nil {
		return zeroRegs[normRegName(m[1])]
	}
	if m := arm64StoreRe.FindStringSubmatch(line); m != nil {
		for _, tok := range m[1:] {
			if tok != "" && zeroRegs[normRegName(tok)] {
				return true
			}
		}
	}
	return false
}

func lineCallsClearLeaf(line string) bool {
	return (callInstRe.MatchString(line) || tailJmpInstRe.MatchString(line)) && clearLeafRefRe.MatchString(line)
}

func findMorestackLandingPCs(lines []string) map[string]bool {
	pcs := make(map[string]bool)
	for i, line := range lines {
		if !strings.Contains(line, "runtime.morestack") {
			continue
		}
		for j := i; j >= 0 && j >= i-12; j-- {
			if j < i && (retInstRe.MatchString(lines[j]) || uncondJmpRe.MatchString(lines[j])) {
				break
			}
			if pc := extractLinePC(lines[j]); pc != "" {
				pcs[pc] = true
			}
		}
	}
	return pcs
}

func extractLinePC(line string) string {
	fields := strings.Fields(strings.TrimSpace(line))
	if len(fields) >= 2 && strings.HasPrefix(fields[1], "0x") {
		return strings.ToLower(fields[1])
	}
	return ""
}

func resolvePCRelTarget(line, goarch string) string {
	m := pcRelRe.FindStringSubmatch(line)
	if m == nil {
		return ""
	}
	var curPC, delta int64
	if _, err := fmt.Sscanf(extractLinePC(line), "0x%x", &curPC); err != nil {
		return ""
	}
	if _, err := fmt.Sscanf(m[1], "%d", &delta); err != nil {
		return ""
	}
	stride := int64(1)
	if goarch == "arm64" {
		stride = 4
	}
	return fmt.Sprintf("0x%x", curPC+delta*stride)
}

func isMorestackBranch(line, goarch string, morestackPCs map[string]bool) bool {
	if strings.Contains(line, "morestack") {
		return true
	}
	if target := resolvePCRelTarget(line, goarch); target != "" && morestackPCs[target] {
		return true
	}
	matches := hexTargetRe.FindAllString(line, -1)
	if len(matches) < 2 {
		return false
	}
	return morestackPCs[strings.ToLower(matches[len(matches)-1])]
}

func extractMatchingSourceLine(objdumpLine string, meta strictFuncMeta) (int, bool) {
	if meta.file == "" {
		return 0, false
	}
	fields := strings.Fields(strings.TrimSpace(objdumpLine))
	if len(fields) == 0 {
		return 0, false
	}
	fName, lnStr, ok := strings.Cut(fields[0], ":")
	if !ok || filepath.Base(fName) != meta.file {
		return 0, false
	}
	var ln int
	if _, err := fmt.Sscanf(lnStr, "%d", &ln); err != nil {
		return 0, false
	}
	return ln, true
}
