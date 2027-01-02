package audit

import (
	"context"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"
)

type memoryInventory struct {
	Stats   memSafeStats      `json:"stats"`
	Sources map[string]string `json:"sources"`
	Sites   []string          `json:"sites"`
}

// WriteMemoryInventory emits the full finding set, including repeated sites. The
// caller compares it with reviewed contracts separately from the package caps.
func WriteMemoryInventory(ctx context.Context, root string, out io.Writer) error {
	report, err := runMemSafeAudit(ctx, root)
	if err != nil {
		return err
	}
	if err := checkMemSafeCoverage(report.Stats); err != nil {
		return err
	}
	dir, err := os.OpenRoot(root)
	if err != nil {
		return err
	}
	defer dir.Close()
	inv := memoryInventory{Stats: report.Stats, Sources: make(map[string]string), Sites: make([]string, 0, len(report.Findings))}
	for _, f := range report.Findings {
		if !isMemSafeHeuristic(f.kind) {
			return fmt.Errorf("fatal finding: %s", f)
		}
		if err := inv.record(dir, f); err != nil {
			return err
		}
	}
	slices.Sort(inv.Sites)
	return json.NewEncoder(out).Encode(inv)
}

func (inv *memoryInventory) record(root *os.Root, f memSafeFinding) error {
	path, _, ok := strings.Cut(f.pos, ":")
	if !ok || !filepath.IsLocal(path) || strings.ContainsAny(f.fnName+f.kind+f.pos+f.detail+f.pkg, "\r\n\t") {
		return fmt.Errorf("invalid SSA location in %s", f.pkg)
	}
	if inv.Sources[path] == "" {
		raw, err := root.ReadFile(path)
		if err != nil {
			return err
		}
		inv.Sources[path] = fmt.Sprintf("%x", sha256.Sum256(raw))
	}
	inv.Sites = append(inv.Sites, strings.Join([]string{f.pkg, f.fnName, f.pos, f.kind, f.detail}, "\t"))
	return nil
}
