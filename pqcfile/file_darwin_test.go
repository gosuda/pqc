//go:build !ios && cgo

package pqcfile

import (
	"errors"
	"os/exec"
	"path/filepath"
	"testing"
)

func volatileStorage(*testing.T, string) bool { return false }

func TestDarwinRefusesInheritedACL(t *testing.T) {
	p := pathsForTest(t)
	cmd := exec.CommandContext(t.Context(), "/bin/chmod", "+a", "everyone allow read,file_inherit", filepath.Dir(p.dst))
	if output, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("install inheritable ACL: %v: %s", err, output)
	}
	if err := Decrypt(callbacks{copyStream}, p.dst, p.src, nil); !errors.Is(err, errors.ErrUnsupported) {
		t.Fatalf("directory ACL: %v", err)
	}
	requireAbsent(t, p.dst)
	requireClean(t, p)
}
