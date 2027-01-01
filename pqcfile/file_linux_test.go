//go:build !android

package pqcfile

import (
	"path/filepath"
	"testing"

	"golang.org/x/sys/unix"
)

func volatileStorage(t *testing.T, dst string) bool {
	t.Helper()
	var st unix.Statfs_t
	if err := unix.Statfs(filepath.Dir(dst), &st); err != nil {
		t.Fatal(err)
	}
	return st.Type == unix.TMPFS_MAGIC || st.Type == unix.OVERLAYFS_SUPER_MAGIC
}
