//go:build !android

package pqcfile

import (
	"errors"

	"golang.org/x/sys/unix"
)

func checkFilesystem(fd int, durable bool) error {
	var info unix.Statfs_t
	if err := unix.Fstatfs(fd, &info); err != nil {
		return err
	}
	// Limit publication to filesystems with local POSIX modes and rename
	// semantics. The 32-bit magic can be sign-extended in statfs on 32-bit Linux.
	switch int64(info.Type) & 0xffffffff {
	case unix.TMPFS_MAGIC, unix.OVERLAYFS_SUPER_MAGIC:
		// tmpfs is volatile by design; overlayfs can be mounted volatile.
		if durable {
			return errors.ErrUnsupported
		}
	case unix.EXT4_SUPER_MAGIC, unix.XFS_SUPER_MAGIC, unix.BTRFS_SUPER_MAGIC, unix.F2FS_SUPER_MAGIC:
	default:
		return errors.ErrUnsupported
	}
	return nil
}

// A POSIX default ACL inherits with a mask bounded by the requested mode;
// creation with 0600 does not grant any named user or group access.
func checkACL(int) error { return nil }

func rename(fd int, from, to string, overwrite bool) error {
	if overwrite {
		return unix.Renameat(fd, from, fd, to)
	}
	return unix.Renameat2(fd, from, fd, to, unix.RENAME_NOREPLACE)
}

func syncFD(fd int) error {
	for {
		err := unix.Fsync(fd)
		if !errors.Is(err, unix.EINTR) {
			return unsupported(err)
		}
	}
}
