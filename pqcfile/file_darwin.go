//go:build !ios && cgo

package pqcfile

/*
#include <errno.h>
#include <sys/acl.h>

static int acl_status(int fd) {
	acl_t acl = acl_get_fd_np(fd, ACL_TYPE_EXTENDED);
	if (acl == NULL) {
		return errno;
	}
	acl_free(acl);
	return 0;
}
*/
import "C"

import (
	"errors"

	"golang.org/x/sys/unix"
)

func checkFilesystem(fd int, _ bool) error {
	var info unix.Statfs_t
	if err := unix.Fstatfs(fd, &info); err != nil {
		return err
	}
	if info.Flags&unix.MNT_LOCAL == 0 || info.Flags&unix.MNT_IGNORE_OWNERSHIP != 0 {
		return errors.ErrUnsupported
	}
	// Use filesystems that enforce private modes and local rename semantics.
	switch unix.ByteSliceToString(info.Fstypename[:]) {
	case "apfs", "hfs":
	default:
		return errors.ErrUnsupported
	}
	// Darwin ACLs can grant access independently of mode bits. Refuse
	// directories with ACLs instead of risking a permissive inherited ACL.
	return checkACL(fd)
}

func checkACL(fd int) error {
	switch status := unix.Errno(C.acl_status(C.int(fd))); status {
	case unix.ENOENT:
		return nil
	case 0:
		return errors.ErrUnsupported
	default:
		return unsupported(status)
	}
}

func rename(fd int, from, to string, overwrite bool) error {
	if overwrite {
		return unix.Renameat(fd, from, fd, to)
	}
	return unix.RenameatxNp(fd, from, fd, to, unix.RENAME_EXCL)
}

func syncFD(fd int) error {
	for {
		_, err := unix.FcntlInt(uintptr(fd), unix.F_FULLFSYNC, 0)
		if !errors.Is(err, unix.EINTR) {
			return unsupported(err)
		}
	}
}
