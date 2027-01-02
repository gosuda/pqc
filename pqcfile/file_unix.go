//go:build (linux && !android) || (darwin && !ios && cgo)

package pqcfile

import (
	"crypto/rand"
	"errors"
	"io/fs"
	"os"
	"path/filepath"

	"golang.org/x/sys/unix"
)

const tempPrefix = ".pqcfile-"

type unixDestination struct {
	fd     int
	parent string
	name   string
}

func openSource(path string) (*os.File, error) {
	// Opening a FIFO must not wait for a writer before we can check its type.
	fd, err := openReadOnly(path, unix.O_NONBLOCK)
	if err != nil {
		return nil, err
	}
	var st unix.Stat_t
	err = unix.Fstat(fd, &st)
	if err == nil && st.Mode&unix.S_IFMT != unix.S_IFREG {
		err = fs.ErrInvalid
	}
	if err != nil {
		err = &fs.PathError{Op: "stat", Path: path, Err: err}
		combine(&err, closeFD(fd, path))
		return nil, err
	}
	return os.NewFile(uintptr(fd), path), nil
}

func openReadOnly(path string, flags int) (int, error) {
	for {
		fd, err := unix.Open(path, unix.O_RDONLY|unix.O_CLOEXEC|flags, 0)
		if errors.Is(err, unix.EINTR) {
			continue
		}
		if err != nil {
			return -1, &fs.PathError{Op: "open", Path: path, Err: err}
		}
		return fd, nil
	}
}

func openDestination(parent, name string, durable bool) (openDirectory, error) {
	fd, err := openReadOnly(parent, unix.O_DIRECTORY)
	if err != nil {
		return nil, err
	}
	dir := unixDestination{fd: fd, parent: parent, name: name}
	if err := checkFilesystem(fd, durable); err != nil {
		err = &fs.PathError{Op: "check filesystem", Path: parent, Err: err}
		combine(&err, dir.Close())
		return nil, err
	}
	return dir, nil
}

func (d unixDestination) check(src *os.File, overwrite bool) error {
	var dst unix.Stat_t
	if err := unix.Fstatat(d.fd, d.name, &dst, unix.AT_SYMLINK_NOFOLLOW); err != nil {
		if errors.Is(err, fs.ErrNotExist) {
			return nil
		}
		return d.pathError("stat", d.name, err)
	}
	same, err := d.sameSource(src, &dst)
	if err != nil {
		return err
	}
	if same {
		return d.pathError("publish", d.name, fs.ErrInvalid)
	}
	if !overwrite {
		return d.pathError("publish", d.name, fs.ErrExist)
	}
	if dst.Mode&unix.S_IFMT == unix.S_IFDIR {
		return d.pathError("publish", d.name, fs.ErrInvalid)
	}
	return nil
}

func (d unixDestination) sameSource(src *os.File, dst *unix.Stat_t) (bool, error) {
	if dst.Mode&unix.S_IFMT == unix.S_IFLNK {
		var target unix.Stat_t
		if err := unix.Fstatat(d.fd, d.name, &target, 0); err != nil {
			// The symlink itself is still an existing entry, but links with
			// no target cannot alias the opened source.
			if errors.Is(err, fs.ErrNotExist) || errors.Is(err, unix.ELOOP) || errors.Is(err, unix.ENOTDIR) {
				return false, nil
			}
			return false, d.pathError("stat", d.name, err)
		}
		dst = &target
	}
	var source unix.Stat_t
	if err := unix.Fstat(int(src.Fd()), &source); err != nil {
		return false, &fs.PathError{Op: "stat", Path: src.Name(), Err: err}
	}
	return source.Dev == dst.Dev && source.Ino == dst.Ino, nil
}

func (d unixDestination) create() (string, stagedFile, error) {
	for {
		name := tempPrefix + rand.Text()
		if name == d.name {
			continue
		}
		fd, err := unix.Openat(d.fd, name, unix.O_WRONLY|unix.O_CREAT|unix.O_EXCL|unix.O_CLOEXEC, 0o600)
		if errors.Is(err, fs.ErrExist) {
			continue
		}
		if err != nil {
			return "", nil, d.pathError("create", name, err)
		}
		file := unixFile{os.NewFile(uintptr(fd), filepath.Join(d.parent, name))}
		if err := checkPrivate(fd); err != nil {
			err = d.pathError("check permissions", name, err)
			combine(&err, file.Close())
			combine(&err, d.remove(name))
			return "", nil, err
		}
		return name, file, nil
	}
}

func checkPrivate(fd int) error {
	var st unix.Stat_t
	if err := unix.Fstat(fd, &st); err != nil {
		return err
	}
	if st.Mode&0o077 != 0 || int(st.Uid) != os.Geteuid() {
		return errors.ErrUnsupported
	}
	return checkACL(fd)
}

func (d unixDestination) publish(name string, overwrite bool) error {
	if err := rename(d.fd, name, d.name, overwrite); err != nil {
		return d.pathError("publish", d.name, unsupported(err))
	}
	return nil
}

func (d unixDestination) remove(name string) error {
	if err := unix.Unlinkat(d.fd, name, 0); err != nil {
		return d.pathError("remove", name, err)
	}
	return nil
}

func (d unixDestination) sync() error {
	if err := syncFD(d.fd); err != nil {
		return &fs.PathError{Op: "sync", Path: d.parent, Err: err}
	}
	return nil
}

func (d unixDestination) Close() error { return closeFD(d.fd, d.parent) }

func closeFD(fd int, path string) error {
	// Do not retry on EINTR: the descriptor may have already been released.
	if err := unix.Close(fd); err != nil {
		return &fs.PathError{Op: "close", Path: path, Err: err}
	}
	return nil
}

func (d unixDestination) pathError(op, name string, err error) error {
	return &fs.PathError{Op: op, Path: filepath.Join(d.parent, name), Err: err}
}

type unixFile struct{ *os.File }

func (f unixFile) Sync() error {
	if err := syncFD(int(f.Fd())); err != nil {
		return &fs.PathError{Op: "sync", Path: f.Name(), Err: err}
	}
	return nil
}

func unsupported(err error) error {
	switch {
	case errors.Is(err, unix.ENOSYS), errors.Is(err, unix.EOPNOTSUPP), errors.Is(err, unix.EINVAL), errors.Is(err, unix.EXDEV):
		return errors.Join(errors.ErrUnsupported, err)
	default:
		return err
	}
}
