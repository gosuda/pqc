//go:build darwin

package stateful

import (
	"errors"
	"os"

	"golang.org/x/sys/unix"
)

func syncFileDurable(f *os.File) error {
	for {
		_, err := unix.FcntlInt(f.Fd(), unix.F_FULLFSYNC, 0)
		if err == nil {
			return nil
		}
		if errors.Is(err, unix.EINTR) {
			continue
		}
		if errors.Is(err, unix.ENOTSUP) || errors.Is(err, unix.EINVAL) || errors.Is(err, unix.ENOTTY) {
			return f.Sync()
		}
		return err
	}
}
