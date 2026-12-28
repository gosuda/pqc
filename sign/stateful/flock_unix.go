//go:build unix

package stateful

import (
	"errors"
	"os"

	"golang.org/x/sys/unix"
)

func lockFileExclusive(f *os.File) error {
	for {
		err := unix.Flock(int(f.Fd()), unix.LOCK_EX)
		if !errors.Is(err, unix.EINTR) {
			return err
		}
	}
}

func unlockFile(f *os.File) error {
	for {
		err := unix.Flock(int(f.Fd()), unix.LOCK_UN)
		if !errors.Is(err, unix.EINTR) {
			return err
		}
	}
}

func syncDirectory(dir string) error {
	df, err := os.Open(dir) //nolint:gosec // state directory sync
	if err != nil {
		return err
	}
	syncErr := syncFileDurable(df)
	closeErr := df.Close()
	if syncErr != nil {
		return syncErr
	}
	return closeErr
}
