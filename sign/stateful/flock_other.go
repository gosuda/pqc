//go:build !unix && !windows

package stateful

import "os"

func lockFileExclusive(_ *os.File) error { return ErrUnsupportedStateStore }
func unlockFile(_ *os.File) error        { return ErrUnsupportedStateStore }
func syncDirectory(_ string) error       { return ErrUnsupportedStateStore }
func syncFileDurable(_ *os.File) error   { return ErrUnsupportedStateStore }
