//go:build (!linux && !darwin) || android || ios || (darwin && !cgo)

package pqcfile

import (
	"errors"
	"io/fs"
	"os"
)

func openSource(path string) (*os.File, error) {
	return nil, &fs.PathError{Op: "open", Path: path, Err: errors.ErrUnsupported}
}

func openDestination(parent, _ string, _ bool) (openDirectory, error) {
	return nil, &fs.PathError{Op: "publish", Path: parent, Err: errors.ErrUnsupported}
}
