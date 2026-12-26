//go:build !darwin && (unix || windows)

package stateful

import "os"

func syncFileDurable(f *os.File) error {
	return f.Sync()
}
