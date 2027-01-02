//go:build (linux && !android) || (darwin && !ios && cgo)

package pqcfile

import (
	"errors"
	"io/fs"
	"path/filepath"
	"testing"
)

type faultDestination struct {
	openDirectory
	fault fault
}

type fault struct {
	write, closeFile, syncFile, publish, syncDir, closeDir, remove error
}

func (d faultDestination) create() (string, stagedFile, error) {
	name, file, err := d.openDirectory.create()
	if err != nil {
		return "", nil, err
	}
	return name, faultFile{file, d.fault}, nil
}

func (d faultDestination) publish(name string, overwrite bool) error {
	if d.fault.publish != nil {
		return d.fault.publish
	}
	return d.openDirectory.publish(name, overwrite)
}

func (d faultDestination) sync() error {
	if d.fault.syncDir != nil {
		return d.fault.syncDir
	}
	return d.openDirectory.sync()
}

func (d faultDestination) remove(name string) error {
	if d.fault.remove != nil {
		return d.fault.remove
	}
	return d.openDirectory.remove(name)
}

func (d faultDestination) Close() error {
	err := d.openDirectory.Close()
	combine(&err, d.fault.closeDir)
	return err
}

type faultFile struct {
	stagedFile
	fault fault
}

func (f faultFile) Write(p []byte) (int, error) {
	if f.fault.write != nil {
		n, err := f.stagedFile.Write(p[:len(p)/2])
		combine(&err, f.fault.write)
		return n, err
	}
	return f.stagedFile.Write(p)
}

func (f faultFile) Close() error {
	err := f.stagedFile.Close()
	combine(&err, f.fault.closeFile)
	return err
}

func (f faultFile) Sync() error { return f.fault.syncFile }

func inject(t *testing.T, p paths, f fault, cfg Config) error {
	t.Helper()
	// Injected syncs do not require durable storage on the test host.
	d, err := openDestination(filepath.Dir(p.dst), filepath.Base(p.dst), false)
	if err != nil {
		t.Fatal(err)
	}
	op := operation{dir: faultDestination{d, f}, cfg: cfg, handler: streamHandler{enc: callbacks{copyStream}}}
	return op.execute(p.src)
}

func TestBeforePublishFailures(t *testing.T) {
	for _, tc := range []struct {
		name string
		f    fault
		want error
	}{
		{"write", fault{write: errInjected}, errInjected},
		{"close", fault{closeFile: errInjected}, errInjected},
		{"file sync", fault{syncFile: errInjected}, errInjected},
		{"unsupported file sync", fault{syncFile: errors.ErrUnsupported}, errors.ErrUnsupported},
		{"unsupported publish", fault{publish: errors.ErrUnsupported}, errors.ErrUnsupported},
	} {
		t.Run(tc.name, func(t *testing.T) {
			for _, overwrite := range []bool{false, true} {
				p := pathsForTest(t)
				if overwrite {
					writeFile(t, p.dst, "existing")
				}
				err := inject(t, p, tc.f, Config{Overwrite: overwrite, Durable: true})
				var durability *DurabilityError
				if !errors.Is(err, tc.want) || errors.As(err, &durability) {
					t.Fatalf("pre-publication failure: %v", err)
				}
				if overwrite {
					requireContent(t, p.dst, "existing")
				} else {
					requireAbsent(t, p.dst)
				}
				requireClean(t, p)
			}
		})
	}
}

func TestCleanupFailurePreservesCauses(t *testing.T) {
	p := pathsForTest(t)
	errClose := errors.New("close failed")
	f := fault{write: errInjected, closeFile: errClose, remove: fs.ErrPermission}
	err := inject(t, p, f, Config{})
	for _, want := range []error{errInjected, errClose, fs.ErrPermission} {
		if !errors.Is(err, want) {
			t.Errorf("missing %v from %v", want, err)
		}
	}
	requireAbsent(t, p.dst)
	requireContent(t, p.src, original)
}

func TestDirectorySyncFailureLeavesPublishedResult(t *testing.T) {
	for _, want := range []error{errInjected, errors.ErrUnsupported} {
		p := pathsForTest(t)
		writeFile(t, p.dst, "existing")
		err := inject(t, p, fault{syncDir: want}, Config{Overwrite: true, Durable: true})
		var durability *DurabilityError
		if !errors.As(err, &durability) || !errors.Is(durability, want) {
			t.Fatalf("expected publication and wrapped directory sync error, got %v", err)
		}
		requireContent(t, p.dst, original)
		requireClean(t, p)
	}
}

func TestDirectoryCloseFailureReportsPublicationStatus(t *testing.T) {
	for _, tc := range []struct {
		name      string
		fault     fault
		durable   bool
		published bool
	}{
		{"before publish", fault{publish: fs.ErrPermission, closeDir: errInjected}, false, false},
		{"after publish", fault{closeDir: errInjected}, false, true},
		{"after failed sync", fault{syncDir: fs.ErrPermission, closeDir: errInjected}, true, true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p := pathsForTest(t)
			err := inject(t, p, tc.fault, Config{Durable: tc.durable})
			var afterPublish *DurabilityError
			if !errors.Is(err, errInjected) || errors.As(err, &afterPublish) != tc.published {
				t.Fatalf("directory close error, published = %t: %v", tc.published, err)
			}
			if want := tc.fault.publish; want != nil && !errors.Is(err, want) {
				t.Errorf("publication failure lost: %v", err)
			}
			if want := tc.fault.syncDir; want != nil && !errors.Is(err, want) {
				t.Errorf("directory sync failure lost: %v", err)
			}
			if tc.published {
				requireContent(t, p.dst, original)
			} else {
				requireAbsent(t, p.dst)
			}
			requireClean(t, p)
		})
	}
}

func requireUnsupportedPublish(t *testing.T, p paths, overwrite bool, err error) {
	t.Helper()
	var afterPublish *DurabilityError
	if !errors.Is(err, errors.ErrUnsupported) || errors.As(err, &afterPublish) {
		t.Fatalf("want unsupported durability before publication, got %v", err)
	}
	if overwrite {
		requireContent(t, p.dst, "existing")
	} else {
		requireAbsent(t, p.dst)
	}
}

func TestDurablePublication(t *testing.T) {
	for _, overwrite := range []bool{false, true} {
		p := pathsForTest(t)
		if overwrite {
			writeFile(t, p.dst, "existing")
		}
		err := EncryptWithConfig(callbacks{copyStream}, p.dst, p.src, nil, Config{Overwrite: overwrite, Durable: true})
		if volatileStorage(t, p.dst) {
			requireUnsupportedPublish(t, p, overwrite, err)
		} else {
			if err != nil {
				t.Fatal(err)
			}
			requireContent(t, p.dst, original)
		}
		requireClean(t, p)
	}
}
