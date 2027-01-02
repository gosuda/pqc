// Package pqcfile runs Box stream operations on files without exposing partial
// results at the destination path.
//
// Publication requires a supported local filesystem on Linux or macOS (with
// cgo to check native access control lists). Unsupported platforms and
// filesystems return an error matching errors.ErrUnsupported. Durable
// publication is unavailable on tmpfs and overlayfs.
//
// Use a destination directory that untrusted users cannot modify. The package
// anchors publication to the opened directory, but it cannot protect that
// directory or the source path from being renamed or modified by other users.
// Callers using Overwrite must coordinate concurrent changes to the source and
// destination names. Default publication never clobbers a competing destination.
package pqcfile

import (
	"errors"
	"io"
	"io/fs"
	"os"
	"path/filepath"

	"gosuda.org/pqc/internal/policy"
)

// Encryptor writes a complete encrypted stream to dst from src. It borrows the
// streams and AAD for the duration of the call and must report write errors.
type Encryptor interface {
	EncryptTo(dst io.Writer, src io.Reader, aad []byte) error
}

// Decryptor writes plaintext to dst from src. It must authenticate through the
// final frame, check for trailing data, and report write errors before returning
// success. It borrows the streams and AAD for the duration of the call.
type Decryptor interface {
	DecryptTo(dst io.Writer, src io.Reader, aad []byte) error
}

// Config controls publication. The zero value publishes without replacing an
// existing destination and does not request a storage sync.
type Config struct {
	Overwrite bool // Allow atomic replacement of a destination distinct from the source.
	Durable   bool // Sync the output file before publication and its parent directory afterward.
}

// DurabilityError reports a directory sync or close failure after successful
// publication. The result was already visible and was not removed.
type DurabilityError struct {
	Err error // The underlying directory error.
}

// Error describes the directory failure after publication.
func (e *DurabilityError) Error() string {
	const msg = "pqcfile: result published but directory sync or close failed"
	if cause := e.Unwrap(); cause != nil {
		return msg + ": " + cause.Error()
	}
	return msg
}

// Unwrap returns the underlying directory error.
func (e *DurabilityError) Unwrap() error {
	if e == nil {
		return nil
	}
	return e.Err
}

// Encrypt encrypts srcPath to a new dstPath. An existing destination is not replaced.
func Encrypt(enc Encryptor, dstPath, srcPath string, aad []byte) error {
	return EncryptWithConfig(enc, dstPath, srcPath, aad, Config{})
}

// EncryptWithConfig encrypts srcPath and atomically publishes the result at dstPath.
// The caller retains ownership of enc. The AAD is passed through unchanged.
//
//nolint:complexity // Keep the destination and source paths, AAD and config explicit.
func EncryptWithConfig(enc Encryptor, dstPath, srcPath string, aad []byte, cfg Config) error {
	if policy.IsNil(enc) {
		return &fs.PathError{Op: "encrypt with nil handler", Path: dstPath, Err: fs.ErrInvalid}
	}
	return transform(paths{dst: dstPath, src: srcPath}, cfg, aad, streamHandler{enc: enc})
}

// Decrypt decrypts srcPath to a new dstPath. An existing destination is not replaced.
func Decrypt(dec Decryptor, dstPath, srcPath string, aad []byte) error {
	return DecryptWithConfig(dec, dstPath, srcPath, aad, Config{})
}

// DecryptWithConfig decrypts and verifies srcPath before atomically publishing
// the result at dstPath. The caller retains ownership of dec. The AAD is unchanged.
//
//nolint:complexity // Keep the destination and source paths, AAD and config explicit.
func DecryptWithConfig(dec Decryptor, dstPath, srcPath string, aad []byte, cfg Config) error {
	if policy.IsNil(dec) {
		return &fs.PathError{Op: "decrypt with nil handler", Path: dstPath, Err: fs.ErrInvalid}
	}
	return transform(paths{dst: dstPath, src: srcPath}, cfg, aad, streamHandler{dec: dec})
}

type paths struct{ dst, src string }

type streamHandler struct {
	enc Encryptor
	dec Decryptor
}

func (h streamHandler) run(w io.Writer, r io.Reader, aad []byte) error {
	if enc := h.enc; enc != nil {
		return enc.EncryptTo(w, r, aad)
	}
	if dec := h.dec; dec != nil {
		return dec.DecryptTo(w, r, aad)
	}
	return fs.ErrInvalid
}

type stagedFile interface {
	io.Writer
	Sync() error
	Close() error
}

type destination interface {
	check(src *os.File, overwrite bool) error
	create() (name string, file stagedFile, err error)
	publish(name string, overwrite bool) error
	remove(name string) error
	sync() error
}

type openDirectory interface {
	destination
	io.Closer
}

func transform(p paths, cfg Config, aad []byte, h streamHandler) error {
	parent, name := filepath.Split(p.dst)
	if name == "" || name == "." || name == ".." {
		return &fs.PathError{Op: "publish", Path: p.dst, Err: fs.ErrInvalid}
	}
	if parent == "" {
		parent = "."
	}
	dir, err := openDestination(parent, name, cfg.Durable)
	if err != nil {
		return err
	}
	return (operation{dir: dir, cfg: cfg, aad: aad, handler: h}).execute(p.src)
}

type operation struct {
	dir     openDirectory
	cfg     Config
	aad     []byte
	handler streamHandler
}

func (op operation) execute(srcPath string) (err error) {
	var published bool
	defer func() {
		combine(&err, op.dir.Close())
		if published && err != nil {
			err = &DurabilityError{Err: err}
		}
	}()
	var name string
	defer func() {
		if name != "" {
			combine(&err, op.dir.remove(name))
		}
	}()
	if err := op.prepare(srcPath, &name); err != nil {
		return err
	}
	if err := op.dir.publish(name, op.cfg.Overwrite); err != nil {
		return err
	}
	name = ""
	published = true
	if op.cfg.Durable {
		return op.dir.sync()
	}
	return nil
}

func (op operation) prepare(srcPath string, name *string) (err error) {
	src, err := openSource(srcPath)
	if err != nil {
		return err
	}
	defer func() { combine(&err, src.Close()) }()
	if err := op.dir.check(src, op.cfg.Overwrite); err != nil {
		return err
	}
	if err := op.stageFile(src, name); err != nil {
		return err
	}
	if op.cfg.Overwrite {
		return op.dir.check(src, true)
	}
	return nil
}

func (op operation) stageFile(src io.Reader, name *string) (err error) {
	stage, file, err := op.dir.create()
	if err != nil {
		return err
	}
	*name = stage
	defer func() { combine(&err, file.Close()) }()
	// Hide the owned handles. The handler can read and write but cannot close,
	// sync, truncate, or rename either file via their concrete types.
	if err := op.handler.run(struct{ io.Writer }{file}, struct{ io.Reader }{src}, op.aad); err != nil {
		return err
	}
	if op.cfg.Durable {
		return file.Sync()
	}
	return nil
}

func combine(primary *error, cleanup error) {
	if cleanup == nil {
		return
	}
	if *primary == nil {
		*primary = cleanup
		return
	}
	*primary = errors.Join(*primary, cleanup)
}
