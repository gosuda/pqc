package pqc

import "errors"

// Sentinel errors shared across gosuda.org/pqc modules.
var (
	ErrInvalidKey             = errors.New("pqc: invalid key")
	ErrKeyDestroyed           = errors.New("pqc: key destroyed")
	ErrOpenFailed             = errors.New("pqc: authentication or decryption failed")
	ErrTruncatedStream        = errors.New("pqc: truncated stream")
	ErrInvalidCiphertext      = errors.New("pqc: invalid ciphertext")
	ErrInvalidSignature       = errors.New("pqc: invalid signature")
	ErrInvalidInput           = errors.New("pqc: invalid input")
	ErrContextTooLong         = errors.New("pqc: context string exceeds 255 bytes")
	ErrStateExhausted         = errors.New("pqc: stateful signature keys exhausted")
	ErrStateExists            = errors.New("pqc: stateful signature state already exists")
	ErrStateNotFound          = errors.New("pqc: stateful signature state not found")
	ErrSuiteMismatch          = errors.New("pqc: suite mismatch")
	ErrUnsupportedSuite       = errors.New("pqc: unsupported suite")
	ErrShortBuffer            = errors.New("pqc: destination buffer length mismatch")
	ErrUnsupportedHash        = errors.New("pqc: unsupported hash algorithm")
	ErrMessageTooLarge        = errors.New("pqc: message exceeds maximum size")
	ErrTrailingData           = errors.New("pqc: unexpected trailing data")
	ErrNoSeed                 = errors.New("pqc: private key was imported without compact seed")
	ErrUnsupportedKeyFormat   = errors.New("pqc: unsupported key format")
	ErrKeyNotExportable       = errors.New("pqc: key material is not exportable")
	ErrPolicyViolation        = errors.New("pqc: operation forbidden by execution policy")
	ErrRandomSourceNotAllowed = errors.New("pqc: random source not allowed")
	ErrEntropyUnavailable     = errors.New("pqc: entropy unavailable")
	ErrStreamIncomplete       = errors.New("pqc: stream verification incomplete")
	ErrClosed                 = errors.New("pqc: stream closed")
)
