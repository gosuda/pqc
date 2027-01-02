package sealbox

import (
	"io"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/streamio"
)

// EncryptTo encrypts src into dst without closing either endpoint.
func (pk *PublicKey) EncryptTo(dst io.Writer, src io.Reader, aad []byte) error {
	return pk.EncryptToWithConfig(dst, src, aad, WriterConfig{})
}

// EncryptToWithConfig writes a Final frame only if copying src succeeds.
func (pk *PublicKey) EncryptToWithConfig(dst io.Writer, src io.Reader, aad []byte, cfg WriterConfig) error {
	if policy.IsNil(src) {
		return pqc.ErrInvalidInput
	}
	w, err := pk.NewWriterWithConfig(dst, aad, cfg)
	return streamio.Encrypt(w, err, src)
}

// DecryptTo decrypts src into dst without closing either endpoint. On failure,
// dst may contain an authenticated prefix.
func (sk *PrivateKey) DecryptTo(dst io.Writer, src io.Reader, aad []byte) error {
	return sk.DecryptToWithConfig(dst, src, aad, ReaderConfig{})
}

// DecryptToWithConfig decrypts src and verifies the Final frame and input boundary.
func (sk *PrivateKey) DecryptToWithConfig(dst io.Writer, src io.Reader, aad []byte, cfg ReaderConfig) error {
	if policy.IsNil(dst) {
		return pqc.ErrInvalidInput
	}
	r, err := sk.NewReaderWithConfig(src, aad, cfg)
	return streamio.Decrypt(dst, r, err)
}

// DecryptAndCommit commits dst only after verifying the entire input.
func (sk *PrivateKey) DecryptAndCommit(dst pqc.CommitWriter, src io.Reader, aad []byte) error {
	return sk.DecryptAndCommitWithConfig(dst, src, aad, ReaderConfig{})
}

// DecryptAndCommitWithConfig aborts dst on any verification, write, or commit failure.
func (sk *PrivateKey) DecryptAndCommitWithConfig(dst pqc.CommitWriter, src io.Reader, aad []byte, cfg ReaderConfig) error {
	return streamio.Commit(dst, func() (io.ReadCloser, error) {
		return sk.NewReaderWithConfig(src, aad, cfg)
	})
}

// EncryptToWithPSK encrypts src into a PSK-authenticated stream at dst.
func (pk *PublicKey) EncryptToWithPSK(dst io.Writer, psk *PSK, src io.Reader, aad []byte) error {
	return pk.WithPSK(psk).EncryptTo(dst, src, aad)
}

// DecryptToWithPSK decrypts a PSK-authenticated stream without closing either endpoint.
func (sk *PrivateKey) DecryptToWithPSK(dst io.Writer, psk *PSK, src io.Reader, aad []byte) error {
	return sk.WithPSK(psk).DecryptTo(dst, src, aad)
}

// DecryptAndCommitWithPSK commits dst only after verifying the entire PSK-authenticated input.
func (sk *PrivateKey) DecryptAndCommitWithPSK(dst pqc.CommitWriter, psk *PSK, src io.Reader, aad []byte) error {
	return sk.WithPSK(psk).DecryptAndCommit(dst, src, aad)
}

// PSKEncryptor binds a public key and a PSK for stream and file encryption.
// It borrows both keys; it neither copies nor destroys them.
type PSKEncryptor struct {
	key *PublicKey
	psk *PSK
}

// WithPSK binds psk for stream encryption. Key state is checked at each use.
func (pk *PublicKey) WithPSK(psk *PSK) PSKEncryptor {
	return PSKEncryptor{pk, psk}
}

// EncryptTo encrypts src with the bound keys without closing either endpoint.
func (e PSKEncryptor) EncryptTo(dst io.Writer, src io.Reader, aad []byte) error {
	return e.EncryptToWithConfig(dst, src, aad, WriterConfig{})
}

// EncryptToWithConfig starts a PSK stream with the configured chunk size.
func (e PSKEncryptor) EncryptToWithConfig(dst io.Writer, src io.Reader, aad []byte, cfg WriterConfig) error {
	if policy.IsNil(src) {
		return pqc.ErrInvalidInput
	}
	w, err := e.key.NewWriterWithPSKWithConfig(dst, e.psk, aad, cfg)
	return streamio.Encrypt(w, err, src)
}

// PSKDecryptor binds a private key and a PSK for stream and file decryption.
// It borrows both keys; it neither copies nor destroys them.
type PSKDecryptor struct {
	key *PrivateKey
	psk *PSK
}

// WithPSK binds psk for stream decryption. Key state is checked at each use.
func (sk *PrivateKey) WithPSK(psk *PSK) PSKDecryptor {
	return PSKDecryptor{sk, psk}
}

// DecryptTo decrypts and verifies src with the bound keys without closing either endpoint.
func (d PSKDecryptor) DecryptTo(dst io.Writer, src io.Reader, aad []byte) error {
	return d.DecryptToWithConfig(dst, src, aad, ReaderConfig{})
}

// DecryptToWithConfig decrypts a PSK stream with the configured chunk size limit.
func (d PSKDecryptor) DecryptToWithConfig(dst io.Writer, src io.Reader, aad []byte, cfg ReaderConfig) error {
	if policy.IsNil(dst) {
		return pqc.ErrInvalidInput
	}
	r, err := d.key.NewReaderWithPSKWithConfig(src, d.psk, aad, cfg)
	return streamio.Decrypt(dst, r, err)
}

// DecryptAndCommit commits dst only after verifying the entire input with the bound keys.
func (d PSKDecryptor) DecryptAndCommit(dst pqc.CommitWriter, src io.Reader, aad []byte) error {
	return d.DecryptAndCommitWithConfig(dst, src, aad, ReaderConfig{})
}

// DecryptAndCommitWithConfig verifies the PSK stream with the configured chunk size limit.
func (d PSKDecryptor) DecryptAndCommitWithConfig(dst pqc.CommitWriter, src io.Reader, aad []byte, cfg ReaderConfig) error {
	return streamio.Commit(dst, func() (io.ReadCloser, error) {
		return d.key.NewReaderWithPSKWithConfig(src, d.psk, aad, cfg)
	})
}
