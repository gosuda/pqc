package authbox

import (
	"io"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/streamio"
)

// EncryptTo encrypts src for recip without closing either endpoint.
func (sk *SigningKey) EncryptTo(dst io.Writer, recip *RecipientPublicKey, src io.Reader, aad []byte) error {
	return sk.WithRecipient(recip).EncryptTo(dst, src, aad)
}

// DecryptTo verifies and decrypts src without closing either endpoint. On failure
// dst may contain an earlier authenticated prefix.
func (sk *RecipientPrivateKey) DecryptTo(dst io.Writer, sender *VerifyKey, src io.Reader, aad []byte) error {
	return sk.WithSender(sender).DecryptTo(dst, src, aad)
}

// DecryptAndCommit commits dst only after verifying the entire input.
func (sk *RecipientPrivateKey) DecryptAndCommit(dst pqc.CommitWriter, sender *VerifyKey, src io.Reader, aad []byte) error {
	return sk.WithSender(sender).DecryptAndCommit(dst, src, aad)
}

// Encryptor encrypts streams for a bound recipient. It borrows both keys.
type Encryptor struct {
	sender    *SigningKey // zeroize:borrowed
	recipient *RecipientPublicKey
}

// WithRecipient binds recip for stream encryption. Key state is checked at each use.
func (sk *SigningKey) WithRecipient(recip *RecipientPublicKey) Encryptor {
	return Encryptor{sender: sk, recipient: recip}
}

// EncryptTo encrypts src for the bound recipient without closing either endpoint.
func (e Encryptor) EncryptTo(dst io.Writer, src io.Reader, aad []byte) error {
	return e.EncryptToWithConfig(dst, src, aad, WriterConfig{})
}

// EncryptToWithConfig writes a Final frame only if copying src succeeds.
func (e Encryptor) EncryptToWithConfig(dst io.Writer, src io.Reader, aad []byte, cfg WriterConfig) error {
	if policy.IsNil(src) {
		return pqc.ErrInvalidInput
	}
	w, err := e.sender.NewWriterToWithConfig(dst, e.recipient, aad, cfg)
	return streamio.Encrypt(w, err, src)
}

// Decryptor verifies and decrypts streams from a bound sender. It borrows both keys.
type Decryptor struct {
	recipient *RecipientPrivateKey // zeroize:borrowed
	sender    *VerifyKey
}

// WithSender binds sender for stream decryption. Key state is checked at each use.
func (sk *RecipientPrivateKey) WithSender(sender *VerifyKey) Decryptor {
	return Decryptor{recipient: sk, sender: sender}
}

// DecryptTo decrypts src from the bound sender without closing either endpoint.
func (d Decryptor) DecryptTo(dst io.Writer, src io.Reader, aad []byte) error {
	return d.DecryptToWithConfig(dst, src, aad, ReaderConfig{})
}

// DecryptToWithConfig decrypts src and verifies the Final frame and input boundary.
func (d Decryptor) DecryptToWithConfig(dst io.Writer, src io.Reader, aad []byte, cfg ReaderConfig) error {
	if policy.IsNil(dst) {
		return pqc.ErrInvalidInput
	}
	r, err := d.recipient.NewReaderFromWithConfig(src, d.sender, aad, cfg)
	return streamio.Decrypt(dst, r, err)
}

// DecryptAndCommit commits dst only after verifying the entire input.
func (d Decryptor) DecryptAndCommit(dst pqc.CommitWriter, src io.Reader, aad []byte) error {
	return d.DecryptAndCommitWithConfig(dst, src, aad, ReaderConfig{})
}

// DecryptAndCommitWithConfig commits dst after verification and aborts it on failure.
func (d Decryptor) DecryptAndCommitWithConfig(dst pqc.CommitWriter, src io.Reader, aad []byte, cfg ReaderConfig) error {
	return streamio.Commit(dst, func() (io.ReadCloser, error) {
		return d.recipient.NewReaderFromWithConfig(src, d.sender, aad, cfg)
	})
}
