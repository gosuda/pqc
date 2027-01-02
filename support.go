package pqc

// Operation identifies one use of a suite, a key or a context. Zero never grants access.
type Operation uint8

// Operations distinguish key representations from operations on an imported key.
const (
	OpUnknown Operation = iota
	OpGenerateKey
	OpImportPublicKey
	OpImportSeed
	OpImportExpandedKey
	OpImportRaw
	OpParseKey
	OpExportRaw
	OpExportSeed
	OpExportExpanded
	OpExportBinary
	OpMarshalBinary
	OpSign
	OpSignDeterministic
	OpSignDigest
	OpSignExternalMu
	OpVerify
	OpVerifyDigest
	OpVerifyExternalMu
	OpEncapsulate
	OpDecapsulate
	OpSeal
	OpOpen
	OpNewWriter
	OpNewReader
	OpHandshake
	OpExport
	OpECDH
	OpRekey
	OpGenerateRandom
	OpReseed
)

// Backend describes the implementation selected by an operation, not certification.
type Backend uint8

// BackendMixed denotes a combination of implementations in a single operation.
const (
	BackendUnknown Backend = iota
	BackendLocal
	BackendStandard
	BackendExternal
	BackendMixed
)

// OperationSupport describes current policy and key state. Allowed implies a nil
// Reason. The operation still checks the key when it runs.
type OperationSupport struct {
	Backend Backend
	Allowed bool
	Reason  error
}

// CommitWriter keeps its writes private until Commit succeeds. Abort discards them.
// Implementations must not publish data when Commit fails.
type CommitWriter interface {
	Write([]byte) (int, error)
	Commit() error
	Abort() error
}
