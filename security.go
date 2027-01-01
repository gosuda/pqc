package pqc

// Category represents a NIST post-quantum security category.
type Category uint8

// NIST PQC security category levels.
const (
	CategoryNone Category = 0 // Classical-only security
	Category1    Category = 1 // NIST PQ Category 1 (AES-128 / SHA-256)
	Category3    Category = 3 // NIST PQ Category 3 (AES-192 / SHA-384)
	Category5    Category = 5 // NIST PQ Category 5 (AES-256 / SHA-512)
)

// INDLevel describes the confidentiality and attack-model tier of a primitive or protocol.
type INDLevel uint8

// Confidentiality and attack-model tiers.
const (
	INDNone INDLevel = iota // No general IND claim (signatures, bare DH, deterministic encryption)
	INDCPA                  // Indistinguishability under chosen-plaintext attack
	INDCCA1                 // Non-adaptive chosen-ciphertext security
	INDCCA2                 // Adaptive chosen-ciphertext security (FO-KEM)
	INDCCA3                 // IND-CPA + INT-CTXT (AEAD, boxes, sessions, HPKE)
)

// RejectMode describes how a primitive reacts to invalid ciphertexts or inputs.
type RejectMode uint8

// Invalid-input rejection modes.
const (
	RejectNone     RejectMode = iota
	RejectExplicit            // Returns error on invalid input (DH, AEAD, box, session)
	RejectImplicit            // Returns deterministic pseudorandom secret on invalid ciphertext (FO-KEM)
	RejectMixed               // Explicit classical rejection combined with implicit PQ rejection
)

// Status indicates the standardization maturity of a primitive or protocol.
type Status uint8

// Standardization maturity levels.
const (
	StatusFinal        Status = iota // Finalized external standard (FIPS 203/204/205, RFC, ISO) or stable library profile
	StatusProvisional                // Selected upstream standard awaiting final wire freeze (HQC FIPS 207) or pre-1.0 protocol (Cascade v3)
	StatusExperimental               // Unselected candidate or non-CT draft (sign/exp/*)
)

// FIPSMode classifies FIPS 140-3 alignment for a primitive or suite.
type FIPSMode uint8

// FIPS 140-3 alignment tiers.
const (
	FIPSNone      FIPSMode = iota
	FIPSHybrid             // SP 800-56C / SP 800-227 hybrid combining FIPS PQ with non-FIPS classical/PAKE
	FIPSDelegated          // All-NIST algorithms delegated under GODEBUG=fips140=on
	FIPSOnly               // Strictly passes GODEBUG=fips140=only
)

// Assumption is a bitmask of hard mathematical assumptions underlying a scheme.
type Assumption uint16

// Cryptographic hardness assumption flags.
const (
	AssumptionECC                 Assumption = 1 << iota // Elliptic-curve discrete logarithm (Curve448, P-521)
	AssumptionStructuredLattice                          // Module-LWE / NTRU Prime (ML-KEM, ML-DSA, sntrup, FN-DSA)
	AssumptionUnstructuredLattice                        // Plain LWE (FrodoKEM)
	AssumptionCode                                       // Code-based (HQC, Classic McEliece)
	AssumptionHash                                       // Hash-based (SLH-DSA, LMS, XMSS)
	AssumptionSymmetric                                  // Symmetric cipher/hash (AES, AEGIS, ChaCha20, SHA-2/3, FAEST)
	AssumptionMultivariate                               // Multivariate quadratic (MAYO, UOV)
)

// Attr is a bitmask of orthogonal cryptographic and operational properties.
type Attr uint32

// Cryptographic and operational property flags.
const (
	AttrINTCTXT        Attr = 1 << iota // Ciphertext integrity
	AttrINDDollar                       // Ciphertexts and wire headers indistinguishable from uniform random bytes
	AttrCMT4                            // Per-message or per-record key and context commitment (CMT-4)
	AttrSessionCommit                   // Handshake-level key and context commitment (not per-record CMT-4)
	AttrMRAE                            // Nonce-misuse-resistant AEAD (AES-GCM-SIV)
	AttrDAE                             // Deterministic authenticated encryption (DeterministicKey)
	AttrOAE2                            // Online authenticated encryption for streams (order and truncation defense)
	AttrForwardSecrecy                  // Ephemeral erasure protects past traffic after static key compromise
	AttrPCS                             // Post-compromise security via interactive KEM ratcheting
	AttrPAKE                            // Balanced PAKE blocking offline dictionary attacks on low-entropy PSK (CPace)
	AttrEUFCMA                          // Existential unforgeability under chosen-message attack
	AttrSUFCMA                          // Strong existential unforgeability under chosen-message attack (always sets AttrEUFCMA too)
	AttrBUFF                            // Beyond-unforgeability features (exclusive ownership, message-bound, non-resignability)
	AttrDeniable                        // Deniable peer authentication (DH/KEM rather than third-party signatures)
	AttrKCIResistant                    // Key-compromise impersonation resistance
	AttrZeroDFR                         // Zero decryption failure rate (sntrup, Classic McEliece)
	AttrHonBindKCT                      // Honest-key binding of shared key to ciphertext (HON-BIND-K-CT)
	AttrHonBindKPK                      // Honest-key binding of shared key to public key (HON-BIND-K-PK)
	AttrMalBindKCT                      // Malicious-key binding of shared key to ciphertext (MAL-BIND-K-CT; always sets AttrHonBindKCT too)
	AttrStateful                        // Stateful one-time signature tree; leaf reuse breaks security (LMS, XMSS)
)

// Security describes the security level, attack model, FIPS alignment, and properties
// of a cryptographic primitive, suite, or active session.
type Security struct {
	Category      Category   // NIST PQC security category (0, 1, 3, 5)
	IND           INDLevel   // Confidentiality / attack-model tier
	Reject        RejectMode // Invalid-input rejection behavior
	ClassicalBits int        // Minimum classical bits across active stages (224 for Curve448, 256 for P-521/Cat 5)
	SymmetricBits int        // Symmetric cipher key bits (256; 0 for asymmetric-only primitives)
	CommitBits    int        // CMT-4 collision resistance bits (128 for 256-bit tags; 0 if non-committing)
	ConstantTime  bool       // Passes ctaudit BCE/objdump and Binsec/Rel CT verification
	FIPS          FIPSMode   // FIPS 140-3 alignment tier
	Status        Status     // Standardization maturity
	Assumptions   Assumption // Hard mathematical assumptions required
	Attrs         Attr       // Orthogonal cryptographic and operational properties
}

// Meets reports whether s achieves at least the given NIST PQC security category.
func (s Security) Meets(minCat Category) bool {
	return s.Category >= minCat
}

// Has reports whether s sets every attribute flag present in a.
func (s Security) Has(a Attr) bool {
	return s.Attrs&a == a
}

// IsFIPS reports whether s delegates all cryptographic operations to FIPS-approved algorithms.
func (s Security) IsFIPS() bool {
	return s.FIPS >= FIPSDelegated
}
