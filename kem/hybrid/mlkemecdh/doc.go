// Package mlkemecdh implements the draft-ietf-hpke-pq hybrid KEMs
// MLKEM768-P256 and MLKEM1024-P384 for HPKE interoperability.
//
// Security model: MLKEM768-P256 and MLKEM1024-P384 are key encapsulation mechanisms
// (IND-CCA2 / MAL-BIND-K-CT), not public-key encryption schemes. Encapsulate only
// encapsulates fresh internal uniform randomness and must never wrap arbitrary user
// bytes. Decapsulation uses mixed rejection (explicit rejection for invalid ECDH
// points and implicit rejection for ML-KEM); use sealbox, authbox, or hpke to
// encrypt arbitrary application data.
package mlkemecdh
