// Package cascade implements CascadePQS v2, an interactive post-quantum hybrid
// authenticated key exchange and transport protocol with Sans-I/O byte-slice APIs.
//
// CascadePQS v2 supports two handshake patterns over HKDF-SHA-512 and SHA-512:
//   - PatternXX (2-RTT, 4 flights): mutual static authentication when the
//     responder's static key is unknown in advance, with Block3A authentication
//     gating static PQ decapsulation.
//   - PatternIK (1-RTT, 2 flights): single-round-trip handshake and XX session
//     resumption when the responder's static key is known.
//
// All suites pair a classical stage (CPace-decaf448 or FIPS P-521) with one or
// two post-quantum KEM stages (such as ML-KEM-1024), deferring PSK verification
// until Flight 2 after PQ shared secrets enter the chaining key. Transport
// sessions enforce an irreversible mode lock between datagram mode (9-byte
// headers, optional QUIC-style CTR header masking, automatic 2^18-packet segment
// ratcheting, and bilateral PQ KEM ratcheting for post-compromise security) and
// OAE2 stream mode (4-byte length-prefixed frames with in-band FrameRekey).
//
// This baseline package imports only baseline primitives (CPace-decaf448,
// ML-KEM-1024, AEGIS-256-CMT, and Go stdlib P-521/AES-256-GCM/HKDF-SHA-512)
// so binaries using Default() or FIPS() never link heavy conservative KEMs.
package cascade
