// Package x509key encodes and parses canonical DER and PEM keys. Select a
// codec for the expected algorithm and parameters before parsing a key.
package x509key

import (
	"encoding/asn1"
	"slices"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/sign/mldsa"
	"gosuda.org/pqc/sign/slhdsa"
)

// Standard NIST CSOR (FIPS 203/204/205), RFC 8410 (X448/Ed448), and IETF LAMPS RFC 10073 Object Identifiers.

// OIDX448 returns the RFC 8410 OID for id-X448 (1.3.101.111).
func OIDX448() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{1, 3, 101, 111}
}

// OIDEd448 returns the RFC 8410 OID for id-Ed448 (1.3.101.113).
func OIDEd448() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{1, 3, 101, 113}
}

// OIDMLKEM512 returns the NIST CSOR OID for ML-KEM-512 (2.16.840.1.101.3.4.4.1).
func OIDMLKEM512() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 4, 1}
}

// OIDMLKEM768 returns the NIST CSOR OID for ML-KEM-768 (2.16.840.1.101.3.4.4.2).
func OIDMLKEM768() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 4, 2}
}

// OIDMLKEM1024 returns the NIST CSOR OID for ML-KEM-1024 (2.16.840.1.101.3.4.4.3).
func OIDMLKEM1024() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 4, 3}
}

// OIDMLDSA44 returns the NIST CSOR OID for ML-DSA-44 (2.16.840.1.101.3.4.3.17).
func OIDMLDSA44() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 17}
}

// OIDMLDSA65 returns the NIST CSOR OID for ML-DSA-65 (2.16.840.1.101.3.4.3.18).
func OIDMLDSA65() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 18}
}

// OIDMLDSA87 returns the NIST CSOR OID for ML-DSA-87 (2.16.840.1.101.3.4.3.19).
func OIDMLDSA87() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 19}
}

// OIDSLHDSASHA2128s returns the NIST CSOR OID for SLH-DSA-SHA2-128s.
func OIDSLHDSASHA2128s() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 20}
}

// OIDSLHDSASHA2128f returns the NIST CSOR OID for SLH-DSA-SHA2-128f.
func OIDSLHDSASHA2128f() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 21}
}

// OIDSLHDSASHA2192s returns the NIST CSOR OID for SLH-DSA-SHA2-192s.
func OIDSLHDSASHA2192s() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 22}
}

// OIDSLHDSASHA2192f returns the NIST CSOR OID for SLH-DSA-SHA2-192f.
func OIDSLHDSASHA2192f() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 23}
}

// OIDSLHDSASHA2256s returns the NIST CSOR OID for SLH-DSA-SHA2-256s.
func OIDSLHDSASHA2256s() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 24}
}

// OIDSLHDSASHA2256f returns the NIST CSOR OID for SLH-DSA-SHA2-256f.
func OIDSLHDSASHA2256f() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 25}
}

// OIDSLHDSASHAKE128s returns the NIST CSOR OID for SLH-DSA-SHAKE-128s.
func OIDSLHDSASHAKE128s() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 26}
}

// OIDSLHDSASHAKE128f returns the NIST CSOR OID for SLH-DSA-SHAKE-128f.
func OIDSLHDSASHAKE128f() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 27}
}

// OIDSLHDSASHAKE192s returns the NIST CSOR OID for SLH-DSA-SHAKE-192s.
func OIDSLHDSASHAKE192s() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 28}
}

// OIDSLHDSASHAKE192f returns the NIST CSOR OID for SLH-DSA-SHAKE-192f.
func OIDSLHDSASHAKE192f() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 29}
}

// OIDSLHDSASHAKE256s returns the NIST CSOR OID for SLH-DSA-SHAKE-256s.
func OIDSLHDSASHAKE256s() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 30}
}

// OIDSLHDSASHAKE256f returns the NIST CSOR OID for SLH-DSA-SHAKE-256f.
func OIDSLHDSASHAKE256f() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 31}
}

// OIDMLDSA65Ed25519 returns the IANA RFC 10073 OID for id-MLDSA65-Ed25519-SHA512 (1.3.6.1.5.5.7.6.48).
func OIDMLDSA65Ed25519() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{1, 3, 6, 1, 5, 5, 7, 6, 48}
}

// OIDMLDSA87Ed448 returns the IANA RFC 10073 OID for id-MLDSA87-Ed448-SHAKE256 (1.3.6.1.5.5.7.6.51).
func OIDMLDSA87Ed448() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{1, 3, 6, 1, 5, 5, 7, 6, 51}
}

// AlgorithmName returns the parameter set or fixed algorithm name for an OID.
// Pure and pre-hashed SLH-DSA share the parameter set name.
func AlgorithmName(oid asn1.ObjectIdentifier) (string, bool) {
	format, err := formatFromOID(oid)
	return format.Algorithm, err == nil
}

func mlkemOID(p mlkem.Parameters) (asn1.ObjectIdentifier, bool) {
	switch p {
	case mlkem.MLKEM512():
		return OIDMLKEM512(), true
	case mlkem.MLKEM768():
		return OIDMLKEM768(), true
	case mlkem.MLKEM1024():
		return OIDMLKEM1024(), true
	default:
		return nil, false
	}
}

func mlkemParamsFromOID(oid asn1.ObjectIdentifier) (mlkem.Parameters, bool) {
	switch {
	case oid.Equal(OIDMLKEM512()):
		return mlkem.MLKEM512(), true
	case oid.Equal(OIDMLKEM768()):
		return mlkem.MLKEM768(), true
	case oid.Equal(OIDMLKEM1024()):
		return mlkem.MLKEM1024(), true
	default:
		return mlkem.Parameters{}, false
	}
}

func mldsaOID(p mldsa.Parameters) (asn1.ObjectIdentifier, bool) {
	switch p {
	case mldsa.MLDSA44():
		return OIDMLDSA44(), true
	case mldsa.MLDSA65():
		return OIDMLDSA65(), true
	case mldsa.MLDSA87():
		return OIDMLDSA87(), true
	default:
		return nil, false
	}
}

func mldsaParamsFromOID(oid asn1.ObjectIdentifier) (mldsa.Parameters, bool) {
	switch {
	case oid.Equal(OIDMLDSA44()):
		return mldsa.MLDSA44(), true
	case oid.Equal(OIDMLDSA65()):
		return mldsa.MLDSA65(), true
	case oid.Equal(OIDMLDSA87()):
		return mldsa.MLDSA87(), true
	default:
		return mldsa.Parameters{}, false
	}
}

type slhOIDEntry struct {
	params  slhdsa.Parameters
	preHash pqc.PreHash
}

// Order is the shared parameter order of the RFC 9909 pure and pre-hash OIDs.
var slhOIDTable = [...]slhOIDEntry{
	{slhdsa.SLHDSASHA2_128s(), pqc.PreHashSHA256},
	{slhdsa.SLHDSASHA2_128f(), pqc.PreHashSHA256},
	{slhdsa.SLHDSASHA2_192s(), pqc.PreHashSHA512},
	{slhdsa.SLHDSASHA2_192f(), pqc.PreHashSHA512},
	{slhdsa.SLHDSASHA2_256s(), pqc.PreHashSHA512},
	{slhdsa.SLHDSASHA2_256f(), pqc.PreHashSHA512},
	{slhdsa.SLHDSASHAKE_128s(), pqc.PreHashSHAKE128},
	{slhdsa.SLHDSASHAKE_128f(), pqc.PreHashSHAKE128},
	{slhdsa.SLHDSASHAKE_192s(), pqc.PreHashSHAKE256},
	{slhdsa.SLHDSASHAKE_192f(), pqc.PreHashSHAKE256},
	{slhdsa.SLHDSASHAKE_256s(), pqc.PreHashSHAKE256},
	{slhdsa.SLHDSASHAKE_256f(), pqc.PreHashSHAKE256},
}

const (
	slhPureOID    = 20
	slhPreHashOID = 35
)

func slhdsaOID(p slhdsa.Parameters) asn1.ObjectIdentifier {
	ph, _ := p.SignatureMode()
	for i, entry := range slhOIDTable {
		bound, err := entry.params.WithPreHash(ph)
		if err != nil || (p != entry.params && p != bound) {
			continue
		}
		if ph == pqc.PreHashNone {
			return slhOID(slhPureOID + i)
		}
		if ph == entry.preHash {
			return slhOID(slhPreHashOID + i)
		}
	}
	return nil
}

func slhOID(id int) asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, id}
}

func slhdsaParamsFromOID(oid asn1.ObjectIdentifier) (slhdsa.Parameters, bool) {
	if len(oid) != 9 || !slices.Equal(oid[:8], []int{2, 16, 840, 1, 101, 3, 4, 3}) {
		return slhdsa.Parameters{}, false
	}
	id := oid[8]
	switch {
	case id >= slhPureOID && id < slhPureOID+len(slhOIDTable):
		p, err := slhOIDTable[id-slhPureOID].params.WithPreHash(pqc.PreHashNone)
		return p, err == nil
	case id >= slhPreHashOID && id < slhPreHashOID+len(slhOIDTable):
		entry := slhOIDTable[id-slhPreHashOID]
		p, err := entry.params.WithPreHash(entry.preHash)
		return p, err == nil
	default:
		return slhdsa.Parameters{}, false
	}
}
