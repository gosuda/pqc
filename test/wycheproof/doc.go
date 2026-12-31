// Package wycheproof checks gosuda.org/pqc against the C2SP Wycheproof
// vectors embedded in the version pinned by this module. Run
// ./scripts/test_wycheproof.sh from the repository root. It sets GOWORK=off
// so the vector dependency stays out of the production workspace.
//
// The AES-GCM-SIV tests select only 256-bit keys. For AEGIS-256 vectors
// with 128-bit tags, the tests XOR the halves of the 256-bit tag as specified
// in RFC 10032, section 4.5. Swapping the halves or flipping the same bits
// in both leaves that comparison unchanged. The RFC tests in aead/aegis256
// check all 256 bits directly.
package wycheproof
