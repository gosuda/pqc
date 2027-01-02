package main

import (
	"bytes"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/asn1"
	"encoding/hex"
	"encoding/pem"
	"fmt"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/ed448"
	"gosuda.org/pqc/curve/x448"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/sign/hybrid/mldsaed25519"
	"gosuda.org/pqc/sign/hybrid/mldsaed448"
	"gosuda.org/pqc/sign/mldsa"
	"gosuda.org/pqc/sign/slhdsa"
	"gosuda.org/pqc/x509key"
)

type (
	derPublic interface {
		comparable
		ExportRaw() ([]byte, error)
	}
	derPrivate[P derPublic] interface {
		comparable
		Destroy()
		PublicKey() P
	}
)

type (
	derPair    struct{ SPKI, PKCS8 []byte }
	rfcExample struct {
		RFC        int
		SPKI, Cert []byte
		Keys       [][]byte
		Invalid    [][]byte
	}
)

var msg = []byte("byte exchange\x00message\xff")

func (p *probe) derCorpus() {
	examples := readArchive[[]rfcExample](p, archive{
		"x509key/testdata/rfc_examples.json",
		"b85348f1911105b0739c2ce3f0b6ca4db7946f76a9ba4a15701bc643926348b1",
	})
	p.require(len(examples) == 7, "expected seven RFC key sets")
	for i, params := range [...]mldsa.Parameters{mldsa.MLDSA44(), mldsa.MLDSA65(), mldsa.MLDSA87()} {
		p.scope = "DER/" + params.String()
		checkMLDSA(p, params, examples[i])
	}
	for i, params := range [...]mlkem.Parameters{mlkem.MLKEM512(), mlkem.MLKEM768(), mlkem.MLKEM1024()} {
		p.scope = "DER/" + params.Name()
		checkMLKEM(p, params, examples[i+3])
	}
	p.scope = "DER/SLH-DSA-SHA2-128s"
	checkSLH(p, examples[6])
	p.checkCompositeDER()
	p.checkX448()
	p.checkEd448()
}

func (p *probe) checkCompositeDER() {
	ed25519Pair := readArchive[derPair](p, archive{
		"x509key/testdata/rfc10073_ed25519.json",
		"2dfb0fde5fc3d4f16ef221fd592386763603830f9224ca127cd48b4057e12cf8",
	})
	p.scope = "DER/MLDSA65-Ed25519"
	c25519 := x509key.MLDSA65Ed25519()
	pk25519 := checkSPKI(p, ed25519Pair.SPKI, c25519, mldsaed25519.ImportPublicKey)
	sk25519 := checkPKCS8(p, ed25519Pair, c25519, x509key.Canonical)
	defer sk25519.Destroy()
	checkComponents(p, rawPKCS8(p, ed25519Pair.PKCS8), sk25519.ExportComponentSeeds, mldsaed25519.ImportComponentSeeds)
	p.check(pk25519.Verify(msg, checked(sk25519.Sign(msg)).get(p)))

	ed448Pair := readArchive[derPair](p, archive{
		"x509key/testdata/rfc10073_ed448.json",
		"eaa233f8eca22af6535360def8dbc7f021be7b970f82eabd940f7858727e68c5",
	})
	p.scope = "DER/MLDSA87-Ed448"
	c448 := x509key.MLDSA87Ed448()
	pk448 := checkSPKI(p, ed448Pair.SPKI, c448, mldsaed448.ImportPublicKey)
	sk448 := checkPKCS8(p, ed448Pair, c448, x509key.Canonical)
	defer sk448.Destroy()
	checkComponents(p, rawPKCS8(p, ed448Pair.PKCS8), sk448.ExportComponentSeeds, mldsaed448.ImportComponentSeeds)
	p.check(pk448.Verify(msg, checked(sk448.Sign(msg)).get(p)))
}

func checkComponents[S interface {
	Destroy()
	ExportComponentSeeds() ([]byte, []byte, error)
}](p *probe, raw []byte, export func() ([]byte, []byte, error), importRaw func([]byte, []byte) (S, error)) {
	pq, classical, err := export()
	p.check(err)
	p.exact("composite raw seed", append(bytes.Clone(pq), classical...), raw)
	key := checked(importRaw(raw[:len(pq)], raw[len(pq):])).get(p)
	defer key.Destroy()
	gotPQ, gotClassical, err := key.ExportComponentSeeds()
	p.check(err)
	p.equal("imported ML-DSA seed", gotPQ, pq)
	p.equal("imported classical seed", gotClassical, classical)
}

func checkSPKI[P derPublic, S derPrivate[P]](p *probe, der []byte, c x509key.Codec[P, S], importRaw func([]byte) (P, error)) P {
	pk := checked(c.ParseSPKI(der)).get(p)
	p.exact("SPKI", checked(c.MarshalSPKI(pk)).get(p), der)
	var envelope struct {
		Algorithm pkix.AlgorithmIdentifier
		PublicKey asn1.BitString
	}
	p.asn1(der, &envelope)
	raw := envelope.PublicKey.Bytes
	p.exact("raw public key from SPKI", checked(pk.ExportRaw()).get(p), raw)
	source := bytes.Clone(raw)
	key := checked(importRaw(source)).get(p)
	clear(source)
	p.exact("SPKI from imported raw", checked(c.MarshalSPKI(key)).get(p), der)
	withExtraByte := make([]byte, len(raw)+1)
	copy(withExtraByte, raw)
	for _, invalid := range [][]byte{raw[:len(raw)-1], withExtraByte} {
		_, err := importRaw(invalid)
		p.require(err != nil, "raw public key accepted with length %d", len(invalid))
	}
	text := checked(c.MarshalPublicPEM(pk)).get(p)
	p.exact("public PEM", text, pem.EncodeToMemory(&pem.Block{Type: "PUBLIC KEY", Bytes: der}))
	pemKey := checked(c.ParsePublicPEM(crlf(text))).get(p)
	p.equal("CRLF PEM to SPKI", checked(c.MarshalSPKI(pemKey)).get(p), der)
	return key
}

func checkPKCS8[P derPublic, S derPrivate[P]](p *probe, pair derPair, c x509key.Codec[P, S], mat x509key.PrivateMaterial) S {
	sk := checked(c.ParsePKCS8(pair.PKCS8)).get(p)
	opts := x509key.PrivateOptions{Material: mat}
	p.exact("private key's SPKI", checked(c.MarshalSPKI(sk.PublicKey())).get(p), pair.SPKI)
	p.exact("PKCS#8 with original material", checked(c.MarshalPKCS8WithOptions(sk, opts)).get(p), pair.PKCS8)
	text := checked(c.MarshalPrivatePEMWithOptions(sk, opts)).get(p)
	p.exact("private PEM", text, pem.EncodeToMemory(&pem.Block{Type: "PRIVATE KEY", Bytes: pair.PKCS8}))
	crlfKey := checked(c.ParsePrivatePEM(crlf(text))).get(p)
	defer crlfKey.Destroy()
	p.equal("CRLF PEM to PKCS#8", checked(c.MarshalPKCS8WithOptions(crlfKey, opts)).get(p), pair.PKCS8)
	return sk
}

func crlf(b []byte) []byte { return bytes.ReplaceAll(b, []byte("\n"), []byte("\r\n")) }

func (p *probe) asn1(der []byte, out any) {
	left := checked(asn1.Unmarshal(der, out)).get(p)
	p.require(len(left) == 0, "trailing ASN.1 data")
}

func rawPKCS8(p *probe, der []byte) []byte {
	var envelope struct {
		Version   int
		Algorithm pkix.AlgorithmIdentifier
		Key       []byte
	}
	p.asn1(der, &envelope)
	return envelope.Key
}

func hexBytes(p *probe, text string) []byte { return checked(hex.DecodeString(text)).get(p) }

func checkSLH(p *probe, fixture rfcExample) {
	params := slhdsa.SLHDSASHA2_128s()
	c := x509key.SLHDSA(params)
	pk := checkSPKI(p, fixture.SPKI, c, params.ImportPublicKey)
	p.require(fixture.RFC == 9909 && len(fixture.Keys) == 1, "unexpected SLH-DSA vectors")
	pair := derPair{fixture.SPKI, fixture.Keys[0]}
	sk := checkPKCS8(p, pair, c, x509key.Canonical)
	defer sk.Destroy()
	checkRawPrivate(p, rawPKCS8(p, pair.PKCS8), sk, privateEncoding[*slhdsa.PrivateKey]{
		export: (*slhdsa.PrivateKey).ExportExpanded, importRaw: params.ImportExpandedKey,
	})
	cert := checked(x509.ParseCertificate(fixture.Cert)).get(p)
	p.equal("certificate SPKI", cert.RawSubjectPublicKeyInfo, fixture.SPKI)
	p.check(pk.Verify(cert.RawTBSCertificate, cert.Signature))
}

type privateEncoding[S any] struct {
	export    func(S) ([]byte, error)
	importRaw func([]byte) (S, error)
}

func checkRawPrivate[S interface{ Destroy() }](p *probe, raw []byte, original S, encoding privateEncoding[S]) {
	p.exact("private raw export", checked(encoding.export(original)).get(p), raw)
	source := bytes.Clone(raw)
	key := checked(encoding.importRaw(source)).get(p)
	defer key.Destroy()
	clear(source)
	p.exact("imported private raw export", checked(encoding.export(key)).get(p), raw)
	for _, invalid := range [][]byte{raw[:len(raw)-1], append(bytes.Clone(raw), 0)} {
		_, err := encoding.importRaw(invalid)
		p.require(err != nil, "raw private key accepted with length %d", len(invalid))
	}
}

func (p *probe) checkX448() {
	p.scope = "DER/X448 RFC 7748 6.2 and RFC 8410"
	seed := hexBytes(p, "9a8f4925d1519f5775cf46b04b5800d4ee9ee8bae8bc5565d498c28dd9c9baf574a9419744897391006382a6f127ab1d9ac2d8c0a598726b")
	pub := hexBytes(p, "9b08f7cc31b7e3e67d22d5aea121074a273bd2b83de09c63faa73d2c22c5d9bbc836647241d953d40c5b12da88120d53177f80e532c41fa0")
	peer := hexBytes(p, "3eb7a829b0cd20f5bcfc0b599b6feccf6da4627107bdb0d4f345b43027d8b972fc3e34fb4232a13ca706dcb57aec3dae07bdc1c67bf33609")
	want := hexBytes(p, "07fff4181ac6cc95ec1c16a94a0f74d12da232ce40a77552281d282bb60c0b56fd2464c335543936521c24403085d59a449a5037514a879d")
	pair := rfc8410(p, pub, seed, false)
	c := x509key.X448()
	checkSPKI(p, pair.SPKI, c, x448.ImportPublicKey)
	sk := checkPKCS8(p, pair, c, x509key.Canonical)
	defer sk.Destroy()
	checkRawPrivate(p, seed, sk, privateEncoding[*x448.PrivateKey]{
		export: (*x448.PrivateKey).ExportSeed, importRaw: x448.ImportSeed,
	})
	p.exact("X448 shared secret", checked(sk.ECDH(checked(x448.ImportPublicKey(peer)).get(p))).get(p), want)
	var zeros [x448.PublicKeySize]byte
	zeros[1], zeros[len(zeros)-2] = 0x81, 0xff
	pinnedRaw := checked(x448.ImportPublicKey(zeros[:])).get(p)
	p.exact("leading, interior and trailing zero octets", checked(pinnedRaw.ExportRaw()).get(p), zeros[:])
}

func (p *probe) checkEd448() {
	vectors := readArchive[[]struct{ Name, Pub, Seed, Msg, Sig string }](p, archive{
		"curve/ed448/testdata/rfc8032-ed448.json",
		"bed5d07135545ca0e996ab2e240d3df2961126447930ea6e22155f4d1b6c57cf",
	})
	p.scope = "DER/Ed448 RFC 8032 and RFC 8410"
	p.require(len(vectors) != 0, "missing Ed448 vectors")
	v := vectors[0]
	seed, pub := hexBytes(p, v.Seed), hexBytes(p, v.Pub)
	pair := rfc8410(p, pub, seed, true)
	c := x509key.Ed448()
	pk := checkSPKI(p, pair.SPKI, c, ed448.ImportPublicKey)
	sk := checkPKCS8(p, pair, c, x509key.Canonical)
	defer sk.Destroy()
	checkRawPrivate(p, seed, sk, privateEncoding[*ed448.PrivateKey]{
		export: (*ed448.PrivateKey).ExportSeed, importRaw: ed448.ImportSeed,
	})
	p.exact("RFC 8032 signature", checked(sk.Sign(hexBytes(p, v.Msg))).get(p), hexBytes(p, v.Sig))
	p.check(pk.Verify(hexBytes(p, v.Msg), hexBytes(p, v.Sig)))
}

func rfc8410(p *probe, pub, seed []byte, edwards bool) derPair {
	spki, pkcs8 := "3042300506032b656f033900", "3046020100300506032b656f043a0438"
	if edwards {
		spki, pkcs8 = "3043300506032b6571033a00", "3047020100300506032b6571043b0439"
	}
	return derPair{append(hexBytes(p, spki), pub...), append(hexBytes(p, pkcs8), seed...)}
}

func checkMLDSA(p *probe, params mldsa.Parameters, f rfcExample) {
	p.require(f.RFC == 9881, "expected RFC 9881 archive")
	c := x509key.MLDSA(params)
	pk := checkSPKI(p, f.SPKI, c, params.ImportPublicKey)
	checkPrivateChoices(p, f, c, rawPrivate[*mldsa.PrivateKey]{
		seed: params.ImportSeed, expanded: params.ImportExpandedKey,
		use: func(sk *mldsa.PrivateKey) { p.check(pk.Verify(msg, checked(sk.Sign(msg)).get(p))) },
	})
}

func checkMLKEM(p *probe, params mlkem.Parameters, f rfcExample) {
	p.require(f.RFC == 9935, "expected RFC 9935 archive")
	c := x509key.MLKEM(params)
	pk := checkSPKI(p, f.SPKI, c, params.ImportPublicKey)
	checkPrivateChoices(p, f, c, rawPrivate[*mlkem.PrivateKey]{
		seed: params.ImportSeed, expanded: params.ImportExpandedKey,
		use: func(sk *mlkem.PrivateKey) {
			secret, packet, err := pk.Encapsulate()
			p.check(err)
			p.equal("decapsulated shared secret", checked(sk.Decapsulate(packet)).get(p), secret)
		},
	})
}

type choicesPrivate[P derPublic] interface {
	derPrivate[P]
	ExportSeed() ([]byte, error)
	ExportExpanded() ([]byte, error)
}

type rawPrivate[S any] struct {
	seed, expanded func([]byte) (S, error)
	use            func(S)
}

func checkPrivateChoices[P derPublic, S choicesPrivate[P]](p *probe, f rfcExample, c x509key.Codec[P, S], raw rawPrivate[S]) {
	p.require(len(f.Keys) == 3, "expected seed, expanded, and both")
	for i, mat := range [...]x509key.PrivateMaterial{x509key.SeedOnly, x509key.ExpandedOnly, x509key.Both} {
		scope := p.scope
		p.scope = fmt.Sprintf("%s/material-%d", scope, mat)
		pair := derPair{f.SPKI, f.Keys[i]}
		sk := checkPKCS8(p, pair, c, mat)
		canonical := f.Keys[0]
		var rawDER asn1.RawValue
		p.asn1(rawPKCS8(p, pair.PKCS8), &rawDER)
		switch mat {
		case x509key.SeedOnly:
			checkRawPrivate(p, rawDER.Bytes, sk, privateEncoding[S]{S.ExportSeed, raw.seed})
		case x509key.ExpandedOnly:
			_, err := sk.ExportSeed()
			p.reject(err, pqc.ErrNoSeed)
			canonical = pair.PKCS8
			checkRawPrivate(p, rawDER.Bytes, sk, privateEncoding[S]{S.ExportExpanded, raw.expanded})
		case x509key.Both:
			// Canonicalization below must match the separate archived seed form.
		case x509key.Canonical:
			p.require(false, "canonical is not an archived CHOICE")
		}
		p.exact("canonical PKCS#8", checked(c.MarshalPKCS8(sk)).get(p), canonical)
		raw.use(sk)
		sk.Destroy()
		p.scope = scope
	}
	for _, invalid := range f.Invalid {
		_, err := c.ParsePKCS8(invalid)
		p.reject(err, pqc.ErrInvalidKey)
	}
}
