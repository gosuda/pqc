package x509key_test

import (
	"fmt"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/mldsa"
	"gosuda.org/pqc/x509key"
)

func ExampleMLDSA() {
	p := mldsa.MLDSA65()
	codec := x509key.MLDSA(p)

	// Test seed only. In an application, load the seed from private storage.
	seed := [mldsa.SeedSize]byte{19, 26, 11}
	sk, err := p.ImportSeed(seed[:])
	pqc.ClearBytes(seed[:])
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	der, err := codec.MarshalPKCS8(sk)
	if err != nil {
		panic(err)
	}
	received, err := codec.ParsePKCS8(der)
	pqc.ClearBytes(der)
	if err != nil {
		panic(err)
	}
	defer received.Destroy()

	message := []byte("release manifest")
	signature, err := received.Sign(message)
	if err != nil {
		panic(err)
	}
	fmt.Println(sk.PublicKey().Verify(message, signature) == nil)
	// Output: true
}

func ExampleCodec_publicPEM() {
	p := mldsa.MLDSA65()
	sk, err := mldsa.GenerateKey(p)
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	codec := x509key.MLDSA(p)
	text, err := codec.MarshalPublicPEM(sk.PublicKey())
	if err != nil {
		panic(err)
	}
	parsed, err := codec.ParsePublicPEM(text)
	if err != nil {
		panic(err)
	}
	fmt.Println(parsed.Equal(sk.PublicKey()))
	// Output: true
}
