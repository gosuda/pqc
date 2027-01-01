package x509key_test

import (
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/x509key"
)

func BenchmarkMLKEMCodec(b *testing.B) {
	p := mlkem.MLKEM768()
	codec := x509key.MLKEM(p)
	sk, err := mlkem.GenerateKey(p)
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	for _, tc := range []struct {
		name string
		kind x509key.PrivateMaterial
	}{
		{"SeedOnly", x509key.SeedOnly}, {"ExpandedOnly", x509key.ExpandedOnly}, {"Both", x509key.Both},
	} {
		if tc.kind != x509key.SeedOnly && !sk.Support(pqc.OpExportExpanded).Allowed {
			continue
		}
		b.Run(tc.name, func(b *testing.B) { benchCodecMaterial(b, codec, sk, tc.kind) })
	}
	if sk.Support(pqc.OpExportExpanded).Allowed {
		b.Run("RawExpandedPairCheck", func(b *testing.B) {
			expanded, err := sk.ExportExpanded()
			if err != nil {
				b.Fatal(err)
			}
			defer pqc.ClearBytes(expanded)
			benchParseKey(b, expanded, p.ImportExpandedKey)
		})
	}
}

func benchCodecMaterial(b *testing.B, c x509key.Codec[*mlkem.PublicKey, *mlkem.PrivateKey], sk *mlkem.PrivateKey, kind x509key.PrivateMaterial) {
	b.Helper()
	opts := x509key.PrivateOptions{Material: kind}
	der, err := c.MarshalPKCS8WithOptions(sk, opts)
	if err != nil {
		b.Fatal(err)
	}
	defer pqc.ClearBytes(der)
	text, err := c.MarshalPrivatePEMWithOptions(sk, opts)
	if err != nil {
		b.Fatal(err)
	}
	defer pqc.ClearBytes(text)
	b.Run("Inspect", func(b *testing.B) {
		for b.Loop() {
			if _, err := x509key.InspectPKCS8(der); err != nil {
				b.Fatal(err)
			}
		}
	})
	b.Run("ParseDER", func(b *testing.B) { benchParseKey(b, der, c.ParsePKCS8) })
	b.Run("ParsePEM", func(b *testing.B) { benchParseKey(b, text, c.ParsePrivatePEM) })
	b.Run("MarshalDER", func(b *testing.B) {
		for b.Loop() {
			raw, err := c.MarshalPKCS8WithOptions(sk, opts)
			if err != nil {
				b.Fatal(err)
			}
			pqc.ClearBytes(raw)
		}
	})
	b.Run("MarshalPEM", func(b *testing.B) {
		for b.Loop() {
			raw, err := c.MarshalPrivatePEMWithOptions(sk, opts)
			if err != nil {
				b.Fatal(err)
			}
			pqc.ClearBytes(raw)
		}
	})
}

func benchParseKey(b *testing.B, data []byte, parse func([]byte) (*mlkem.PrivateKey, error)) {
	b.Helper()
	for b.Loop() {
		sk, err := parse(data)
		if err != nil {
			b.Fatal(err)
		}
		sk.Destroy()
	}
}
