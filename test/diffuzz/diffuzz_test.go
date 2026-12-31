//go:build pqckat

package diffuzz_test

import (
	"bytes"
	"crypto/fips140"
	"crypto/hpke"
	stdmlkem "crypto/mlkem"
	"crypto/mlkem/mlkemtest"
	"crypto/sha3"
	"crypto/subtle"
	"encoding/binary"
	"errors"
	"math"
	"os"
	"strconv"
	"testing"
	"time"

	"gosuda.org/pqc"
	"gosuda.org/pqc/aead/aegis256"
	"gosuda.org/pqc/internal/kemtest"
	"gosuda.org/pqc/kem/hybrid/mlkemecdh"
	"gosuda.org/pqc/kem/hybrid/xwing"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/sign/mldsa"
	"gosuda.org/pqc/sign/slhdsa"
)

type hpkeExportReq struct {
	kemID        uint16
	sharedSecret []byte
	info         []byte
	exporterCtx  string
	length       uint16
}

func hpkeSHAKE256Export(req hpkeExportReq) []byte {
	var sid [10]byte
	copy(sid[:4], "HPKE")
	binary.BigEndian.PutUint16(sid[4:6], req.kemID)
	binary.BigEndian.PutUint16(sid[6:8], 0x0011)
	binary.BigEndian.PutUint16(sid[8:10], 0xFFFF)

	labeledDerive := func(ikm []byte, label string, ctx []byte, outLen uint16) []byte {
		h := sha3.NewSHAKE256()
		_, _ = h.Write(ikm)
		_, _ = h.Write([]byte("HPKE-v1"))
		_, _ = h.Write(sid[:])
		var lBuf [2]byte
		binary.BigEndian.PutUint16(lBuf[:], uint16(len(label)))
		_, _ = h.Write(lBuf[:])
		_, _ = h.Write([]byte(label))
		binary.BigEndian.PutUint16(lBuf[:], outLen)
		_, _ = h.Write(lBuf[:])
		_, _ = h.Write(ctx)
		out := make([]byte, outLen)
		_, _ = h.Read(out)
		return out
	}
	secrets := make([]byte, 0, 4+len(req.sharedSecret))
	secrets = binary.BigEndian.AppendUint16(secrets, 0)
	secrets = binary.BigEndian.AppendUint16(secrets, uint16(len(req.sharedSecret)))
	secrets = append(secrets, req.sharedSecret...)

	ksCtx := make([]byte, 0, 5+len(req.info))
	ksCtx = append(ksCtx, 0)
	ksCtx = binary.BigEndian.AppendUint16(ksCtx, 0)
	ksCtx = binary.BigEndian.AppendUint16(ksCtx, uint16(len(req.info)))
	ksCtx = append(ksCtx, req.info...)

	expSecret := labeledDerive(secrets, "secret", ksCtx, 64)
	return labeledDerive(expSecret, "sec", []byte(req.exporterCtx), req.length)
}

func TestDiffMLKEMStdlib10000Rounds(t *testing.T) {
	rounds := 10000
	if testing.Short() {
		rounds = 1000
	}
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte("gosuda.pqc.diffuzz.mlkem.v1"))
	var seed [mlkem.SeedSize]byte
	var encSeed [mlkem.EncapsulationSeedSize]byte
	for i := range rounds {
		_, _ = xof.Read(seed[:])
		_, _ = xof.Read(encSeed[:])
		checkMLKEM768DiffRound(t, i, seed[:], encSeed[:])
		checkMLKEM1024DiffRound(t, i, seed[:], encSeed[:])
	}
}

func checkMLKEM768DiffRound(t *testing.T, round int, seed, encSeed []byte) {
	t.Helper()
	stdDK, err := stdmlkem.NewDecapsulationKey768(seed)
	if err != nil {
		t.Fatal(err)
	}
	ourSK, err := mlkem.NewPrivateKey(mlkem.MLKEM768(), seed)
	if err != nil {
		t.Fatal(err)
	}
	defer ourSK.Destroy()
	exp, err := ourSK.ExpandedBytes()
	if fips140.Enabled() {
		if !errors.Is(err, pqc.ErrUnsupportedSuite) {
			t.Fatalf("FIPS ML-KEM-768 ExpandedBytes err = %v, want ErrUnsupportedSuite", err)
		}
		checkMLKEM768RoundOutputs(t, mlkem768DiffCtx{round: round, stdDK: stdDK, ourSK: ourSK, cleanSK: ourSK, encSeed: encSeed})
		return
	}
	if err != nil {
		t.Fatal(err)
	}
	cleanSK, err := mlkem.NewPrivateKeyFromExpanded(mlkem.MLKEM768(), exp)
	if err != nil {
		t.Fatal(err)
	}
	defer cleanSK.Destroy()
	checkMLKEM768RoundOutputs(t, mlkem768DiffCtx{round: round, stdDK: stdDK, ourSK: ourSK, cleanSK: cleanSK, encSeed: encSeed})
}

type mlkem768DiffCtx struct {
	round   int
	stdDK   *stdmlkem.DecapsulationKey768
	ourSK   *mlkem.PrivateKey
	cleanSK *mlkem.PrivateKey
	encSeed []byte
}

func checkMLKEM768RoundOutputs(t *testing.T, c mlkem768DiffCtx) {
	t.Helper()
	stdSS, stdCT, err := mlkemtest.Encapsulate768(c.stdDK.EncapsulationKey(), c.encSeed)
	ourSS, ourCT, err2 := kemtest.EncapsulateDeterministic(c.ourSK.PublicKey(), c.encSeed)
	if err != nil || err2 != nil || !bytes.Equal(stdSS, ourSS) || !bytes.Equal(stdCT, ourCT) {
		t.Fatalf("round %d ML-KEM-768 encaps divergence", c.round)
	}
	cleanSS, err := c.cleanSK.Decapsulate(stdCT)
	if err != nil || !bytes.Equal(cleanSS, stdSS) {
		t.Fatalf("round %d ML-KEM-768 cleanroom decaps divergence", c.round)
	}
	checkMLKEM768ImplicitReject(t, c, stdCT)
}

func checkMLKEM768ImplicitReject(t *testing.T, c mlkem768DiffCtx, stdCT []byte) {
	t.Helper()
	badCT := append([]byte(nil), stdCT...)
	badCT[c.round%len(badCT)] ^= 0x80
	rejStd, err1 := c.stdDK.Decapsulate(badCT)
	rejClean, err2 := c.cleanSK.Decapsulate(badCT)
	if err1 != nil || err2 != nil || !bytes.Equal(rejStd, rejClean) {
		t.Fatalf("round %d ML-KEM-768 implicit reject divergence", c.round)
	}
}

func checkMLKEM1024DiffRound(t *testing.T, round int, seed, encSeed []byte) {
	t.Helper()
	stdDK, err := stdmlkem.NewDecapsulationKey1024(seed)
	if err != nil {
		t.Fatal(err)
	}
	ourSK, err := mlkem.NewPrivateKey(mlkem.MLKEM1024(), seed)
	if err != nil {
		t.Fatal(err)
	}
	defer ourSK.Destroy()
	exp, err := ourSK.ExpandedBytes()
	if fips140.Enabled() {
		if !errors.Is(err, pqc.ErrUnsupportedSuite) {
			t.Fatalf("FIPS ML-KEM-1024 ExpandedBytes err = %v, want ErrUnsupportedSuite", err)
		}
		checkMLKEM1024RoundOutputs(t, mlkem1024DiffCtx{round: round, stdDK: stdDK, ourSK: ourSK, cleanSK: ourSK, encSeed: encSeed})
		return
	}
	if err != nil {
		t.Fatal(err)
	}
	cleanSK, err := mlkem.NewPrivateKeyFromExpanded(mlkem.MLKEM1024(), exp)
	if err != nil {
		t.Fatal(err)
	}
	defer cleanSK.Destroy()
	checkMLKEM1024RoundOutputs(t, mlkem1024DiffCtx{round: round, stdDK: stdDK, ourSK: ourSK, cleanSK: cleanSK, encSeed: encSeed})
}

type mlkem1024DiffCtx struct {
	round   int
	stdDK   *stdmlkem.DecapsulationKey1024
	ourSK   *mlkem.PrivateKey
	cleanSK *mlkem.PrivateKey
	encSeed []byte
}

func checkMLKEM1024RoundOutputs(t *testing.T, c mlkem1024DiffCtx) {
	t.Helper()
	stdSS, stdCT, err := mlkemtest.Encapsulate1024(c.stdDK.EncapsulationKey(), c.encSeed)
	ourSS, ourCT, err2 := kemtest.EncapsulateDeterministic(c.ourSK.PublicKey(), c.encSeed)
	if err != nil || err2 != nil || !bytes.Equal(stdSS, ourSS) || !bytes.Equal(stdCT, ourCT) {
		t.Fatalf("round %d ML-KEM-1024 encaps divergence", c.round)
	}
	if cleanSS, err := c.cleanSK.Decapsulate(stdCT); err != nil || !bytes.Equal(cleanSS, stdSS) {
		t.Fatalf("round %d ML-KEM-1024 cleanroom decaps divergence", c.round)
	}
	checkMLKEM1024ImplicitReject(t, c, stdCT)
}

func checkMLKEM1024ImplicitReject(t *testing.T, c mlkem1024DiffCtx, stdCT []byte) {
	t.Helper()
	badCT := append([]byte(nil), stdCT...)
	badCT[c.round%len(badCT)] ^= 0x40
	rejStd, err1 := c.stdDK.Decapsulate(badCT)
	rejClean, err2 := c.cleanSK.Decapsulate(badCT)
	if err1 != nil || err2 != nil || !bytes.Equal(rejStd, rejClean) {
		t.Fatalf("round %d ML-KEM-1024 implicit reject divergence", c.round)
	}
}

func TestDiffHybridHPKEExportParity(t *testing.T) {
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte("gosuda.pqc.diffuzz.hpke.v1"))
	var seed [32]byte
	for i := range 25 {
		_, _ = xof.Read(seed[:])
		checkXWingHPKEExport(t, i, seed[:])
		checkMLKEMECDHHPKEExport(t, ecdhDiffCase{round: i, params: mlkemecdh.MLKEM768P256(), stdKEM: hpke.MLKEM768P256(), seed: seed[:]})
		checkMLKEMECDHHPKEExport(t, ecdhDiffCase{round: i, params: mlkemecdh.MLKEM1024P384(), stdKEM: hpke.MLKEM1024P384(), seed: seed[:]})
	}
}

func checkXWingHPKEExport(t *testing.T, round int, seed []byte) {
	t.Helper()
	kemID := hpke.MLKEM768X25519().ID()
	stdPriv, err := hpke.MLKEM768X25519().NewPrivateKey(seed)
	if err != nil {
		t.Fatal(err)
	}
	ourSK, err := xwing.NewPrivateKey(seed)
	if err != nil {
		t.Fatal(err)
	}
	defer ourSK.Destroy()
	if !bytes.Equal(stdPriv.PublicKey().Bytes(), ourSK.PublicKey().Bytes()) {
		t.Fatalf("round %d X-Wing PK mismatch", round)
	}
	checkBidirectionalHPKEExport(t, hpkeBidirectionalCtx{
		label:   "X-Wing",
		round:   round,
		kemID:   kemID,
		stdPriv: stdPriv,
		ourEnc:  ourSK.PublicKey(),
		ourDec:  ourSK,
	})
}

type hpkeBidirectionalCtx struct {
	label   string
	round   int
	kemID   uint16
	stdPriv hpke.PrivateKey
	ourEnc  interface{ Encapsulate() ([]byte, []byte) }
	ourDec  interface{ Decapsulate([]byte) ([]byte, error) }
}

func checkBidirectionalHPKEExport(t *testing.T, c hpkeBidirectionalCtx) {
	t.Helper()
	info := []byte("diff")
	enc, sender, err := hpke.NewSender(c.stdPriv.PublicKey(), hpke.SHAKE256(), hpke.ExportOnly(), info)
	if err != nil {
		t.Fatal(err)
	}
	expStd, err := sender.Export("diff-exp", 32)
	if err != nil {
		t.Fatal(err)
	}
	ourSS, err := c.ourDec.Decapsulate(enc)
	if err != nil {
		t.Fatalf("round %d %s ourDec(stdlib enc) failed: %v", c.round, c.label, err)
	}
	if !bytes.Equal(expStd, hpkeSHAKE256Export(hpkeExportReq{kemID: c.kemID, sharedSecret: ourSS, info: info, exporterCtx: "diff-exp", length: 32})) {
		t.Fatalf("round %d %s HPKE Export (stdlib->our) divergence", c.round, c.label)
	}
	checkOurEncToStdlibHPKE(t, c, info)
}

func checkOurEncToStdlibHPKE(t *testing.T, c hpkeBidirectionalCtx, info []byte) {
	t.Helper()
	ourSendSS, ourCT := c.ourEnc.Encapsulate()
	recip, err := hpke.NewRecipient(ourCT, c.stdPriv, hpke.SHAKE256(), hpke.ExportOnly(), info)
	if err != nil {
		t.Fatalf("round %d %s stdlib NewRecipient(ourCT) failed: %v", c.round, c.label, err)
	}
	expStdR, err := recip.Export("diff-exp", 32)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(expStdR, hpkeSHAKE256Export(hpkeExportReq{kemID: c.kemID, sharedSecret: ourSendSS, info: info, exporterCtx: "diff-exp", length: 32})) {
		t.Fatalf("round %d %s HPKE Export (our->stdlib) divergence", c.round, c.label)
	}
}

type ecdhDiffCase struct {
	round  int
	params mlkemecdh.Parameters
	stdKEM hpke.KEM
	seed   []byte
}

func checkMLKEMECDHHPKEExport(t *testing.T, tc ecdhDiffCase) {
	t.Helper()
	stdPriv, err := tc.stdKEM.NewPrivateKey(tc.seed)
	if err != nil {
		t.Fatal(err)
	}
	ourSK, err := mlkemecdh.NewPrivateKey(tc.params, tc.seed)
	if err != nil {
		t.Fatal(err)
	}
	defer ourSK.Destroy()
	if !bytes.Equal(stdPriv.PublicKey().Bytes(), ourSK.PublicKey().Bytes()) {
		t.Fatalf("round %d %s PK mismatch", tc.round, tc.params)
	}
	checkBidirectionalHPKEExport(t, hpkeBidirectionalCtx{
		label:   tc.params.String(),
		round:   tc.round,
		kemID:   tc.stdKEM.ID(),
		stdPriv: stdPriv,
		ourEnc:  ourSK.PublicKey(),
		ourDec:  ourSK,
	})
}

func FuzzMLKEM512InterestingValues(f *testing.F) {
	f.Add(make([]byte, 64), make([]byte, 32), uint16(3329))
	f.Add(bytes.Repeat([]byte{0xFF}, 64), bytes.Repeat([]byte{0xAA}, 32), uint16(4095))
	f.Fuzz(func(t *testing.T, seed, encSeed []byte, badCoeff uint16) {
		if len(seed) != mlkem.SeedSize || len(encSeed) != mlkem.EncapsulationSeedSize {
			return
		}
		fuzzMLKEM512Round(t, seed, encSeed, badCoeff)
	})
}

func fuzzMLKEM512Round(t *testing.T, seed, encSeed []byte, badCoeff uint16) {
	t.Helper()
	sk, err := mlkem.NewPrivateKey(mlkem.MLKEM512(), seed)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	ss1, ct, err := kemtest.EncapsulateDeterministic(sk.PublicKey(), encSeed)
	if err != nil {
		t.Fatal(err)
	}
	ss2, err := sk.Decapsulate(ct)
	if err != nil || !bytes.Equal(ss1, ss2) {
		t.Fatal("ML-KEM-512 roundtrip mismatch")
	}
	if badCoeff >= 3329 && badCoeff < 4096 {
		badPK := sk.PublicKey().Bytes()
		badPK[0] = byte(badCoeff & 0xFF)
		badPK[1] = (badPK[1] & 0xF0) | byte((badCoeff>>8)&0x0F)
		if _, err := mlkem.NewPublicKey(mlkem.MLKEM512(), badPK); err == nil {
			t.Fatalf("accepted non-canonical ML-KEM-512 coeff %d", badCoeff)
		}
	}
}

func TestSLHDSAMetamorphicNonMalleability(t *testing.T) {
	sk, err := slhdsa.GenerateKey(slhdsa.SLHDSASHAKE_128f())
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	msg := []byte("diffuzz-slhdsa-metamorphic")
	sig, err := sk.SignDeterministic(msg, nil)
	if err != nil {
		t.Fatal(err)
	}
	for _, pos := range []int{0, 16, 1000, len(sig) / 2, len(sig) - 1} {
		tampered := append([]byte(nil), sig...)
		tampered[pos] ^= 0x01
		if err := slhdsa.Verify(sk.PublicKey(), msg, tampered, nil); err == nil {
			t.Fatalf("SLH-DSA accepted bit flip at offset %d", pos)
		}
	}
}

type dudectCfg struct {
	samples int
	strict  bool
}

func loadDudectConfig() dudectCfg {
	cfg := dudectCfg{samples: 200, strict: os.Getenv("PQC_DUDECT_STRICT") == "1"}
	if raw := os.Getenv("PQC_DUDECT_SAMPLES"); raw != "" {
		if n, err := strconv.Atoi(raw); err == nil && n >= 20 {
			cfg.samples = n
		}
	}
	return cfg
}

func runWelchHarness(t *testing.T, label string, cfg dudectCfg, runCls func(cls uint8)) {
	t.Helper()
	n := cfg.samples
	s0 := make([]float64, n)
	s1 := make([]float64, n)
	order := make([]uint8, 2*n)
	for i := range n {
		order[n+i] = 1
	}
	var state uint64 = 0x9e3779b97f4a7c15
	for i := len(order) - 1; i > 0; i-- {
		state ^= state << 13
		state ^= state >> 7
		state ^= state << 17
		j := int(state % uint64(i+1))
		order[i], order[j] = order[j], order[i]
	}
	i0, i1 := 0, 0
	subtle.WithDataIndependentTiming(func() {
		for _, cls := range order {
			t0 := time.Now()
			runCls(cls)
			dt := float64(time.Since(t0).Nanoseconds())
			if cls == 0 {
				s0[i0] = dt
				i0++
			} else {
				s1[i1] = dt
				i1++
			}
		}
	})
	tVal := welchT(s0, s1)
	if math.IsNaN(tVal) {
		t.Fatalf("%s Welch t-statistic is NaN", label)
	}
	t.Logf("dudect %s Welch t = %.3f (n=%d, strict=%v, randomized DIT)", label, tVal, n, cfg.strict)
	if cfg.strict && math.Abs(tVal) > 4.5 {
		t.Fatalf("dudect %s exceeded threshold: |t| = %.3f > 4.5 (n=%d)", label, math.Abs(tVal), n)
	}
}

// TestDudectSmokeWelchT exercises the Welch t-test statistical timing harness with randomized
// class interleaving under subtle.WithDataIndependentTiming across ML-KEM, ML-DSA, and AEGIS-256.
// Release bare-metal runs set PQC_DUDECT_SAMPLES=10000000 and PQC_DUDECT_STRICT=1 (|t| <= 4.5).
func TestDudectSmokeWelchT(t *testing.T) {
	cfg := loadDudectConfig()
	dudectMLKEM(t, cfg)
	dudectMLDSA(t, cfg)
	dudectAEGIS256(t, cfg)
}

func dudectMLKEM(t *testing.T, cfg dudectCfg) {
	t.Helper()
	sk, err := mlkem.GenerateKey(mlkem.MLKEM512())
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	_, validCT := sk.PublicKey().Encapsulate()
	invalidCT := append([]byte(nil), validCT...)
	invalidCT[0] ^= 0xFF
	var ss [mlkem.SharedKeySize]byte
	runWelchHarness(t, "ML-KEM-512 DecapsulateTo", cfg, func(cls uint8) {
		if cls == 0 {
			_ = sk.DecapsulateTo(ss[:], validCT)
			return
		}
		_ = sk.DecapsulateTo(ss[:], invalidCT)
	})
}

func dudectMLDSA(t *testing.T, cfg dudectCfg) {
	t.Helper()
	var seed0, seed1 [mldsa.SeedSize]byte
	seed1[0] = 0xFF
	sk0, err := mldsa.NewPrivateKey(mldsa.MLDSA44(), seed0[:])
	if err != nil {
		t.Fatal(err)
	}
	defer sk0.Destroy()
	sk1, err := mldsa.NewPrivateKey(mldsa.MLDSA44(), seed1[:])
	if err != nil {
		t.Fatal(err)
	}
	defer sk1.Destroy()
	// Vary the message per sample so FIPS 204's geometric rejection-sampling loop
	// draws from the identical iteration distribution for both secret keys (preventing
	// a fixed deterministic iteration-count artifact between two fixed (sk, msg) pairs).
	var msg [32]byte
	var ctr uint64
	runWelchHarness(t, "ML-DSA-44 SignDeterministic", cfg, func(cls uint8) {
		ctr++
		binary.LittleEndian.PutUint64(msg[:8], ctr)
		if cls == 0 {
			_, _ = sk0.SignDeterministic(msg[:], nil)
			return
		}
		_, _ = sk1.SignDeterministic(msg[:], nil)
	})
}

func dudectAEGIS256(t *testing.T, cfg dudectCfg) {
	t.Helper()
	var keys [2][aegis256.KeySize]byte
	var nonces [2][aegis256.NonceSize]byte
	var messages [2][256]byte
	shake := sha3.NewSHAKE256()
	_, _ = shake.Write([]byte("pqc.diffuzz.aegis256.class1"))
	_, _ = shake.Read(keys[1][:])
	_, _ = shake.Read(nonces[1][:])
	_, _ = shake.Read(messages[1][:])
	ciphers := [2]aegis256.Cipher{aegis256.NewCipher(&keys[0]), aegis256.NewCipher(&keys[1])}
	defer ciphers[0].Clear()
	defer ciphers[1].Clear()
	var inputs [2][256 + aegis256.TagSize256]byte
	var out [256]byte
	for i := range ciphers {
		ct, err := ciphers[i].SealRaw256(inputs[i][:0], &nonces[i], messages[i][:], nil)
		if err != nil {
			t.Fatal(err)
		}
		// Both classes must take the rejection path and wipe the same number of bytes.
		ct[len(messages[i])+i*(aegis256.TagSize256-1)] ^= 1
		if _, err := ciphers[i].OpenRaw256(out[:0], &nonces[i], ct, nil); !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("invalid tag in class %d: got %v", i, err)
		}
	}
	runWelchHarness(t, "AEGIS-256 OpenRaw256 rejection", cfg, func(cls uint8) {
		_, _ = ciphers[cls].OpenRaw256(out[:0], &nonces[cls], inputs[cls][:], nil)
	})
}

func welchT(a, b []float64) float64 {
	mA, vA := meanVar(a)
	mB, vB := meanVar(b)
	denom := math.Sqrt(vA/float64(len(a)) + vB/float64(len(b)))
	if denom == 0 {
		return 0
	}
	return (mA - mB) / denom
}

func meanVar(xs []float64) (mean, variance float64) {
	for _, x := range xs {
		mean += x
	}
	mean /= float64(len(xs))
	for _, x := range xs {
		d := x - mean
		variance += d * d
	}
	if len(xs) > 1 {
		variance /= float64(len(xs) - 1)
	}
	return mean, variance
}
