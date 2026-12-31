package lms_test

import (
	"crypto/fips140"
	"encoding/base64"
	"errors"
	"os"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/stateful"
	"gosuda.org/pqc/sign/stateful/lms"
)

func TestFIPS140OnlyContract(t *testing.T) {
	if !fips140.Enforced() {
		t.Skip("requires GODEBUG=fips140=only")
	}
	dir := t.TempDir()
	store, err := stateful.NewFileStateStore(dir)
	if err != nil {
		t.Fatal(err)
	}
	params := lms.LMSSHA256M32H5W8()
	checkFIPS140OnlyLMSPrivateKeys(t, params, store)
	if entries, err := os.ReadDir(dir); err != nil || len(entries) != 0 {
		t.Errorf("rejected operations changed the store: entries = %v, err = %v", entries, err)
	}

	pk, err := lms.NewPublicKey(params, decodeStrictFixture(t, strictPublicKey))
	if err != nil {
		t.Fatalf("NewPublicKey: %v", err)
	}
	if err := lms.Verify(pk, []byte(strictMessage), decodeStrictFixture(t, strictSignature)); err != nil {
		t.Fatalf("Verify: %v", err)
	}
}

func checkFIPS140OnlyLMSPrivateKeys(t *testing.T, params lms.Parameters, store stateful.StateStore) {
	t.Helper()
	ctx := t.Context()
	var wrapKey [stateful.WrapKeySize]byte
	if blob, sk, err := lms.GenerateKey(ctx, params, store, wrapKey[:]); blob != nil || sk != nil || !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Errorf("GenerateKey: err = %v, want ErrUnsupportedSuite and no blob or key", err)
	}
	if _, _, err := lms.GenerateKey(ctx, params, store, wrapKey[:1]); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Errorf("GenerateKey with short wrap key: err = %v, want ErrInvalidInput", err)
	}
	if sk, err := lms.OpenPrivateKey(ctx, nil, store, wrapKey[:]); sk != nil || !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Errorf("OpenPrivateKey with malformed blob: err = %v, want ErrUnsupportedSuite and no key", err)
	}
	if _, err := lms.OpenPrivateKey(ctx, nil, store, wrapKey[:1]); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Errorf("OpenPrivateKey with short wrap key: err = %v, want ErrInvalidKey", err)
	}
}

func decodeStrictFixture(t *testing.T, s string) []byte {
	t.Helper()
	out, err := base64.StdEncoding.DecodeString(s)
	if err != nil {
		t.Fatal(err)
	}
	return out
}

// Generated once with the public signing API outside strict mode. Strict mode
// can verify this fixture without opening or creating private key state.
const (
	strictMessage   = "strict mode verification fixture"
	strictPublicKey = "AAAABQAAAARSQfxr7N66jsf0XlubVwdfinhDnNhpKPO4vM7g0T1jFtHbAQiWesSpXJKBFfuDMs4="
	strictSignature = "AAAAAAAAAAT6NwvzuT9qr8xLVIDdOkti1NW08TU8EKp99sEGwJVvHEYR7tFn1YEs1BmZIL6QlAUT" +
		"hCodpj25RWpr0u3AMdh+V4AlvJKTFAWlPXmF1RqWyEFETZHcamtyBrMne7eevBshUme+D0+ln7hs" +
		"F4PxMgh2PiBisoH+uIl/taa3XQr0mhNeJ5iV+X6OOtK0eAGDKIgvWIWoqivNNfnQeyIX4yqlssyb" +
		"cuyhxD9VOkV/nD3ZO09Mz/ltn0LwT/WPR8Pj5f+ZkgrDkoMM2h9moxHKJ+L/e3uo+zQMVRm8qVow" +
		"SOAAG0PAeyyMd/rNu1BWgT5GwFQIIpafZQq0W3yn4fuqVGBguebtj4S8MCAjscJHyinnCIMv9c0j" +
		"ze+kBfBPl/qXdorM2FtngiHq7GS3+Wg1fXk0Vf0eN6ZlX2hTvhlTGvYHER+6IP2TU1BAEJhaIeiV" +
		"PvWwB2+kejgzgj0NWH2CkVGEECWvVKIulkKlYJiNgGJHM/ARb3pVcOv3hXaiHJKw+JDS6bu7TORA" +
		"ru2exfyYtnLfi5tgFZ/u+8w/lml/dYJ7csqPfbEls3Du40UsDheu/9Gk/+htPNfGEjpDhqMZgFdt" +
		"TMwl90tx+qgk4fCVS9ojV5QYEAZRAjl0jkYvPGHOKyPJHj3y3Vu/sClHpzOWE5Og4WLLozQSv4eF" +
		"hu43xxKJ6UvrEmWrwEChOpgOxCjz4UOznNW3Fp9ns/GubzlsF+tD9L66NhQ0ipHQJd0xyk1tg3B5" +
		"nN1zFhLVGOlnGEQiW4HMdyZebhuOrvUXtmJJd8arGWkBzT4eQHgy3SCwk3Ohow5BDdVWmn0qiSco" +
		"AZMDZkh4JvpQpiboewr/uxsU8R5Nxbedb24DDY2sxrWaal2rBxu45Li74EC/AhugDtdclParvUBr" +
		"HdWZGz/CJBU6Bg785OrSPyl8P/GG1gB5Q8kJz55CnhwkcCoCO0V8+OpSNXAQPEbVLLIMR1cdzXMQ" +
		"iEciwnei7IQTJyiFXiKs3csGjdMHRdqYFn/Agp1UC6M92FT69lrE7WOEf6+waG04U1d1l5pWSZr0" +
		"Pk031PqzZigCvN7jPSGEX3X1K0PLZtbwrGesoTkNYfGaT3P4iasHfi2XB00sL57teUyhVCU1ulFv" +
		"LNUMxcxe8dBpv4iYpeSGgpGsFDOMr8QFx2gTMaZO/7dcdP7EdY1b6ab9Nv2LL7x5hA+PaD3dn7QS" +
		"WPRj4qML7jTXerqaC5ZArHQMf/3DfMl+tkh0ueB+ooaRt3MKulrMN4UiFDTLsZyP8o8uxkzTd85k" +
		"GDupvkbBimO0VPqfHWEni2HlXGbtW25le1xBhKrEGuKwdGtlDPTGPodKnOqb3Fieg3dsiWljgqGJ" +
		"n2Xb8KiIb8nmcnB6tvea/fZSJb69qHXDzfTfS+dlbMQO9/dqmRT5mM44ZH92udYbtsZfnwngNB6O" +
		"B4MAbe8Umn7/rym+ciKhM9bkGgSYwc0CW1QWCp5QIB9pKiGGM2QmXn9+4p1vAAAABfHlt5sfjWZI" +
		"34V881FAFOWi4QyNGyBqe69u2L8e93NWweqi450m2fOyb6TV7DCq2TucF9+jTa3jmKcEaoTjTi2e" +
		"ssQ1HjrbcUWYYJinsOmL2XG5OK7YWcq3ACNJjeQO9x6ksMWjqGINudti+HIhxGiiRdkqjRxvWTAh" +
		"P83reCxaNqYq/ZLTHEAwivcd9qHMvrwfyEz8uQ5vGprRO5nJ06k="
)
