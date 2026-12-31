package xmss_test

import (
	"crypto/fips140"
	"encoding/base64"
	"errors"
	"os"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/stateful"
	"gosuda.org/pqc/sign/stateful/xmss"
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
	params := xmss.XMSSSHA2_10_256()
	checkFIPS140OnlyXMSSPrivateKeys(t, params, store)
	if entries, err := os.ReadDir(dir); err != nil || len(entries) != 0 {
		t.Errorf("rejected operations changed the store: entries = %v, err = %v", entries, err)
	}

	pk, err := xmss.NewPublicKey(params, decodeStrictFixture(t, strictPublicKey))
	if err != nil {
		t.Fatalf("NewPublicKey: %v", err)
	}
	if err := xmss.Verify(pk, []byte(strictMessage), decodeStrictFixture(t, strictSignature)); err != nil {
		t.Fatalf("Verify: %v", err)
	}
}

func checkFIPS140OnlyXMSSPrivateKeys(t *testing.T, params xmss.Parameters, store stateful.StateStore) {
	t.Helper()
	ctx := t.Context()
	var wrapKey [stateful.WrapKeySize]byte
	if blob, sk, err := xmss.GenerateKey(ctx, params, store, wrapKey[:]); blob != nil || sk != nil || !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Errorf("GenerateKey: err = %v, want ErrUnsupportedSuite and no blob or key", err)
	}
	if _, _, err := xmss.GenerateKey(ctx, params, store, wrapKey[:1]); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Errorf("GenerateKey with short wrap key: err = %v, want ErrInvalidInput", err)
	}
	if sk, err := xmss.OpenPrivateKey(ctx, nil, store, wrapKey[:]); sk != nil || !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Errorf("OpenPrivateKey with malformed blob: err = %v, want ErrUnsupportedSuite and no key", err)
	}
	if _, err := xmss.OpenPrivateKey(ctx, nil, store, wrapKey[:1]); !errors.Is(err, pqc.ErrInvalidKey) {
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
	strictPublicKey = "AAAAATTpGs3Qphbw1ETxuIQQeAQos3mvzKAqK2QXoLzacmC2A/HLD15ynQMMN6W5uf68iscz4d5Nwa6u2ALWb+8RICY="
	strictSignature = "AAAAAG90NYKmyg0phIJPMbFuxfnpOJ8OdpVxeXT/HjMuiPX8W2QE4QdHe468j6onb0u/ysJ1+Wb1" +
		"mg7DM3Y/IT8E1uOYpSJwNa7H+3Ph7tAoGBWo/a9mcZDm03/iy++woIUn09WuDdarJ+nua/LX9c4H" +
		"Kjf007AXk3bvy983XVLeQ9bM8BYGr7CVn436Q6Bub56gsbA8Pr59D8IcMZM/Pi0F+ZmEOWeAJxoz" +
		"+6N9ly3WGPb9gJjVxoSvHgzwNC5SH07rIpIZ2gHNVUZ2HruCxrbz00096g4wxSCmCSdPpomZt9FW" +
		"By6Q/AorUjDQaUc+zCJF0r9LRibvSy3HFSBWkIQcZwmzYkwDlKXV+3sW189TL76RLXzjf0YHkaXw" +
		"mR44u9nJ5lfi9sRGYGf0y/9eMhMAvchSq6+dibujVzSYPEiNlYUQqFBc9XuukXWwXs2CV/YOaixO" +
		"22sdDhzS11/c5FPI2H46VR01wGGLP6iwC14rHl4IzHREOCEdGAPrDQBPIjNw7JECOFIC31PFDR6t" +
		"q1v/++9tj9h4fzElODeMIa/qcDV4ift/LdMd7VxRvp7CKeYKJkyOqS89mOEOpLTq4xpyKNUCRSfl" +
		"+36IYU0QuiKz+FI4loYtwIYLtjfhhU7Ba5aEO8S0IQCrBrBmJJ2q/SW2Yh+jBp+MyyXlFZYxrETQ" +
		"x5tTIJcMFsxUk0ksK/3SI4fb1o1495aLhxcYDEsAiV6AayBdZK61cOQUPK8ummLskwf7wO8/kbuk" +
		"os4sPD2Z5uJu7nB3dtO9mCAzzBLazZpgpuOap4Twsgi70hZNiWbCEFm7zn+M0bG2ZN4Pf/8B/REd" +
		"sOtEao+CCNJO8uJdIKbj3J7dGRi3ts7kuefFGw3hEbs2vRvrQmV/ka59xdFGQfReryFo6OUTywAm" +
		"ovY3O0Y1QPjOjFXZAbztPCLjY3m74ueJmgMd3XlNOx0wE0MCF5ARpcWrsa08ATsHARI21uWMsjYz" +
		"c+3CCqCGoQPzVq1K/os82y5UYK8AvIkAFa4K8RdNsD4ToeI5JlM9kd0vrv5s9brD1NSc/y4xr1Jx" +
		"cc6VUuOD4daXfeIF7/iQMmVrgWjFgUfruHWbN/8iOP9hocKU1DqYi+dBbD1yi63X+611UrGtBT/q" +
		"yhA0wRvOBWdLmtMBXg8eq3qAnZVpjYNYwIjt9feWzITxhMJ+HG81iShD7V9qB5JQIPrks0e6OKrh" +
		"X9J91OpzZO0cdDrVuJaXL4t8T2gbGsDd/jAGgJ/Q7XCwDlc6D+761Bl6oJq7N0D359nQYqltmvv6" +
		"a0m/w1Gm9BoP8erx7lzY0+buXh1lH3Iss3i3db9e4HFMCf7xKX1GFHYbUopvMy9jzVIa2tRTvgVT" +
		"8WNxiCHSoIOQDNd7i4mbkl4GZpquZ3H51J/4fQAVlCB+iz4KWtj0XAiPFcww+RGIsHBkbjhp1E2N" +
		"wKByQwNaLI85N1Tz99sllk/ytmKzWnQ89IgltbMIe2aMEqD0qDACNpsb0uh0NbqLXhUMeIBk5qut" +
		"2Bebi6kzc6XMaPF5yp1pJ8NnRxlaI2AbpRBenyEtz+7vCQwrIgJEyPplfGoJGqleJoDfwZsuzAdi" +
		"QVtALTL8FWu2quG/BBKJExDam5QfBM0KUD8iXbTbKB0I6R3tU6XHqe1EwVOI3FlZt2JeLS21bX91" +
		"DG7T55eVNUaeS51N7pCYixRl82BIBN652QTCZFFV4KdHLfKEu/kn1K4WoWMKNiMHF/1sU77knZhq" +
		"ra1vrXJf/7vlIlEMiTCiCj6vfDWPrzCdVtN7mMwG1fY5enxsSerBITku/KRBQ6zslHtJREVUE9dX" +
		"NHku4l8zKmUgIdd23myziwvqIpS7e4BYADIFvEQiCKsQMPbyWRfTvNKaZ6FQ1jG7ABFSEG29Dv78" +
		"5BbG5jNlJWpoa5JwQrJeB3psvWA9FSHWRJyvuMnvEi/pyGO9Xq6GeK8+zOM5NiraXm/jMZ/B2V5N" +
		"5P360E7qAnkOXilbHh/Kip0qCdoPv7b/mo4q9ihIklXhkgzSa1D2rkvg14/qAbSPXlT3rNybQXPg" +
		"iKI8TVGSkUevolrzXfgPmInZOPk69ZsUA7foe3UpISNOYzNLtiWcIAcEQ4TN1PunCjNYdGdZ2q8D" +
		"pHkji/S8+N8gMqwontz2J57at8uwpGj27arxfmM9dY/t0j+E5UchSsbf9RxepCPzcN0zV0cselfk" +
		"7G7Zvm4cQI9g09+bVcJaeQAhjXsfIzX434SK3oJA/3Xxo7hnD2Slk97XrPbzdHN1v+1zV9GZh0H7" +
		"oSwc5Zhz4u6s8HaeJ5/4ytraHvYTRBaXD2uAB62LzO7Sy/LM8nwl7GC7A7QGE+TDmM1OLmbolR+5" +
		"gXZDYIxZVjwof+d8/tCEAQV1DigrGFdZkJFh4EoL8jDivwiXVmlvkhsd/SKUyLhDDkso3HPeLKGJ" +
		"s9FXVYAaSe04Yj3sFoWQvgoo5jRHcHUaHPDHgOsDhDL4rDakZIn8sT+MOTv90jvw8qdn1bfqEQ0q" +
		"qLOkpgyB7T0vPuvu9Pweq35CmqU+TM3Wk5fVrs88K9EMCT/1QBkkcoKOyr9W/r1W0ihXoCjQuecq" +
		"7Lz8yj17KnVP18ACBa3vTleSVY7PsZKfWopH9xdJFnpVZ1+B+L1a183jUv/LkQw9123RfHZzxN7l" +
		"OtP/D3sjEJ4RbEyPBW0Mfsc9/UsUvLBkhdAh0aw3y0GnFm47pA6FDkdNbmnjZHi/0EulziBMipCk" +
		"JBWJ0qjdnBERYKzyK/PQW+rifoe+tUsBp5X+cETNO/kstAaVY29gO6bYoxGU5X0Xk4nqM96MHPxO" +
		"DedLnS8D9MOHA/yMde332csUclZiCK1KytqCublL3/9cDafJ3fu05qH+Ht10GIGjNJ2MsQ1FziWa" +
		"j2f4ZvkuzOxDZekq7FhcSm77d4FUuRhz/nbooEVFANU/b1vghsqg36/NoYYWadH1yrM/mdh5rdJK" +
		"zY6cGkFrGrsR7hKY0rHdYH6GAw9uu0gTbke8UkZUgzMB7ejAzkDIhWN1WCEYdQmM6VKi8JwT3EuL" +
		"hzutz48haiGtjvBN6KXlxAQAwsCEJRdQwnUkPhsL79qiWMjmMxDVQcW7sN+WtaD7otkHm6Svdi1H" +
		"EsgrB6ODWWCHPXklR7PI0MARoZkgf72Pv8qlcGSA4aOUCGIc03TlFfXYKhUaS1NdBZ+QVLMTOP4S" +
		"9PWnUVEHGJgMCcASxR54rAsE/5CJJD4+u19f6R/hAdNSsnbuOel02/gB1EV7HCT3JtiyOp95D5Qu" +
		"n/cU6k6SQdN1fTPvT9FZgArEux7/1sakyS92fyeN6rdG/BA+VKu0sK8Xixz3INh5TQ=="
)
