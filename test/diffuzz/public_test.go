package diffuzz_test

import "testing"

func exportPublic(t testing.TB, pk interface{ ExportRaw() ([]byte, error) }) []byte {
	t.Helper()
	raw, err := pk.ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	return raw
}
