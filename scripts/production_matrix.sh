#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
other=${1:?path to the other Go compiler}
out=${2:?evidence directory}
mkdir -p "$out"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export CGO_ENABLED=0 GOTOOLCHAIN=local GOEXPERIMENT= GODEBUG=fips140=off GOFIPS140=off
arch=$(go env GOHOSTARCH)
os=$(go env GOHOSTOS)
version=$(go env GOVERSION)
alt_version=$(env -u GOROOT "$other" env GOVERSION)
if [[ $(go env GOOS) != "$os" || $(go env GOARCH) != "$arch" || ${version%.*} == "${alt_version%.*}" ]]; then
    echo 'expected two distinct native Go toolchains' >&2
    exit 1
fi

build() {
    local name=$1 compiler=$2 kind=$3
    local tags=()
    if [[ $kind == purego ]]; then tags=(-tags=purego); fi
    local binary="$work/$name-$kind"
    GOWORK=off env -u GOROOT "$compiler" build -mod=readonly "${tags[@]}" -o "$binary" "./scripts/testdata/$name"
    go version -m "$binary" > "$work/buildinfo"
    if grep -Eq 'pqckat|diffuzz|-overlay=' "$work/buildinfo"; then
        echo 'consumer built with instrumentation' >&2
        exit 1
    fi
    if [[ $kind != purego ]] && grep -q -- '-tags=' "$work/buildinfo"; then
        echo 'unexpected build tags on native consumer' >&2
        exit 1
    fi
    go tool nm "$binary" > "$work/symbols"
    if grep -Eq 'gosuda\.org/pqc/(.*ForKAT|internal/(kemtest|acvptest)\.|sign/(exp|stateful)/)' "$work/symbols"; then
        echo 'consumer linked a test-only or out-of-profile dependency' >&2
        exit 1
    fi
    if [[ $name == boxmatrix ]] && grep -Eq 'gosuda\.org/pqc/(cascade\.|suites\.|kem/(hqc|frodo|mceliece|sntrup)\.|sign/slhdsa\.)' "$work/symbols"; then
        echo 'baseline Box consumer contains optional implementations' >&2
        exit 1
    fi
    (cd "$work" && sha256sum "$name-$kind") >> "$out/binaries.sha256.tmp"
}

out=$(cd "$out" && pwd -P)
: > "$out/binaries.sha256.tmp"
for name in boxmatrix peermatrix; do
    build "$name" go native
    build "$name" "$other" purego
done
mv "$out/binaries.sha256.tmp" "$out/binaries.sha256"

go run ./tools/ctaudit/cmd/productionpaths -manifest verify/production.yml \
    -box "$work/boxmatrix-native" -cascade "$work/peermatrix-native" -out "$out/paths.json"
go run ./tools/ctaudit/cmd/apisurface > "$out/api.json"
for pair in native:native native:purego purego:native; do
    first=${pair%:*}
    second=${pair#*:}
    python3 -B scripts/box_histories.py --sender "$work/boxmatrix-$first" \
        --receiver "$work/boxmatrix-$second" --out "$out/box-$first-$second.json"
    python3 -B scripts/cascade_histories.py --initiator "$work/peermatrix-$first" \
        --responder "$work/peermatrix-$second" --out "$out/cascade-$first-$second.json"
done
printf '{"os":"%s","arch":"%s","go":"%s","alternate":"%s","sha":"%s"}\n' \
    "$os" "$arch" "$version" "$alt_version" "${GITHUB_SHA:?missing commit identity}" > "$out/native.json"
