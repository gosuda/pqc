#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
manifest="$PWD/scripts/official_vectors.sha256"
revision=3adf0837732eab0f801b387692b2db2166687208
origin="https://raw.githubusercontent.com/usnistgov/ACVP-Server/$revision/gen-val/json-files"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

awk 'NF != 2 || length($1) != 64 || $1 !~ /^[0-9a-f]+$/ ||
     $2 !~ /^[A-Za-z0-9-]+(\.[0-9]+)?\.json$/ || seen[$2]++ {exit 1}
     END {if (NR != 19) exit 1}' "$manifest" || {
    echo 'Expected 19 distinct pinned NIST projections in official_vectors.sha256' >&2
    exit 1
}

# A supplied directory is read-only. Never repair a partial or altered corpus
# by downloading into it.
if [[ -z ${PQC_ACVP_DIR:-} ]]; then
    PQC_ACVP_DIR="$work/acvp"
    mkdir "$PQC_ACVP_DIR"
    while read -r _ name; do
        projection=internalProjection.json
        if [[ $name == SLH-DSA-keyGen-FIPS205-tr1.json ]]; then
            projection=InternalProjection.json
        fi
        curl --fail --silent --show-error --location --retry 3 --connect-timeout 15 --max-time 180 \
            "$origin/${name%.json}/$projection" -o "$PQC_ACVP_DIR/$name"
    done < "$manifest"
fi
PQC_ACVP_DIR=$(cd "$PQC_ACVP_DIR" && pwd -P)
export PQC_ACVP_DIR PQC_FULL_KAT=1 CGO_ENABLED=0 GODEBUG=fips140=off
(cd "$PQC_ACVP_DIR" && sha256sum -c "$manifest")

go test -count=1 -timeout=45m -tags=pqckat -json -run '^(TestOfficial|TestHQCOfficial|TestRFC10073|TestSLHDSA256sPublished|TestPublishedNISTLMS|TestReference(LMS|XMSS)Vectors)' \
    ./kem/... ./sign/... ./curve/... ./aead/... ./hpke ./x509key ./rng/drbg ./internal/acvptest > "$work/tests.jsonl" || {
    jq -r 'select(.Action=="output") | .Output' "$work/tests.jsonl" >&2
    exit 1
}
python3 - "$work/tests.jsonl" <<'PY'
import json, sys

required = set("""
TestOfficialMLKEM TestOfficialMLDSA TestOfficialSLHDSA TestSLHDSA256sPublishedSignatures
TestHQCOfficialV511KATs TestHQCOfficialV511RSVectors TestOfficialFrodo TestOfficialMcEliece
TestOfficialSNTRUPRoundThreeVectors TestOfficialPKIXExamples TestRFC10073Ed25519
TestRFC10073Ed448 TestRFC10073PublishedDER TestOfficialSHA3 TestOfficialRFC9861 TestOfficialCAVP
TestOfficialRFC7748X448 TestOfficialRFC7748X448Iterations TestOfficialRFC8032Ed448
TestOfficialRFC9496GeneratorMultiples TestOfficialRFC9496InvalidEncodings
TestOfficialRFC9496ElementDerivation TestOfficialCPaceDecaf448 TestOfficialRFC8452POLYVAL
TestOfficialRFC8452AES256 TestOfficialRFC10032AEGIS256 TestOfficialRFC10032AESRound
TestOfficialRFC10032AEGIS256Update TestOfficialC2SPXAES TestOfficialC2SPXAESAccumulated
TestOfficialLMSVectors TestPublishedNISTLMSKeyVectors TestPublishedNISTLMSVector
TestReferenceLMSVectors TestReferenceXMSSVectors
TestOfficialFAEST128Keys TestOfficialFalconPublicKeys
TestOfficialHPKEPQDeterministicEncapsulation TestOfficialHPKEPQDraftVectors
TestOfficialHPKERFC9180Vectors TestOfficialOpenSSHAppendixA
TestOfficialXWingDraft11 TestOfficialXWingDraft11Encapsulation
TestOfficialDRBG
""".split())
passed = set()
counts = {
    "TestOfficialFrodo": 600,
    "TestOfficialMcEliece": 100,
    "TestOfficialSNTRUPRoundThreeVectors": 300,
    "TestOfficialHPKEPQDeterministicEncapsulation": 18,
    "TestOfficialHPKEPQDraftVectors": 26,
    "TestOfficialHPKERFC9180Vectors": 64,
}
seen = dict.fromkeys(counts, 0)
with open(sys.argv[1], encoding="utf-8") as events:
    for line in events:
        event = json.loads(line)
        name = event.get("Test", "")
        if not name:
            continue
        if event["Action"] == "skip":
            raise SystemExit(f"unexpectedly skipped: {name}")
        root = name.split("/", 1)[0]
        if event["Action"] == "pass" and root in counts:
            case = "/aead" in name if root.startswith("TestOfficialHPKE") else name.count("/") == 2
            if case:
                seen[root] += 1
        if event["Action"] == "pass" and "/" not in name:
            print(f"PASS {event['Package']} {name}")
            passed.add(name)
        if "cases" in event.get("Output", ""):
            print(name, event["Output"].strip())
if counts != seen:
    raise SystemExit(f"incomplete extended corpus: {seen}")
for name, total in seen.items():
    print(f"{name}: {total} cases")
if required - passed:
    raise SystemExit(f"missing required tests: {sorted(required - passed)}")
print(f"PASS: {len(passed)} test groups, no skips")
PY
