#!/bin/sh
# Run from this directory: sh extract.sh /path/to/drbgtestvectors.zip > cavs-14.3.txt
# Download: https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/drbg/drbgtestvectors.zip
# Source: CAVS 14.3 .rsp files in the three nested archives. For each profile
# and mode take the first section with no additional input or personalization
# and preserve its COUNT 0 through 14 in order. No expected bytes are computed.
set -eu

archive=${1:?path to NIST drbgtestvectors.zip}
sha256=5f7e5658ebd5b4e6785a7b12fa32333511d2acc2f2d9c5ae1ffa16b699377769
actual=$(shasum -a 256 < "$archive")
if [ "${actual%% *}" != "$sha256" ]; then
    echo "NIST archive SHA-256 mismatch" >&2
    exit 1
fi

work=$(mktemp -d)
trap 'rm -r "$work"' EXIT
printf '%s\n' '# CAVS 14.3. Reproduce with extract.sh; source archive SHA-256:' "# $sha256" \
    '# mode|mechanism|algorithm|COUNT|entropy|nonce|reseed before first|reseed before second|ReturnedBits'
for mode in no_reseed pr_false pr_true; do
    unzip -p "$archive" "drbgvectors_$mode.zip" > "$work/vectors.zip"
    for mechanism in Hash HMAC CTR; do
        unzip -p "$work/vectors.zip" "${mechanism}_DRBG.rsp" > "$work/current.rsp"
        awk -F ' = ' -v mode="$mode" -v mech="$mechanism" '
            { sub(/\r$/, "") }
            /^\[[^=]+\]$/ {
                alg = substr($0, 2, length($0) - 2)
                selected = 0
            }
            /^\[PersonalizationStringLen = / { personalization = $2 + 0 }
            /^\[AdditionalInputLen = / { additional = $2 + 0 }
            /^COUNT = / {
                count = $2 + 0
                if (count == 0 && !personalization && !additional && !seen[alg] &&
                        alg ~ /^(SHA-(256|384|512)|AES-(128|192|256) (use|no) df)$/) {
                    selected = seen[alg] = 1
                }
                entropy = nonce = reseed1 = reseed2 = ""
            }
            selected && $1 == "EntropyInput" { entropy = $2 }
            selected && $1 == "Nonce" { nonce = $2 }
            selected && $1 == "EntropyInputReseed" { reseed1 = $2 }
            selected && $1 == "EntropyInputPR" {
                if (reseed1 == "") reseed1 = $2
                else reseed2 = $2
            }
            selected && $1 == "ReturnedBits" {
                print mode "|" mech "|" alg "|" count "|" entropy "|" nonce "|" reseed1 "|" reseed2 "|" $2
                rows++
            }
            END {
                if (rows != (mech == "CTR" ? 90 : 45)) exit 1
            }
        ' "$work/current.rsp"
    done
done
