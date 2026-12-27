#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
exec python3 "$ROOT/verify/smt_asm/verify_smt_asm.py" "$@"
