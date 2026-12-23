#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake --version
if [[ "${1:-}" = "--cache" ]]; then
    modules=$(awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' Separation/*.lean | LC_ALL=C sort -u)
    # Mathlib accepts module names as separate arguments.
    lake exe cache get $modules
fi
lake build
lake env lean Audit.lean
