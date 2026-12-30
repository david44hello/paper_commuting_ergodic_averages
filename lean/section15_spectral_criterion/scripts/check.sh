#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

echo "=== 1. Building SpectralErgodicAverages ==="
lake build SpectralErgodicAverages

echo "=== 2. Checking PrintAxioms.lean ==="
lake env lean PrintAxioms.lean

echo "=== 3. Checking for sorry / axiom / native_decide in library ==="
if grep -rnE '\b(sorry|admit|native_decide)\b' SpectralErgodicAverages/; then
  echo "FAIL: found sorry/admit/native_decide in SpectralErgodicAverages/"
  exit 1
fi
if grep -rnE '^\s*(private |protected |noncomputable )?axiom\b' SpectralErgodicAverages/; then
  echo "FAIL: found custom axiom declaration in SpectralErgodicAverages/"
  exit 1
fi

echo "ALL CHECKS PASSED"
