#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

echo "=== 1. Scanning for forbidden placeholders (excluding Challenge.lean) ==="
if rg -n --glob '*.lean' --glob '!Challenge.lean' '\b(sorry|admit|native_decide|implemented_by|extern|unsafe|csimp)\b|debug\.skipKernelTC' AbelianAffine.lean AbelianAffine Solution.lean PrintAxioms.lean; then
  echo "FAIL: forbidden placeholder found"
  exit 1
fi

echo "=== 2. Scanning for custom axiom declarations across all Lean files ==="
if rg -n --glob '*.lean' '^\s*(private\s+|protected\s+)?axiom\b' AbelianAffine.lean AbelianAffine Challenge.lean Solution.lean PrintAxioms.lean; then
  echo "FAIL: custom axiom declaration found"
  exit 1
fi

echo "=== 3. Checking module headers ==="
for f in $(find AbelianAffine.lean AbelianAffine Challenge.lean Solution.lean PrintAxioms.lean -name '*.lean' | sort); do
  if ! head -n 5 "$f" | grep -q '^module$'; then
    echo "FAIL: missing module header in $f"
    exit 1
  fi
done

echo "=== 4. Verifying FROZEN_STATEMENTS_SHA256SUMS ==="
if [ -f FROZEN_STATEMENTS_SHA256SUMS ]; then
  sha256sum -c FROZEN_STATEMENTS_SHA256SUMS
fi

echo "=== 5. Building library and Challenge/Solution ==="
lake build AbelianAffine Challenge Solution

echo "=== 6. Checking axioms via PrintAxioms.lean ==="
lake env lean PrintAxioms.lean

echo "PASS: scripts/check.sh complete"
