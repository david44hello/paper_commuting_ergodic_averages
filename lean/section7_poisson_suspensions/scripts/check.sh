#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# version 1.00
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
python3 -B scripts/audit.py --scan
(cd .. && sha256sum --quiet -c lean/FROZEN_STATEMENTS_SHA256SUMS)
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
lake --no-cache build PoissonSuspensions RegistrySolution
python3 -B scripts/audit.py
