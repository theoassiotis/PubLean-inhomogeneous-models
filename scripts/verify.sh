#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
python3 verification/check.py
lake build InhomogeneousModels InhomogeneousModels.BlockToeplitzRHPNorm InhomogeneousModels.BridgeRHPCauchyGluing
lake build ComparatorChecks.Solution ComparatorChecks.Matrix.Solution
mkdir -p .lake/release-verification
lake env lean --trust=0 -DautoImplicit=false verification/Check.lean > .lake/release-verification/axioms.log 2>&1
python3 verification/check.py --axiom-log .lake/release-verification/axioms.log
