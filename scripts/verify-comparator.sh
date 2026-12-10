#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
python3 verification/check.py
case "${1:-all}" in
  all) suites=(principal matrix) ;;
  principal|matrix) suites=("$1") ;;
  *) printf 'Usage: %s [all|principal|matrix]\n' "$0" >&2; exit 2 ;;
esac
export COMPARATOR_BWRAP="$PWD/comparators/ComparatorChecks/bwrap-cloud"
cpus=$(python3 -c 'import os; print(",".join(map(str, sorted(os.sched_getaffinity(0))[:4])))')
mkdir -p .lake/release-verification
for suite in "${suites[@]}"; do
  status=0
  taskset -c "$cpus" timeout "${COMPARATOR_TIMEOUT:-90m}" lake comparator \
    --config "comparators/ComparatorChecks/$suite.json" --paranoid \
    > ".lake/release-verification/comparator-$suite.log" 2>&1 || status=$?
  printf '%s\t%s\n' "$suite" "$status" >> .lake/release-verification/status.tsv
  tail -n 12 ".lake/release-verification/comparator-$suite.log"
  ((status == 0)) || exit "$status"
done
