#!/usr/bin/env bash
# From the package directory, use bash run_checks.sh. Rebuilds data and logs.
set -eu
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
for pair in verify:checks pairwise:pairwise operational:operational scores:scores audit_examples:examples; do
    python "${pair%:*}.py" > "${pair#*:}.txt"
    cat "${pair#*:}.txt"
done
for script in verify_filters verify_protocol verify_repeater_postselection check_swap_witness verify_parity verify_calibration verify_selection_edges verify_resources; do
    python "$script.py" > "$script.txt"
    cat "$script.txt"
done
