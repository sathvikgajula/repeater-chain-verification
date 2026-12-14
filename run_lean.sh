#!/usr/bin/env bash
# In a clean checkout, install the pinned Mathlib release and check each file.
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
mkdir -p build
lean --version
lean Repeater.lean 2>&1 | tee build/Repeater.log
python3 audit.py Repeater.lean build/Repeater.log
lean -o build/RepeaterCore.olean RepeaterCore.lean 2>&1 | tee build/RepeaterCore.log
python3 audit.py RepeaterCore.lean build/RepeaterCore.log
lake update
lake exe cache get
lake env bash -c 'export LEAN_PATH="$PWD/build:$LEAN_PATH"; lean Network.lean' 2>&1 | tee build/Network.log
python3 audit.py Network.lean build/Network.log
