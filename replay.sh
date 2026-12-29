#!/usr/bin/env bash
# Downloads the certificate this started from (pinned commit and SHA-256), applies our changes, runs the exact check and the Lean proof.
# Needs curl, Python 3.10+ and elan.   PYTHON=python3 by default
set -euo pipefail
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
mkdir -p work
curl -fsSL -o work/certificate.json https://raw.githubusercontent.com/zpsparks2026/falsifai-c11-shannon-capacity/2e6b8ce927da33243b1fac220dc3b92ec44d04d3/certificate.json
$PY build.py work/certificate.json changes.json code.txt
echo "53e59a96d02b7532639a9ffc12bbbaddb1203ad767a5dfa9ad029bec8564ee7a  code.txt" | sha256sum -c -
$PY -I check.py code.txt
for bad in base row iso free twin; do
  if $PY -I check.py code.txt $bad; then echo "control $bad was not caught"; exit 1; fi
done
$PY -I gen.py code.txt C11
lake exe cache get
lake build
