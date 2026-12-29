#!/usr/bin/env bash
# Downloads the certificate this builds on (pinned commit and SHA-256), runs the integer check and the Lean proof.
# Needs curl, Python 3.10+ with numpy, and elan.   PYTHON=python3 by default
set -euo pipefail
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
mkdir -p work
curl -fsSL -o work/certificate.json https://raw.githubusercontent.com/zpsparks2026/falsifai-c11-shannon-capacity/2e6b8ce927da33243b1fac220dc3b92ec44d04d3/certificate.json
echo "fd5f79d1a7091ed75ffa046fbf13871e4f02d880528bc4ad7e0c2867490e1f05  work/certificate.json" | sha256sum -c -
$PY -I check.py work/certificate.json work/result.json
for bad in base table row root; do
  if $PY -I check.py work/certificate.json - $bad; then echo "control $bad was not caught"; exit 1; fi
done
$PY -I gen.py work/certificate.json C11
lake exe cache get
lake build
