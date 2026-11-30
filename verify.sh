#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 - <<'PY'
from pathlib import Path
from hashlib import sha256
for line in Path("SHA256SUMS.txt").read_text().splitlines():
    digest, filename = line.split("  ", 1)
    if sha256(Path(filename).read_bytes()).hexdigest() != digest:
        raise SystemExit("SHA-256 mismatch for " + filename)
PY
python3 verification/certificates/dps48/verify_graph.py
python3 verification/certificates/dps48/verify_integral_chart.py
cd verification
bash reproduce.sh
