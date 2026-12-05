#!/usr/bin/env python3
"""Verify that the Lean masks are the exact published Appendix supports."""
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
witnesses = json.loads((root / "verification/hensel-witnesses.json").read_text())
source = (root / "lean/Brent/Paper2/BinaryOrbit/LiteralWitnessCore.lean").read_text()
masks = dict(re.findall(r"\| \.(\w+) => 0x([0-9a-f]+)", source))
names = {"at47": "AT47", "km47": "KM47", "c3": "C3", "c4": "C4",
         "c5": "C5", "gamma47B": "Gamma47-B"}
assert set(masks) == set(names)
for name, original in names.items():
    mask = int(masks[name], 16)
    expected = witnesses[original]["witness_support"]
    assert expected == sorted(set(expected))
    assert 0 <= mask < 1 << 4096
    assert [i for i in range(4096) if (mask >> i) & 1] == expected
    print(original, len(expected), "exact support")
