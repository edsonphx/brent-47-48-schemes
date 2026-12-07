"""Independent external provenance replay of the two original DPS48 inputs.

Uses the pinned SHA-256 in inputs.json; compares each exact SMS coefficient
with the stored NPZ and literal Lean table. Does not claim Lean acceptance.
Network access is required only for the six pinned original files.
"""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen
import json
import re
import numpy as np

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_sms(source, denominator):
    with urlopen(source["url"], timeout=60) as response:
        raw = response.read()
    require(sha256(raw).hexdigest() == source["sha256"],
            "SHA-256 mismatch: " + source["url"])
    lines = [line.strip() for line in raw.decode("utf-8").splitlines()
             if line.strip() and not line.lstrip().startswith("#")]
    n, m = map(int, lines[0].split()[:2])
    data = np.zeros((n, m), dtype=np.int64)
    seen = set()
    terminated = False
    for line in lines[1:]:
        i, j, q = line.split()
        i, j = int(i), int(j)
        if i == j == 0:
            require(Fraction(q) == 0, "invalid SMS terminator")
            terminated = True
            break
        require(1 <= i <= n and 1 <= j <= m, "SMS index out of range")
        require((i, j) not in seen, "duplicate SMS index")
        seen.add((i, j))
        v = Fraction(q) * denominator
        require(v.denominator == 1, "wrong factor denominator")
        data[i-1, j-1] = int(v)
    require(terminated, "missing SMS terminator")
    return data


def lean_table(path):
    source = path.read_text()
    chunks = re.findall(r"private def tableChunk(\d+) : Array Int :=\s*#\[([^\]]+)\]", source)
    if chunks:
        require([int(k) for k, _ in chunks] == list(range(48)), "chunk order")
        return np.array([int(x) for _, chunk in chunks
                         for x in re.findall(r"-?\d+", chunk)]).reshape(48, 3, 16)
    match = re.search(r"def dps48Table : Array Int := #\[([^\]]+)\]", source)
    require(match is not None, "missing DPS48 table")
    return np.array(list(map(int, re.findall(r"-?\d+", match.group(1))))).reshape(48, 3, 16)


def main():
    specs = [x for x in json.loads((ROOT/"inputs.json").read_text())
             if x["name"] in ("DPS48", "DPS48-accurate")]
    paths = {
        "DPS48": "lean/Brent/Paper2/Data/DPS48.lean",
        "DPS48-accurate": "lean/Brent/Paper2/Early/Catalogue18/accurate/Data.lean",
    }
    with np.load(ROOT/"inputs.npz", allow_pickle=False) as stored, \
         np.load(ROOT/"scan-inputs.npz", allow_pickle=False) as scan:
        for spec in specs:
            name = spec["name"]
            a, b, c = [read_sms(source, den) for source, den in
                       zip(spec["sources"], spec["factor_denominators"])]
            require(a.shape == b.shape == (48, 16) and c.shape == (16, 48), "SMS shape")
            table = np.stack((a, b, c.T), axis=1)
            require(np.array_equal(table, stored[name]), "original NPZ mismatch")
            require(np.array_equal(table, scan["rational" if name == "DPS48" else "accurate"]),
                    "scan NPZ mismatch")
            require(np.array_equal(table, lean_table(REPO/paths[name])), "Lean table mismatch")
            print(json.dumps({"name": name, "sha256_files": 3, "coefficients": int(table.size),
                              "matches": ["inputs.npz", "scan-inputs.npz", paths[name]]}))


if __name__ == "__main__":
    main()
