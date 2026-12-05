#!/usr/bin/env python3
"""Compare all eight original publication input arrays to active Lean literals.

This checks coefficient correspondence, not tensor identities, the original
minor selection, or kernel acceptance. No Lean or archived verifier runs.
"""
import argparse
import hashlib
import io
import json
from pathlib import Path
import re
from zipfile import ZipFile
import numpy as np

BUNDLE = "ae3efdd034d3ead6f5f632f2a5f6ced05bc2a12670dba865385fac7b91a41992"
INPUT = "3d7c3806d7b25d5896e4a8b66362c0a6992fef239fe9520ed102c8188c0bcf01"
CHART = "c91245af67bcd2ed971f365d43565d383d6e248e68ea376487b3ac2731f6efbc"
BASE = "lean/Brent/Paper2/"
NAMES = ("AT47", "KM47", "C3", "C4", "C5", "DPS48", "DPS48-accurate", "Gamma47-B")

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def ints(text):
    fields = [v.strip() for v in text.split(",")]
    require(all(re.fullmatch(r"-?\d+", v) for v in fields), "nonliteral integer")
    return [int(v) for v in fields]

def read_table(root, name):
    if name != "DPS48-accurate":
        path = BASE + "Data/" + name.replace("-", "") + ".lean"
        raw = (root / path).read_bytes()
        matches = re.findall(r"def \w+Table : Array Int :=\s*#\[([^\]]+)\]", raw.decode())
        require(len(matches) == 1, "literal inventory: " + path)
        return path, raw, ints(matches[0])
    path = BASE + "Early/Catalogue18/accurate/Data.lean"
    raw = (root / path).read_bytes()
    text = raw.decode()
    chunks = re.findall(r"private def tableChunk(\d+) : Array Int :=\s*#\[([^\]]+)\]", text)
    require(len(chunks) == 48 and [int(i) for i, _ in chunks] == list(range(48)), "chunk inventory")
    matches = re.findall(r"(?m)^def table : Array Int :=\s*([\s\S]*?)\n\ndef ", text)
    require(len(matches) == 1, "missing table assembly")
    order = [int(i) for i in re.findall(r"tableChunk(\d+)", matches[0])]
    require(order == list(range(48)), "table assembly order")
    require(re.fullmatch(r"[\s()+]*", re.sub(r"tableChunk\d+", "", matches[0])),
            "non-concatenation table assembly")
    values = [ints(s) for _, s in chunks]
    require(all(len(v) == 48 for v in values), "chunk width")
    return path, raw, [n for v in values for n in v]

def verify(bundle, root):
    with bundle.open("rb") as f:
        require(hashlib.file_digest(f, "sha256").hexdigest() == BUNDLE, "bundle hash")
    with ZipFile(bundle) as z:
        names = z.namelist()
        def member(name, pin):
            require(names.count(name) == 1, "member inventory: " + name)
            raw = z.read(name)
            require(digest(raw) == pin, "member hash: " + name)
            return raw
        original = member("inputs.npz", INPUT)
        require(original == member("integral/inputs.npz", INPUT), "integral point mismatch")
        chart = json.loads(member("integral/chart.json", CHART))
    require(original == (root / "verification/inputs.npz").read_bytes(), "checkout NPZ differs")
    require(chart["point_sha256"] == INPUT and chart["point_scale"] == 16
            and chart["prime"] == 3 and chart["rank"] == 2153
            and chart["determinant_mod3"] == 2, "original integral metadata")
    eq, dep, free = (chart[k] for k in ("selected_equations", "dependent_coordinates", "free_coordinates"))
    require(len(eq) == len(set(eq)) == 2153 and all(type(x) is int and 0 <= x < 4096 for x in eq),
            "original equation index inventory")
    require(len(dep) == 2153 and len(free) == 151
            and all(type(x) is int for x in dep + free)
            and sorted(dep + free) == list(range(2304)), "original coordinate partition")
    rows = []
    with np.load(io.BytesIO(original), allow_pickle=False) as data:
        require(len(data.files) == 8 and set(data.files) == set(NAMES), "NPZ key inventory")
        for name in NAMES:
            n = 48 if name.startswith("DPS48") else 47
            arr = data[name]
            require(arr.shape == (n, 3, 16) and arr.dtype.kind == "i" and arr.dtype.itemsize == 8,
                    "array shape/dtype: " + name)
            path, raw, values = read_table(root, name)
            require(len(values) == n * 48 and values == arr.ravel(order="C").tolist(),
                    "coefficient mismatch: " + name)
            rows.append({"name": name, "path": path, "git_blob": blob(raw),
                         "coordinates": len(values),
                         "canonical_i64le_sha256": digest(arr.astype("<i8").tobytes(order="C"))})
    return {"scope": "eight original arrays and integral source-point identity; historical chart index inventory only",
            "bundle_sha256": BUNDLE, "input_sha256": INPUT, "input_git_blob": blob(original),
            "chart_sha256": CHART, "original_equation_indices": len(eq),
            "original_dependent_indices": len(dep), "original_free_indices": len(free),
            "tables": rows, "coordinates": sum(x["coordinates"] for x in rows),
            "mismatches": 0, "lean_kernel_receipt": False}

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("bundle", type=Path)
    p.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    a = p.parse_args()
    print(json.dumps(verify(a.bundle, a.root), indent=2))
