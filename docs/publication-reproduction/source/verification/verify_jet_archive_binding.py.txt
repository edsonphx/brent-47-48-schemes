#!/usr/bin/env python3
"""Read the committed Lean jet literals and compare with the original NPZ bytes.

Independent of the Lean data writer and its packing algorithm. No Lean,
CI, cloud, or external proof oracle is invoked. The receipt is evidence of
literal correspondence only, not a proof of the Brent equations or an
independent reconstruction of the higher jets.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

import numpy as np


ROOT = Path(__file__).resolve().parent.parent
DATA = "lean/Brent/Paper2/JetCertificate"
WIDTH = 2304
CHUNK = 384
ROWS = 128
COUNTS = {2: 55, 3: 220, 4: 715, 5: 2002, 6: 5005}
BITS = {2: 12, 3: 16, 4: 20, 5: 24, 6: 28}
KEYS = {3: "cubic", 4: "quartic", 5: "quintic", 6: "sextic"}
BLOBS = {
    "verification/inputs.npz": "b00224274744026baf7c77c0269a24f91e623108",
    "verification/rational-DPS48.npz": "4da1db440451524e82192d77f0eaf3348f9c8ec4",
    "verification/dps48-jets-Q.npz": "c34765cbf8e266d30bd6c290db640836831e4dec",
}
INT_TOKEN = re.compile(r"(?:-?[0-9]+|Int\.negSucc\s+[0-9]+)\Z")
HEX_TOKEN = re.compile(r"0x[0-9a-fA-F]+\Z")


def need(ok, message):
    if not ok:
        raise ValueError(message)


def authenticated_bytes(root, path, manifest):
    raw = (root / path).read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    if path in BLOBS:
        need(blob == BLOBS[path], f"{path}: unexpected original Git blob {blob}")
    manifest[path] = {
        "bytes": len(raw), "git_blob": blob,
        "sha256": hashlib.sha256(raw).hexdigest(),
    }
    return raw


def source_text(root, path, manifest):
    return authenticated_bytes(root, path, manifest).decode("utf-8")


def ints(body):
    values = []
    for item in body.split(","):
        item = item.strip()
        need(INT_TOKEN.fullmatch(item), f"invalid integer literal: {item[:80]}")
        if item.startswith("Int.negSucc"):
            values.append(-1 - int(item.split()[-1]))
        else:
            values.append(int(item))
    return values


def one_capture(pattern, text, label, flags=0):
    found = re.findall(pattern, text, flags)
    need(len(found) == 1, f"{label}: expected exactly one matching declaration")
    return found[0]


def normalized(s):
    return re.sub(r"\s+", "", s)


def contains_code(text, fragment, label):
    # Exact code fragment, independent of whitespace. No evaluation.
    need(normalized(fragment) in normalized(text), f"{label}: accessor changed")


def signed_array(a, shape, label):
    need(a.shape == shape, f"{label}: unexpected shape {a.shape}")
    need(a.dtype.kind in "iu", f"{label}: expected integer array")
    lo, hi = int(a.min()), int(a.max())
    need(-(1 << 63) < lo <= hi < (1 << 63), f"{label}: unsafe integer conversion")
    return a.astype(np.int64, copy=False)


def same(actual, expected, label):
    need(actual.shape == expected.shape, f"{label}: shape mismatch")
    mismatch = actual != expected
    if mismatch.any():
        # The old argwhere allocated indices for every differing entry.
        # Only the first mismatch is needed for the fail-closed diagnostic.
        at = np.unravel_index(int(mismatch.argmax()), mismatch.shape)
        at = tuple(int(k) for k in at)
        raise ValueError(f"{label}{at}: Lean {actual[at]}, original {expected[at]}")


class Echelon3:
    """Independent dense modular elimination, not the producer's bitplane code."""
    def __init__(self, n):
        self.n = n
        self.pivots = {}

    def insert(self, row):
        a = np.asarray(row, dtype=np.int64).reshape(self.n).copy() % 3
        while True:
            nz = np.flatnonzero(a)
            if not len(nz):
                return False
            k = int(nz[0])
            p = self.pivots.get(k)
            if p is None:
                self.pivots[k] = (a * int(a[k])) % 3
                return True
            a = (a - int(a[k]) * p) % 3


def orbit_rows(point):
    """Differentiate the two term scales and three matrix base changes."""
    for s in range(48):
        for leg in (1, 2):
            d = np.zeros_like(point)
            d[s, 0] = point[s, 0]
            d[s, leg] = -point[s, leg]
            yield d.ravel()
    a, b, c = point.transpose(1, 0, 2).reshape(3, 48, 4, 4)
    z = np.zeros_like(a)
    for group in range(3):
        for i in range(4):
            for j in range(4):
                e = np.zeros((4, 4), dtype=np.int64)
                e[i, j] = 1
                if group == 0:
                    d = (e.T @ a, z, -e @ c)
                elif group == 1:
                    d = (-a @ e.T, e.T @ b, z)
                else:
                    d = (z, -b @ e.T, c @ e)
                yield np.stack(d, axis=1).ravel()


def selected_linear_rows(point, kernel):
    span = Echelon3(WIDTH)
    for row in orbit_rows(point):
        span.insert(row)
    need(len(span.pivots) == 141, "unexpected original orbit rank modulo 3")
    selected = [i for i, row in enumerate(kernel) if span.insert(row)]
    need(len(span.pivots) == 151 and len(selected) == 10,
         "original transverse selection is incomplete")
    return selected, kernel[selected]


def check_constant(root, manifest, point):
    path = "lean/Brent/Paper2/Data/DPS48.lean"
    text = source_text(root, path, manifest)
    body = one_capture(r"\bdef dps48Table\s*:\s*Array Int\s*:=\s*#\[(.*?)\]",
                       text, path, re.S)
    same(np.asarray(ints(body), dtype=np.int64), point.ravel(), path)


def check_linear(root, manifest, selected, rows):
    path = DATA + "/LinearData.lean"
    text = source_text(root, path, manifest)
    numbers = one_capture(r"def archiveRowNumbers\s*:\s*Fin 10\s*→\s*Fin 151\s*:=\s*!\[(.*?)\]",
                          text, path, re.S)
    need(ints(numbers) == selected, "archived linear row numbers disagree")
    contains_code(text, "def linearAt (i : Fin 10) (j : Fin 2304) : Int := match i.val with",
                  path)
    mapping = re.findall(r"^\s*\|\s*(\d+)\s*=>\s*linearAt(\d+)\s+j\s*$", text, re.M)
    need(mapping == [(str(i), str(i)) for i in range(10)], "linear row dispatch changed")
    for i in range(10):
        path = f"{DATA}/LinearChunks/Row{i}.lean"
        text = source_text(root, path, manifest)
        chunks = re.findall(r"private def linear(\d+)Chunk(\d+)\s*:\s*Array Int\s*:=\s*#\[(.*?)\]",
                            text, re.S)
        need([(int(a), int(b)) for a, b, _ in chunks] == [(i, j) for j in range(36)],
             f"{path}: wrong chunk inventory")
        flat = []
        for _, j, body in chunks:
            chunk = ints(body)
            need(len(chunk) == 64, f"{path}: wrong chunk size {j}")
            flat.extend(chunk)
        mapping = re.findall(r"^\s*\|\s*(\d+)\s*=>\s*linear(\d+)Chunk(\d+)\s*$",
                             text, re.M)
        need(mapping == [(str(j), str(i), str(j)) for j in range(36)],
             f"{path}: chunk dispatch changed")
        contains_code(text, f"def linearAt{i} (j : Fin 2304) : Int := let a := match j.val / 64 with",
                      path)
        contains_code(text, "a.getD (j.val % 64) 0", path)
        same(np.asarray(flat, dtype=np.int64), rows[i], path)


def decode_word(word, width, count=CHUNK):
    """Independent inverse: repeated Euclidean quotient/remainder."""
    need(word >= 0 and word.bit_length() <= width * count, "packed word out of range")
    radix = 1 << width
    values = []
    for _ in range(count):
        word, digit = divmod(word, radix)
        values.append(digit // 2 if digit % 2 == 0 else -(digit // 2) - 1)
    need(word == 0, "unconsumed high digits")
    return values


def decode_block(text, name, rows, width):
    body = one_capture(r"\bdef " + re.escape(name) +
                       r"\s*:\s*Array \(Array Nat\)\s*:=\s*#\[(.*?)\n\]",
                       text, name, re.S)
    # Reject anything other than the six hex words in each literal row.
    row_re = re.compile(r"#\[\s*([^\[\]]+)\s*\]")
    row_strings = row_re.findall(body)
    leftovers = row_re.sub("", body)
    need(not leftovers.strip(" \r\n\t,"), f"{name}: nonliteral array content")
    need(len(row_strings) == rows, f"{name}: incorrect row count")
    result = np.empty((rows, WIDTH), dtype=np.int64)
    for i, row in enumerate(row_strings):
        words = [x.strip() for x in row.split(",")]
        need(len(words) == 6 and all(HEX_TOKEN.fullmatch(x) for x in words),
             f"{name}: malformed row {i}")
        for j, word in enumerate(words):
            result[i, j*CHUNK:(j+1)*CHUNK] = decode_word(int(word, 16), width)
    return result


def check_higher(root, manifest, arrays):
    expected = [(d, b, f"BlockD{d:02d}B{b:03d}")
                for d, n in COUNTS.items() for b in range((n+ROWS-1)//ROWS)]
    path = DATA + "/ArchiveData.lean"
    text = source_text(root, path, manifest)
    imports = re.findall(r"^import Brent\.Paper2\.JetCertificate\.Data\.(BlockD\d+B\d+)\s*$", text, re.M)
    need(imports == [name for _, _, name in expected], "archive import inventory changed")
    cases = re.findall(r"^\s*\|\s*(\d+),\s*(\d+)\s*=>\s*Data\.(BlockD\d+B\d+)\s*$", text, re.M)
    need(cases == [(str(d), str(b), name) for d, b, name in expected],
         "archive block dispatch changed")
    widths = re.findall(r"^\s*\|\s*([2-6])\s*=>\s*(\d+)\s*$", text, re.M)
    need(widths == [(str(d), str(w)) for d, w in BITS.items()], "storage widths changed")
    for fragment in (
        "((archiveBlock d (row/128)).getD (row%128) #[]).getD chunk 0",
        "((archiveWord d row (x/384)) >>> (storageWidth d * (x%384))) % (2 ^ storageWidth d)",
        "if n%2 = 0 then Int.ofNat (n/2) else -Int.ofNat (n/2+1)",
        "def archiveCoeff (d row x : Nat) : Int := decodeSigned (archiveDigit d row x)",
    ):
        contains_code(text, fragment, path)
    data_dir = root / DATA / "Data"
    need({p.stem for p in data_dir.glob("BlockD*B*.lean")} ==
         {name for _, _, name in expected}, "unexpected or missing archive block")
    for d, b, name in expected:
        path = f"{DATA}/Data/{name}.lean"
        text = source_text(root, path, manifest)
        start = b * ROWS
        stop = min(start + ROWS, COUNTS[d])
        actual = decode_block(text, name, stop-start, BITS[d])
        same(actual, arrays[d][start:stop], path)
    return len(expected)


def check(root):
    import io

    manifest = {}
    # Open the exact bytes just hashed, not a subsequently changed file.
    raw = {path: authenticated_bytes(root, path, manifest) for path in BLOBS}
    with np.load(io.BytesIO(raw["verification/inputs.npz"]), allow_pickle=False) as a:
        point = signed_array(a["DPS48"], (48, 3, 16), "DPS48")
    with np.load(io.BytesIO(raw["verification/rational-DPS48.npz"]), allow_pickle=False) as a:
        kernel = signed_array(a["kernel"], (151, WIDTH), "kernel")
        denominators = signed_array(a["denominators"], (55,), "denominators")
        need(np.all(denominators == 1), "nonintegral quadratic archive")
        arrays = {2: -signed_array(a["preimages"], (55, WIDTH), "quadratic preimages")}
    with np.load(io.BytesIO(raw["verification/dps48-jets-Q.npz"]), allow_pickle=False) as a:
        arrays.update({d: signed_array(a[key], (COUNTS[d], WIDTH), key)
                       for d, key in KEYS.items()})
    selected, linear = selected_linear_rows(point, kernel)
    check_constant(root, manifest, point)
    check_linear(root, manifest, selected, linear)
    blocks = check_higher(root, manifest, arrays)
    return {
        "scope": "independent literal finite-jet archive correspondence, items 43 and 46",
        "source_binding_complete_for_finite_jet": True,
        "source_files": manifest,
        "constant_coordinates": WIDTH,
        "linear_row_numbers": selected,
        "linear_coordinates": 10*WIDTH,
        "higher_blocks": blocks,
        "higher_coordinates_by_degree": {str(d): n*WIDTH for d, n in COUNTS.items()},
        "total_coordinates": (11+sum(COUNTS.values()))*WIDTH,
        "higher_coefficient_regeneration": False,
        "external_nonlinear_archive_binding": False,
        "lean_kernel_receipt": False,
    }


def self_test():
    # Manually specified base-16 digits, not the producer's packing helper.
    need(decode_word(0xF210, 4, 4) == [0, -1, 1, -8], "signed digit order")
    need(decode_word(0, 12, 3) == [0, 0, 0], "zero padding")
    need(ints("0, Int.negSucc 2, -4, 7") == [0, -3, -4, 7], "integer syntax")
    try:
        decode_word(0x100, 4, 2)
    except ValueError:
        pass
    else:
        raise ValueError("high digit was not rejected")
    e = Echelon3(3)
    need(e.insert([2, 1, 0]), "first pivot")
    need(not e.insert([1, 2, 0]), "dependent row")
    need(e.insert([0, 0, 1]), "second pivot")
    print("Synthetic decoder/elimination checks passed; no source receipt.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root", type=Path, default=ROOT)
    p.add_argument("--receipt", type=Path, help="create a new receipt only after all checks pass")
    p.add_argument("--self-test", action="store_true")
    a = p.parse_args()
    if a.self_test:
        self_test()
        return
    result = check(a.root)
    payload = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if a.receipt:
        with a.receipt.open("x", encoding="utf-8") as out:
            out.write(payload)
    print(payload, end="")


if __name__ == "__main__":
    main()
