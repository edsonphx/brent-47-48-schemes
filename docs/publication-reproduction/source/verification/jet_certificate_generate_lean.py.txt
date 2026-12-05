"""Deterministic data-only generator for the independent JET_CERTIFICATE certificate.

No Lean invocation, no CI, and no trusted arithmetic conclusion.  The default
input is the original NPZ archive; --reconstruct independently runs the
existing modular candidate generator and compares every logical array entry.
Lean checks the resulting integer tensor identities separately.

NPZ arrays are interpreted in logical row order (not storage order);
the quadratic correction is the negative archived preimage.  The cubic
through sextic rows are the lexicographic combinations_with_replacement
rows of regenerate_dps48_jets.py.
"""
import argparse
import hashlib
import io
import os
import tempfile
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
DEFAULT_OUTPUT = ROOT.parent / "lean/Brent/Paper2/JetCertificate"
ROWS = 128
CHUNK = 384
COUNTS = {2: 55, 3: 220, 4: 715, 5: 2002, 6: 5005}
HEIGHTS = {2: 528, 3: 8728, 4: 106296, 5: 3290464, 6: 59573888}
WIDTHS = {2: 12, 3: 16, 4: 20, 5: 24, 6: 28}
NAMES = {3: "cubic", 4: "quartic", 5: "quintic", 6: "sextic"}
BLOBS = {
    "rational-DPS48.npz": "4da1db440451524e82192d77f0eaf3348f9c8ec4",
    "dps48-jets-Q.npz": "c34765cbf8e266d30bd6c290db640836831e4dec",
}


def authenticated_archive(filename):
    data = (ROOT / filename).read_bytes()
    digest = hashlib.sha1(b"blob " + str(len(data)).encode() + bytes([0]) + data).hexdigest()
    if digest != BLOBS[filename]:
        raise ValueError(f"{filename} blob {digest} differs from {BLOBS[filename]}")
    return io.BytesIO(data)


def quadratic_correction(a):
    if a.shape != (COUNTS[2], 2304) or a.dtype.kind not in ("i", "u"):
        raise ValueError("invalid quadratic preimage shape or dtype")
    # Check the actual source coefficients before any cast or negation.
    lo, hi = int(a.min()), int(a.max())
    if not -(1 << 63) < lo <= hi < (1 << 63):
        raise ValueError("unsafe quadratic preimage conversion or negation")
    return -a.astype(np.int64, copy=False)


def pack(values, width):
    # Nonnegative zigzag digits, least significant coordinate first.
    # This is storage only, NOT an arithmetic carry-free evaluation.
    digits = []
    for value in values:
        x = int(value)
        digit = 2*x if x >= 0 else -2*x-1
        if not 0 <= digit < 2**width:
            raise ValueError("coefficient exceeds storage width")
        digits.append(f"{digit:0{width//4}x}")
    return "0x" + ("".join(reversed(digits)).lstrip("0") or "0")


def block_name(degree, block):
    return f"BlockD{degree:02d}B{block:03d}"


def block_source(degree, block, array):
    name = block_name(degree, block)
    start = block*ROWS
    end = min(start+ROWS, len(array))
    source = ("/-! JET_CERTIFICATE independent archive data. Degree "
              f"{degree}, logical rows [{start},{end}).\n"
              "Source: verification/"
              f"{'rational-DPS48.npz' if degree == 2 else 'dps48-jets-Q.npz'}\n"
              "Git blob " + BLOBS['rational-DPS48.npz' if degree == 2 else 'dps48-jets-Q.npz'] +
              ".\nUntrusted signed coefficient storage, checked by the separate residual certificate. -/\n"
              "namespace Brent.Paper2.JetCertificate.Data\n"
              "set_option maxRecDepth 1000000\n"
              f"def {name} : Array (Array Nat) := #[\n")
    lines = []
    for row in array[start:end]:
        words = [pack(row[j:j+CHUNK], WIDTHS[degree]) for j in range(0, 2304, CHUNK)]
        lines.append("  #[" + ", ".join(words) + "]")
    return source + ",\n".join(lines) + "\n]\nend Brent.Paper2.JetCertificate.Data\n"


def index_source():
    names = [(d, b, block_name(d, b)) for d, n in COUNTS.items()
             for b in range((n+ROWS-1)//ROWS)]
    imports = "\n".join(f"import Brent.Paper2.JetCertificate.Data.{name}" for _, _, name in names)
    cases = "\n".join(f"  | {d}, {b} => Data.{name}" for d, b, name in names)
    return imports + """

/-! Original higher coefficients in compact signed radix storage.
No arithmetic correctness is inferred from archive provenance. -/
namespace Brent.Paper2.JetCertificate

def archiveBlock : Nat → Nat → Array (Array Nat)
""" + cases + """
  | _, _ => #[]

def storageWidth (d : Nat) : Nat :=
  match d with
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | _ => 1

def archiveWord (d row chunk : Nat) : Nat :=
  ((archiveBlock d (row/128)).getD (row%128) #[]).getD chunk 0

def archiveDigit (d row x : Nat) : Nat :=
  ((archiveWord d row (x/384)) >>> (storageWidth d * (x%384))) %
    (2 ^ storageWidth d)

def decodeSigned (n : Nat) : Int :=
  if n%2 = 0 then Int.ofNat (n/2) else -Int.ofNat (n/2+1)

def archiveCoeff (d row x : Nat) : Int := decodeSigned (archiveDigit d row x)

end Brent.Paper2.JetCertificate
"""


def write_or_check(path, content, check):
    # Byte-exact comparison: newline conversion must not hide a changed
    # generated source file. Never truncate an existing matching block.
    expected = content.encode("utf-8")
    if check:
        if not path.is_file():
            raise ValueError(f"missing generated source: {path}")
        if path.read_bytes() != expected:
            raise ValueError(f"generated source differs: {path}")
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        if path.read_bytes() != expected:
            raise ValueError(f"refusing to replace different generated source: {path}")
        return

    # Publish a complete new block atomically, without overwriting a
    # different block installed concurrently by another generator.
    tmp = None
    try:
        with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as out:
            tmp = Path(out.name)
            out.write(expected)
        try:
            os.link(tmp, path)
        except FileExistsError:
            if path.read_bytes() != expected:
                raise ValueError(f"concurrent generated source differs: {path}")
    finally:
        if tmp is not None:
            tmp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=DEFAULT_OUTPUT)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--reconstruct", action="store_true")
    args = parser.parse_args()
    with np.load(authenticated_archive("rational-DPS48.npz"), allow_pickle=False) as a:
        den = a["denominators"]
        if den.shape != (COUNTS[2],) or den.dtype.kind not in ("i", "u") or not np.all(den == 1):
            raise ValueError("invalid or nonintegral quadratic preimage denominators")
        arrays = {2: quadratic_correction(a["preimages"])}
    with np.load(authenticated_archive("dps48-jets-Q.npz"), allow_pickle=False) as a:
        arrays.update({d: a[name] for d, name in NAMES.items()})
    if args.reconstruct:
        from regenerate_dps48_jets import reconstruct
        rebuilt = reconstruct()
        for d, name in NAMES.items():
            if not np.array_equal(rebuilt[name], arrays[d]):
                raise ValueError(f"independent reconstruction differs at degree {d}")
    for d, array in arrays.items():
        if array.shape != (COUNTS[d], 2304):
            raise ValueError(f"wrong shape at degree {d}: {array.shape}")
        if array.dtype.kind not in ("i", "u"):
            raise ValueError(f"noninteger coefficient dtype at degree {d}: {array.dtype}")
        # Convert the extrema individually, avoiding signed int64 abs overflow.
        height = max(abs(int(array.min())), abs(int(array.max())))
        if height != HEIGHTS[d]:
            raise ValueError(f"unexpected coefficient height at degree {d}")
    # Validate all input arrays before writing even the first source block.
    for d, array in arrays.items():
        for b in range((len(array)+ROWS-1)//ROWS):
            write_or_check(args.output_dir/"Data"/(block_name(d,b)+".lean"),
                           block_source(d,b,array), args.check)
    write_or_check(args.output_dir/"ArchiveData.lean", index_source(), args.check)
    print("JET_CERTIFICATE candidate data", "match" if args.check else "generated",
          "the source archives. No Lean proof receipt is implied.")


if __name__ == "__main__":
    main()
