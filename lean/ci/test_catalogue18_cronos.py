#!/usr/bin/env python3
"""CRONOS regression gate. Python replay is diagnostic; Lean proves the theorems."""
import ast
from fractions import Fraction
import json
from pathlib import Path
import re
import struct
import sys
import unittest
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import generate_catalogue18_cronos as gen

ROOT = gen.ROOT
DATA = gen.CATALOGUE / "sparse/Data.lean"
PACKED = gen.CATALOGUE / "PackedTable.lean"


def npz_int64(path, key):
    with zipfile.ZipFile(path) as archive:
        binary = archive.read(f"{key}.npy")
    if binary[:6] != b"\x93NUMPY":
        raise ValueError("invalid NPY magic")
    if binary[6] == 1:
        start, header_size = 10, struct.unpack_from("<H", binary, 8)[0]
    elif binary[6] in (2, 3):
        start, header_size = 12, struct.unpack_from("<I", binary, 8)[0]
    else:
        raise ValueError("unsupported NPY version")
    info = ast.literal_eval(binary[start:start + header_size].decode("latin1"))
    if info["descr"] not in ("<i8", "=i8") or info["fortran_order"]:
        raise ValueError("expected contiguous little-endian int64")
    if tuple(info["shape"]) not in ((48, 3, 16), (48, 3, 4, 4)):
        raise ValueError("unexpected tensor shape")
    payload = binary[start + header_size:]
    if len(payload) != 2304 * 8:
        raise ValueError("unexpected data length")
    return [entry[0] for entry in struct.iter_unpack("<q", payload)]


def table_chunks(source):
    chunks = re.findall(r"^private def tableChunk(\d+) : Array Int :=\s*#\[([^\]]+)\]",
                        source, re.MULTILINE)
    if [int(index) for index, _ in chunks] != list(range(48)):
        raise ValueError("incomplete or reordered source chunks")
    rows = [[int(token.strip()) for token in body.split(",")] for _, body in chunks]
    if any(len(row) != 48 or any(not -128 <= x <= 127 for x in row) for row in rows):
        raise ValueError("invalid signed-byte source row")
    return rows


def pack(row):
    if len(row) != 48 or any(not -128 <= x <= 127 for x in row):
        raise ValueError("invalid pack row")
    return sum((x + 128) << (8 * j) for j, x in enumerate(row))


def packed_rows(source, name):
    match = re.search(r"\bdef " + re.escape(name) + r" : Array Nat :=\s*#\[([^\]]+)\]",
                      source)
    if match is None:
        raise ValueError(f"missing {name}")
    values = [int(x.strip()) for x in match.group(1).split(",")]
    if len(values) != 48:
        raise ValueError("expected 48 packed rows")
    return values


def unpack(rows):
    return [((v >> (8 * j)) & 255) - 128 for v in rows for j in range(48)]


def witness(source):
    matrices = re.search(r"\ndef G : Fin 3 → M :=(.*?)\ndef Gi", source, re.S)
    permutation = re.search(r"\ndef perm : Fin 48 → Fin 48 :=\s*!\[([^\]]+)\]", source)
    scales = re.search(r"\ndef scale : Fin 48 → Fin 3 → ℚ :=\s*!\[(.*?)\]\s*\ntheorem left_entries", source, re.S)
    if any(m is None for m in (matrices, permutation, scales)):
        raise ValueError("missing source witness")
    g = [[[int(v.strip()) for v in row.split(",")] for row in block.split(";")]
         for block in re.findall(r"!!\[([^\]]+)\]", matrices.group(1))]
    perm = [int(x) for x in permutation.group(1).split(",")]
    scale = [[Fraction(x.strip().strip("()")) for x in row.split(",")]
             for row in re.findall(r"!\[([^\[\]]+)\]", scales.group(1))]
    if len(g) != 3 or any(len(m) != 4 or any(len(row) != 4 for row in m) for m in g):
        raise ValueError("invalid integral gauge")
    if sorted(perm) != list(range(48)) or len(scale) != 48 or any(len(x) != 3 for x in scale):
        raise ValueError("invalid source permutation/scales")
    return g, perm, scale


def entry(table, s, mode, i, j):
    offset = 4*j + i if mode == 2 else 4*i + j
    return table[48*s + 16*mode + offset]


def replay(a, b, g, perm, scale, r):
    count = 0
    for s in range(48):
        for m in range(3):
            mu = 4 * scale[s][m]
            if mu.denominator != 1:
                raise ValueError("four does not clear a denominator")
            for i in range(4):
                for j in range(4):
                    lhs = int(mu) * sum(g[m][i][k] * entry(a, s, (m+r)%3, k, j)
                                        for k in range(4))
                    rhs = 4 * sum(entry(b, perm[s], m, i, k) *
                                  g[(m+1)%3][k][j] for k in range(4))
                    if lhs != rhs:
                        raise AssertionError(f"gauge mismatch at {(s, m, i, j)}")
                    count += 1
    return count


class CronosRegression(unittest.TestCase):
    def test_reproducibility_and_coverage(self):
        out = gen.generate()
        self.assertEqual(gen.check(out), [])
        self.assertEqual(len(out), 7)
        blocks = [body for path, body in out.items() if path.name.startswith("Block")]
        ids = [int(x) for body in blocks for x in re.findall(r"theorem cronosGauge(\d+)\b", body)]
        self.assertEqual(sorted(ids), list(range(48)))
        self.assertTrue(all(len(re.findall(r"theorem cronosGauge\d+\b", b)) <= 8 for b in blocks))

    def test_original_theorems_and_prohibited_axioms(self):
        main = (gen.CATALOGUE / "sparse.lean").read_text()
        self.assertIn(gen.gauge_signature(1) + " := by", main)
        self.assertIn("theorem raw : RawEquivalent (cycRaw dps48Table) (cycRaw table) 1 (4 / 16)", main)
        self.assertIn("theorem equivalent :\n    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw table) 4) 1 1", main)
        for body in gen.generate().values():
            self.assertNotRegex(body, r"\b(?:sorry|admit|sorryAx|axiom|unsafe|native_decide)\b")

    def test_authoritative_table_binding(self):
        source = DATA.read_text()
        chunks = table_chunks(source)
        self.assertEqual([x for row in chunks for x in row],
                         npz_int64(ROOT / "verification/scan-inputs.npz", "sparse"))
        self.assertEqual(packed_rows(source, "cronosPackedRows"),
                         [pack(row) for row in chunks])
        self.assertIn("theorem cronos_table_binding : table = unpackTable cronosPackedRows", source)
        self.assertEqual(unpack(packed_rows(PACKED.read_text(), "dps48PackedRows")),
                         npz_int64(ROOT / "verification/inputs.npz", "DPS48"))

    def test_map_binding_and_integer_replay(self):
        g, perm, scales = witness(DATA.read_text())
        cert = json.loads((ROOT / "verification/dps48-catalogue-maps.json").read_text())["sparse"]
        self.assertEqual(g, cert["vertex_matrices"])
        self.assertEqual(perm, cert["term_permutation"])
        self.assertEqual(scales, [[Fraction(v) for v in row] for row in cert["scalars"]])
        self.assertEqual(cert["order"], [1, 2, 0])
        self.assertEqual(replay(npz_int64(ROOT / "verification/inputs.npz", "DPS48"),
                                npz_int64(ROOT / "verification/scan-inputs.npz", "sparse"),
                                g, perm, scales, gen.rotation()), 2304)

    def test_mutation_is_detected(self):
        rows = [[0]*48 for _ in range(48)]
        encoded = [pack(row) for row in rows]
        self.assertEqual(unpack(encoded), [0]*2304)
        corrupt = list(encoded)
        corrupt[11] ^= 1
        self.assertNotEqual(unpack(corrupt), [0]*2304)


if __name__ == "__main__":
    unittest.main()
