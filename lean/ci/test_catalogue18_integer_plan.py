#!/usr/bin/env python3
"""Regression tests for the staged integer generator, against the real repository.

Run explicitly; this does not change or bypass any production CI trust gate.
Lean compilation of the staged files remains an independent requirement.
"""
from fractions import Fraction
import json
from math import lcm
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from test_catalogue18_cronos import (
    ROOT, npz_int64, table_chunks, packed_rows, unpack, witness, replay
)

CAT = Path("lean/Brent/Paper2/Early/Catalogue18")
GEN = ROOT / "lean/ci/generate_catalogue18_integer.mjs"
OWNED = {
    "accurate", "accurate_262", "accurate_262_16ALT_composed",
    "accurate_262_47ALT_composed", "accurate_ALT_composed",
    "canonical", "canonical_ALT_composed", "rational",
    "rational_ALT_composed", "sparse", "sparse_ALT_composed",
}


def key_for(name):
    return re.sub(r"_(16|47)ALT_composed$", r"-\1ALT-composed",
                  name.replace("_ALT_composed", "-ALT-composed"))


def read_source(name):
    main = (ROOT / CAT / f"{name}.lean").read_text(encoding="utf-8")
    data = ROOT / CAT / name / "Data.lean"
    source = data.read_text(encoding="utf-8") if data.exists() else main
    return main, source


def original_core(name):
    main, source = read_source(name)
    start = source.index("private def tableChunk0")
    if source != main:
        stop = source.index("\ndef cronosPackedRows")
    elif "\ntheorem cronosTable_parent" in source:
        stop = source.index("\ntheorem cronosTable_parent")
    else:
        stop = source.index("set_option maxHeartbeats 0 in\n"
                            "set_option maxRecDepth 1000000 in\n"
                            "theorem gauge_entries")
    return source[start:stop].rstrip()


def stage_command(out, *flags, check=True):
    return subprocess.run(["node", str(GEN), "--out", str(out), *flags],
                          cwd=ROOT, check=check, capture_output=True, text=True)


class IntegerPlanTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.temp.cleanup)
        cls.stage = Path(cls.temp.name) / "all"
        stage_command(cls.stage, "--all")
        cls.manifest = json.loads((cls.stage / "cronos-integer-manifest.json").read_text())
        cls.entries = {e["entry"]: e for e in cls.manifest["entries"]}
        cls.maps = json.loads((ROOT / "verification/dps48-catalogue-maps.json").read_text())

    def test_full_coverage_and_no_protected_modules(self):
        self.assertEqual(set(self.entries), OWNED)
        self.assertEqual(len(self.manifest["entries"]), 11)
        self.assertEqual(self.manifest["scalarChecks"], 25344)
        self.assertEqual(self.manifest["independentGaugeProofs"], 240)
        self.assertEqual(self.manifest["aliases"], 6)
        self.assertTrue(all(e["checks"] == 2304 for e in self.entries.values()))
        files = list((self.stage / CAT).rglob("*.lean"))
        self.assertEqual(len(files), 46)
        for p in files:
            top = p.relative_to(self.stage / CAT).parts[0]
            self.assertTrue(top in OWNED or
                            top.removesuffix(".lean") in OWNED, p)
        for name in OWNED:
            e = self.entries[name]
            blocks = sorted((self.stage / CAT / name).glob("Block*.lean"))
            if e["parent"]:
                self.assertEqual(blocks, [])
            else:
                ids = []
                for p in blocks:
                    pairs = re.findall(r"^private theorem cronosIntGauge(\d+) : CronosGaugeZ (\d+) := by$",
                                       p.read_text(), re.M)
                    self.assertTrue(all(a == b for a, b in pairs))
                    self.assertLessEqual(len(pairs), 8)
                    ids.extend(int(a) for a, _ in pairs)
                self.assertEqual(sorted(ids), list(range(48)))
                self.assertEqual(len(blocks), 6)

    def test_actual_npz_tables_and_map_bindings(self):
        a = npz_int64(ROOT / "verification/inputs.npz", "DPS48")
        dps = (ROOT / "lean/Brent/Paper2/Data/DPS48.lean").read_text()
        literal = re.search(r"def dps48Table : Array Int :=\s*#\[([^\]]+)\]", dps)
        self.assertIsNotNone(literal)
        self.assertEqual(a, [int(x) for x in literal.group(1).split(",")])
        self.assertEqual(a, unpack(packed_rows(
            (ROOT / CAT / "PackedTable.lean").read_text(), "dps48PackedRows")))
        for name, e in self.entries.items():
            with self.subTest(entry=name):
                _, original = read_source(name)
                key = key_for(name)
                b = npz_int64(ROOT / "verification/scan-inputs.npz", key)
                self.assertEqual(b, [x for row in table_chunks(original) for x in row])
                g, perm, scale = witness(original)
                cert = self.maps[key]
                self.assertEqual(g, cert["vertex_matrices"])
                self.assertEqual(perm, cert["term_permutation"])
                self.assertEqual(scale, [[Fraction(v) for v in row] for row in cert["scalars"]])
                d = lcm(*(v.denominator for row in scale for v in row))
                self.assertEqual(int(e["denominator"]), d)
                self.assertEqual(cert["order"], [(e["rotation"] + i) % 3 for i in range(3)])
                # Independent Python integer replay (four is a valid common
                # denominator for every currently owned table).
                self.assertEqual(replay(a, b, g, perm, scale, e["rotation"]), 2304)
                if not e["parent"]:
                    staged = (self.stage / CAT / name / "Data.lean").read_text()
                    self.assertEqual(unpack(packed_rows(staged, "cronosPackedRows")), b)
                    mu = re.search(r"def cronosMu : Fin 48 → Fin 3 → Int :=(.*?)"
                                   r"\nset_option maxHeartbeats 0 in", staged, re.S)
                    self.assertIsNotNone(mu)
                    values = [[int(x) for x in row.split(",")] for row in
                              re.findall(r"!\[([^\[\]]+)\]", mu.group(1))]
                    self.assertEqual(e["certificateDenominator"], 4)
                    self.assertEqual(values, [[int(4*v) for v in row] for row in scale])

    def test_exact_original_definitions_and_theorem_types(self):
        for name, e in self.entries.items():
            with self.subTest(entry=name):
                original, _ = read_source(name)
                staged = (self.stage / CAT / f"{name}.lean").read_text()
                sig = re.search(r"theorem gauge_entries :[\s\S]*?(?= := by)", original)
                self.assertIsNotNone(sig)
                self.assertIn(sig.group(0) + " := by", staged)
                self.assertTrue(staged.endswith(original[original.index("\ntheorem raw :"):]))
                if e["parent"]:
                    source = staged
                    end = source.index("\ntheorem cronosTable_parent")
                    self.assertEqual(original_core(name), original_core(e["parent"]))
                else:
                    source = (self.stage / CAT / name / "Data.lean").read_text()
                    end = source.index("\ndef cronosPackedRows")
                start = source.index("private def tableChunk0")
                self.assertEqual(source[start:end].rstrip(), original_core(name))

    def test_kernel_binding_and_variant_reuse(self):
        for name, e in self.entries.items():
            with self.subTest(entry=name):
                main = (self.stage / CAT / f"{name}.lean").read_text()
                if e["parent"]:
                    parent = e["parent"]
                    for lemma, term in [("Table", "table"), ("G", "G"),
                                        ("Perm", "perm"), ("Scale", "scale")]:
                        self.assertIn(f"theorem cronos{lemma}_parent : {term} = "
                                      f"{parent}.{term} := by rfl", main)
                    self.assertIn(f"using {parent}.gauge_entries", main)
                else:
                    data = (self.stage / CAT / name / "Data.lean").read_text()
                    for expected in [
                        "theorem cronos_table_binding : table = unpackTable cronosPackedRows",
                        "G m i j = (cronosGZ m i j : ℚ)",
                        "scale s m = (cronosMu s m : ℚ) / 4",
                        "atlasPackedCycInt cronosPackedRows (perm s) m",
                        "import Brent.Paper2.Early.Catalogue18.AtlasIntegerGauge",
                    ]:
                        self.assertIn(expected, data)
                    self.assertIn("atlasPackedGaugeSound", data)
                    self.assertIn("dps48Table_eq_unpackTable, cronos_table_binding", data)
        for p in (self.stage / CAT).rglob("*.lean"):
            self.assertNotRegex(p.read_text(),
                                r"\b(?:sorry|admit|sorryAx|axiom|unsafe|native_decide)\b",
                                str(p))

    def test_reproducible_stage_and_mutation_detection(self):
        stage_command(self.stage, "--all", "--check")
        for generated in (self.stage / CAT).rglob("*.lean"):
            relative = generated.relative_to(self.stage)
            self.assertEqual((ROOT / relative).read_bytes(), generated.read_bytes(), str(relative))
        with tempfile.TemporaryDirectory() as work:
            p = Path(work) / "pilot"
            stage_command(p, "--entry", "sparse", "--block-size", "7")
            stage_command(p, "--entry", "sparse", "--block-size", "7", "--check")
            data = p / CAT / "sparse/Data.lean"
            original = data.read_text()
            mutated = original.replace("def cronosMu : Fin 48",
                                       "def cronosMuCorrupt : Fin 48", 1)
            self.assertNotEqual(mutated, original)
            data.write_text(mutated)
            self.assertNotEqual(stage_command(p, "--entry", "sparse", "--block-size",
                                             "7", "--check", check=False).returncode, 0)
            data.write_text(original)
            stale = p / CAT / "sparse/Block99.lean"
            stale.write_text("-- stale\n")
            self.assertNotEqual(stage_command(p, "--entry", "sparse", "--block-size",
                                             "7", "--check", check=False).returncode, 0)
            stale.unlink()
            stage_command(p, "--entry", "sparse", "--block-size", "7", "--check")

    def test_no_dedup_and_scope_guard(self):
        with tempfile.TemporaryDirectory() as work:
            p = Path(work) / "all-independent"
            stage_command(p, "--all", "--no-deduplicate")
            report = json.loads((p / "cronos-integer-manifest.json").read_text())
            self.assertEqual(report["independentGaugeProofs"], 528)
            self.assertEqual(report["aliases"], 0)
            for protected in ("T201", "T202", "T204", "Moran_Schwartz_Yuan"):
                self.assertNotEqual(stage_command(Path(work) / protected, "--entry",
                                                 protected, check=False).returncode, 0)
            self.assertNotEqual(stage_command(ROOT / "lean", "--entry", "sparse",
                                             check=False).returncode, 0)


if __name__ == "__main__":
    unittest.main()
