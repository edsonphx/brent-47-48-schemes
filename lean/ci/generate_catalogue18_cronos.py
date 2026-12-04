#!/usr/bin/env python3
"""Deterministically regenerate the isolated CRONOS sparse-certificate pilot.

No arithmetic witness is trusted: the generated Lean modules prove their own
bounded equations through the kernel. This generator only emits proposition
and proof scaffolding; the authoritative tables live in sparse/Data.lean and
DPS48. Their bindings are kernel equalities, not Python assertions.

Usage:
    python3 lean/ci/generate_catalogue18_cronos.py --check
    python3 lean/ci/generate_catalogue18_cronos.py --write
"""

import argparse
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
CATALOGUE = ROOT / "lean/Brent/Paper2/Early/Catalogue18"
MAPS = ROOT / "verification/dps48-catalogue-maps.json"
PILOT = "sparse"
NS = f"Brent.Paper2.Early.Catalogue18.{PILOT}"
TERMS = 48
DEFAULT_BLOCK_SIZE = 8


def rotation():
    order = json.loads(MAPS.read_text())[PILOT]["order"]
    if (not isinstance(order, list) or len(order) != 3 or
            not isinstance(order[0], int) or
            order != [(order[0] + i) % 3 for i in range(3)]):
        raise ValueError("map must provide an exact cyclic mode rotation")
    return order[0]


def gauge_signature(r):
    return ("theorem gauge_entries : ∀ s : Fin 48, ∀ m : Fin 3, ∀ i j : Fin 4,\n"
            "    (scale s m • (G m * cycRaw dps48Table s (m + " + str(r) + "))) i j =\n"
            "      (cycRaw table (perm s) m * G (m + 1)) i j")


def bounded_signature(s, r):
    k = f"({s} : Fin 48)"
    return (f"theorem cronosGauge{s} : ∀ m : Fin 3, ∀ i j : Fin 4,\n"
            f"    (scale {k} m • (G m * cycRaw dps48Table {k} (m + {r}))) i j =\n"
            f"      (cycRaw table (perm {k}) m * G (m + 1)) i j")


# These are unchanged public downstream theorems from the original module.
# Tests separately enforce the exact statements, not just theorem names.
ORIGINAL_TAIL = """
theorem raw : RawEquivalent (cycRaw dps48Table) (cycRaw table) 1 (4 / 16) :=
  rawEquivalent_of_gauge _ _ _ _ G Gi (fun m => Matrix.ext (right_entries m))
    (fun m => Matrix.ext (left_entries m)) scale perm perm_injective scale_product
    (fun s m => Matrix.ext (gauge_entries s m))

/-- The rational table `sparse` is equivalent to the rational DPS48 table. -/
theorem equivalent :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw table) 4) 1 1 :=
  rational_of_raw (by norm_num) (by norm_num) raw

end Brent.Paper2.Early.Catalogue18.sparse
"""


def generate(block_size=DEFAULT_BLOCK_SIZE):
    if not 1 <= block_size <= TERMS:
        raise ValueError("block_size must lie in 1..48")
    r = rotation()
    if r != 1:
        raise ValueError("pilot sparse must retain the original rotation 1")
    emitted = {}
    modules = []
    for start in range(0, TERMS, block_size):
        block = start // block_size
        module = f"Block{block}"
        modules.append(module)
        proofs = []
        for s in range(start, min(start + block_size, TERMS)):
            proofs.append(
                "set_option maxHeartbeats 0 in\n"
                "set_option maxRecDepth 1000000 in\n"
                + bounded_signature(s, r) + " := by\n"
                "  simp only [dps48Table_eq_unpackTable, "
                "cronos_table_binding, cycRaw_unpackTable]\n"
                "  decide +kernel\n")
        emitted[CATALOGUE / PILOT / f"{module}.lean"] = (
            f"import {NS}.Data\n\nnamespace {NS}\n"
            "open Brent.Paper2 Brent.Paper2.Early.Catalogue18\n\n"
            + "\n".join(proofs) + f"\nend {NS}\n")
    imports = "".join(f"import {NS}.{m}\n" for m in modules)
    assembly = "\n".join(f"  · exact cronosGauge{s}" for s in range(TERMS))
    emitted[CATALOGUE / f"{PILOT}.lean"] = (
        imports + f"\nnamespace {NS}\n"
        "open Brent.Paper2 Brent.Paper2.Early.Catalogue18\n\n"
        + gauge_signature(r) + " := by\n  intro s\n  fin_cases s\n"
        + assembly + "\n" + ORIGINAL_TAIL)
    return emitted


def check(outputs):
    expected_blocks = {p for p in outputs if p.name.startswith("Block")}
    actual_blocks = set((CATALOGUE / PILOT).glob("Block*.lean"))
    errors = [f"unexpected stale module: {p.relative_to(ROOT)}"
              for p in sorted(actual_blocks - expected_blocks)]
    for path, body in sorted(outputs.items()):
        if not path.exists() or path.read_text() != body:
            errors.append(f"missing or stale: {path.relative_to(ROOT)}")
    return errors


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true")
    group.add_argument("--write", action="store_true")
    parser.add_argument("--block-size", type=int, default=DEFAULT_BLOCK_SIZE)
    args = parser.parse_args(argv)
    output = generate(args.block_size)
    if args.check:
        errors = check(output)
        if errors:
            print("\n".join(errors), file=sys.stderr)
            return 1
        print(f"CRONOS generation deterministic: {len(output)-1} blocks, {TERMS} certificates")
    else:
        for path, body in sorted(output.items()):
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(body)
        print(f"Regenerated {len(output)} CRONOS Lean modules")
    return 0


if __name__ == "__main__":
    sys.exit(main())
