#!/usr/bin/env node
/**
 * Reproduce the 44 closed physical witness/product proof chunks.
 *
 * Run from any directory:
 *   node lean/ci/generate_physical_closed_chunks.mjs --check
 *   node lean/ci/generate_physical_closed_chunks.mjs --self-test
 *   node lean/ci/generate_physical_closed_chunks.mjs --emit <relative Lean path>
 *
 * --check is the default and reads existing files without writing.
 * --emit writes one generated source to stdout; its path must be one of the
 * fixed generated paths, relative to lean/. No files are overwritten.
 *
 * Scope: 172 witness columns, 172 inverse rows, and product rows 1..171.
 * The separately proved product row zero, numerical tables, aggregate modules,
 * audit scripts, compiler and verification workflows are outside this method.
 * Matching generated text is not Lean compilation or kernel acceptance.
 */
import { readFileSync, readdirSync } from "node:fs";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { createHash } from "node:crypto";

function generateClosedChunks() {
  const files = new Map();
  const residual = "Brent/Paper2/Residual/";
  const natNs = "Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct";
  const witnessNs = "Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility";
  const options = "set_option Elab.async false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n";
  const pad = n => String(n).padStart(3, "0");
  const cases = (start, end, target, leaf, argument) => {
    let term = "(fun z : Fin 0 => Fin.elim0 z)";
    for (let value = end; value >= start; --value) {
      const width = end - value + 1;
      term = `(Fin.cases (motive := fun k : Fin ${width} => ${target(value)}) (${leaf(value)}) ${term})`;
    }
    return `${term} ${argument}`;
  };
  for (let start = 0; start < 172; start += 8) {
    const end = Math.min(start + 7, 171);
    const width = end - start + 1;
    let source = "import Brent.Paper2.Residual.ActualAnchorPhysicalWitness\nimport Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct\n\n" +
      `/-! Exact compatibility of witness columns and inverse rows ${start} through ${end}.\nClosed checks select each named array once before enumerating its entries. -/\nnamespace ${witnessNs}\n\n` +
      "open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate\n\n" + options;
    for (let value = start; value <= end; ++value) {
      source += `private theorem minor_${value} : ∀ i : Fin 172,\n    minorCol${value}.getD i.val 0 =\n      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val ${value} := by\n  decide +kernel\n\n`;
      source += `private theorem inverse_${value} : ∀ j : Fin 172,\n    leftRow${value}.getD j.val 0 =\n      NaturalProduct.naturalEntry NaturalProduct.inverseRows ${value} j.val := by\n  decide +kernel\n\n`;
    }
    const minorTarget = value => `(minorCols.getD (k.val + ${value}) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + ${value})`;
    const inverseTarget = value => `(leftRows.getD (k.val + ${value}) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + ${value}) j.val`;
    source += `theorem minor_columns_${start}_${end} (index : Fin ${width}) : ∀ i : Fin 172,\n    (minorCols.getD (index.val + ${start}) #[]).getD i.val 0 =\n      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + ${start}) := by\n  intro i\n  exact ${cases(start, end, minorTarget, value => `minor_${value} i`, "index")}\n\n`;
    source += `theorem inverse_rows_${start}_${end} (index : Fin ${width}) : ∀ j : Fin 172,\n    (leftRows.getD (index.val + ${start}) #[]).getD j.val 0 =\n      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + ${start}) j.val := by\n  intro j\n  exact ${cases(start, end, inverseTarget, value => `inverse_${value} j`, "index")}\n\nend ${witnessNs}\n`;
    files.set(residual + `ActualAnchorPhysicalWitnessPackedBlocks/Block${pad(start)}To${pad(end)}.lean`, source);
  }
  for (let start = 1; start < 172; start += 8) {
    const end = Math.min(start + 7, 171);
    const width = end - start + 1;
    const title = start === 1 ? "Kernel arithmetic for rows 1 through 8, without Mathlib imports." :
      `Bounded kernel arithmetic for physical-minor product rows ${start} through ${end}.`;
    let source = "import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct\n\n" +
      `/-! ${title} -/\nnamespace ${natNs}\n\n` + options;
    for (let value = start; value <= end; ++value) {
      source += `private theorem row_${value} : ∀ j : Fin 172,\n    value ${value} j % 3943 = if (${value} : Fin 172) = j then 1 else 0 := by\n  decide +kernel\n\n`;
    }
    const target = value => `value (Fin.ofNat 172 (k.val + ${value})) j % 3943 = if (Fin.ofNat 172 (k.val + ${value})) = j then 1 else 0`;
    source += `theorem rows_${start}_${end} (i : Fin ${width}) : ∀ j : Fin 172,\n    value (Fin.ofNat 172 (i.val + ${start})) j % 3943 =\n      if (Fin.ofNat 172 (i.val + ${start})) = j then 1 else 0 := by\n  intro j\n  exact ${cases(start, end, target, value => `row_${value} j`, "i")}\n\nend ${natNs}\n`;
    files.set(residual + `ActualAnchorNaturalMinorRows/Rows${pad(start)}To${pad(end)}.lean`, source);
  }
  return files;
}

function checkGeneratedSources(actual) {
  if (!(actual instanceof Map)) throw new TypeError("Expected a map of relative paths to source text");
  const expected = generateClosedChunks();
  const missing = [...expected.keys()].filter(path => !actual.has(path));
  const changed = [...expected].filter(([path, source]) => actual.has(path) && actual.get(path) !== source).map(([path]) => path);
  const unexpected = [...actual.keys()].filter(path => !expected.has(path));
  return { ok: missing.length === 0 && changed.length === 0 && unexpected.length === 0,
    expected_files: expected.size, checked_files: actual.size, missing, changed, unexpected };
}

function closedChunkSelfTest() {
  const original = generateClosedChunks();
  let tests = 0;
  const require = (condition, message) => { if (!condition) throw new Error(message); ++tests; };
  require(checkGeneratedSources(original).ok, "Exact generated sources must pass");
  const paths = [...original.keys()];
  const missing = new Map(original); missing.delete(paths.at(-1));
  require(checkGeneratedSources(missing).missing.length === 1 && !checkGeneratedSources(missing).ok,
    "A missing final three-row block must fail");
  const changed = new Map(original); changed.set(paths.at(-1), original.get(paths.at(-1)).replace("value 171 j % 3943", "value 171 j % 3941"));
  require(checkGeneratedSources(changed).changed.length === 1 && !checkGeneratedSources(changed).ok,
    "A changed numerical proposition must fail");
  const extra = new Map(original); extra.set("Brent/Paper2/Residual/ActualAnchorNaturalMinorRows/Rows172To179.lean", "");
  require(checkGeneratedSources(extra).unexpected.length === 1 && !checkGeneratedSources(extra).ok,
    "An unaccounted proof chunk must fail");
  const droppedLastWitness = new Map(original);
  droppedLastWitness.delete("Brent/Paper2/Residual/ActualAnchorPhysicalWitnessPackedBlocks/Block168To171.lean");
  require(checkGeneratedSources(droppedLastWitness).missing.length === 1 && !checkGeneratedSources(droppedLastWitness).ok,
    "The final four-column witness block must be required");
  const extraWhitespace = new Map(original); extraWhitespace.set(paths[0], original.get(paths[0]) + "\n");
  require(checkGeneratedSources(extraWhitespace).changed.length === 1 && !checkGeneratedSources(extraWhitespace).ok,
    "Byte-exact regeneration must detect whitespace drift");
  require(original.size === 44 && new Set(paths).size === 44, "Expected all 44 distinct chunk paths");
  return { tests_passed: tests, validation: "source regeneration only" };
}

function main(args) {
  if (args.length === 1 && args[0] === "--self-test") {
    process.stdout.write(JSON.stringify(closedChunkSelfTest()) + "\n");
    return;
  }
  const expected = generateClosedChunks();
  if (args.length === 2 && args[0] === "--emit") {
    if (!expected.has(args[1])) throw new Error("Unknown generated relative Lean path");
    process.stdout.write(expected.get(args[1]));
    return;
  }
  if (!(args.length === 0 || (args.length === 1 && args[0] === "--check"))) {
    throw new Error("Usage: --check | --self-test | --emit <relative Lean path>");
  }
  const leanRoot = resolve(dirname(fileURLToPath(import.meta.url)), "..");
  const actual = new Map();
  const directories = [...new Set([...expected.keys()].map(path => path.slice(0, path.lastIndexOf("/"))))];
  for (const directory of directories) {
    for (const entry of readdirSync(resolve(leanRoot, directory)).sort()) {
      if (!entry.endsWith(".lean")) continue;
      const relative = directory + "/" + entry;
      actual.set(relative, readFileSync(resolve(leanRoot, relative), "utf8"));
    }
  }
  const report = checkGeneratedSources(actual);
  if (!report.ok) {
    const detail = ["missing", "changed", "unexpected"].map(kind =>
      kind + "=" + report[kind].length + " [" + report[kind].slice(0, 3).join(", ") + "]"
    ).join("; ");
    throw new Error("Closed proof source regeneration failed: " + detail);
  }
  const records = [...expected].sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0).map(([path, source]) =>
    [path, createHash("sha256").update(source, "utf8").digest("hex")]);
  process.stdout.write(JSON.stringify({
    status: "match", files: expected.size, witness_columns: 172, inverse_rows: 172,
    product_rows: 171, product_row_zero: "separate existing proof",
    generated_sources_sha256: createHash("sha256").update(JSON.stringify(records), "utf8").digest("hex"),
    validation: "source regeneration only", files_written: 0
  }) + "\n");
}

try { main(process.argv.slice(2)); }
catch (error) {
  process.stderr.write("ERROR: " + String(error?.message ?? error) + "\n");
  process.exitCode = 1;
}
