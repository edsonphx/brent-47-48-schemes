#!/usr/bin/env node
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

/*
Independent arithmetic consistency check for the original physical witness.
Run from the repository root:
  node lean/ci/check_physical_witness.mjs
  node lean/ci/check_physical_witness.mjs --self-test

Every current source provider and all 44 literal leaves are pinned below. Their exact Nat tables,
packed representations, both inverse products, border solve and determinants
are checked using JavaScript integers and an independent BigInt dot loop.
This program does not compile Lean, bind the physical Jacobian, certify an
olean, or replace any source, axiom, kernel, or production audit.

The original pure core is exported unchanged for independent execution. The CLI reads only the
47 pinned source paths and writes its bounded JSON result to stdout. It performs no
network access, subprocess execution, repository mutation, or file writes.
*/

// BEGIN PURE CORE
export const INPUTS = Object.freeze({
  packed: Object.freeze({
    path: 'lean/Brent/Paper2/Residual/ActualAnchorNaturalMinorProduct.lean',
    sha256: '298980e1c0d6212d8ba2767b2bc095f0749b09036211188e0fd209a7f4fd0b89',
  }),
  literal: Object.freeze({
    path: 'lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitness.lean',
    sha256: 'a680e39ba72db172ba2f8fbdb04e367232f957b6d44a6269befd80d69488f5d5',
  }),
});

function requireThat(condition, message) {
  if (!condition) throw new Error(message);
}

function decimalTokens(body) {
  const tokens = body.trim().split(',').map(token => token.trim());
  requireThat(tokens.length > 0 && tokens.every(token => /^(0|[1-9][0-9]*)$/.test(token)),
    'Expected a nonempty array of decimal Nat literals');
  return tokens;
}

function namedNatArray(source, name, asBigInt) {
  requireThat(/^[A-Za-z][A-Za-z0-9]*$/.test(name), 'Invalid fixed declaration name');
  const pattern = new RegExp('^def ' + name +
    ' : Array Nat := #\\[([0-9,\\s]*)\\][ \\t]*$', 'gm');
  const matches = [...source.matchAll(pattern)];
  requireThat(matches.length === 1, 'Expected exactly one literal declaration: ' + name);
  return decimalTokens(matches[0][1]).map(token => asBigInt ? BigInt(token) : Number(token));
}

function referenceOrder(source, name, prefix, count) {
  const pattern = new RegExp('^def ' + name +
    ' : Array \\(Array Nat\\) := #\\[([A-Za-z0-9,\\s]*)\\][ \\t]*$', 'gm');
  const matches = [...source.matchAll(pattern)];
  requireThat(matches.length === 1, 'Expected exactly one aggregate declaration: ' + name);
  const refs = matches[0][1].split(',').map(token => token.trim());
  requireThat(refs.length === count &&
    refs.every((ref, index) => ref === prefix + index), 'Aggregate order mismatch: ' + name);
}

function canonical(values, modulus, label) {
  requireThat(values.every(value => Number.isSafeInteger(value) && value >= 0 && value < modulus),
    'Noncanonical Nat residue: ' + label);
}

function mod(value, modulus) {
  const residue = value % modulus;
  return residue < 0 ? residue + modulus : residue;
}

function isPrime(modulus) {
  if (!Number.isSafeInteger(modulus) || modulus < 2) return false;
  for (let divisor = 2; divisor * divisor <= modulus; divisor++)
    if (modulus % divisor === 0) return false;
  return true;
}

function modPow(value, exponent, modulus) {
  let base = mod(value, modulus), result = 1;
  for (; exponent > 0; exponent = Math.floor(exponent / 2), base = mod(base * base, modulus))
    if (exponent % 2) result = mod(result * base, modulus);
  return result;
}

function determinant(input, modulus) {
  const size = input.length;
  requireThat(input.every(row => row.length === size), 'Nonsquare determinant input');
  const matrix = input.map(row => row.slice());
  matrix.forEach((row, index) => canonical(row, modulus, 'determinant row ' + index));
  let value = 1, swaps = 0;
  for (let column = 0; column < size; column++) {
    let pivot = column;
    while (pivot < size && matrix[pivot][column] === 0) pivot++;
    if (pivot === size) return { value: 0, swaps, pivots: column };
    if (pivot !== column) {
      [matrix[column], matrix[pivot]] = [matrix[pivot], matrix[column]];
      value = mod(-value, modulus);
      swaps++;
    }
    const entry = matrix[column][column];
    value = mod(value * entry, modulus);
    const inverse = modPow(entry, modulus - 2, modulus);
    requireThat(mod(entry * inverse, modulus) === 1, 'Failed pivot inverse check');
    for (let row = column + 1; row < size; row++) {
      const factor = mod(matrix[row][column] * inverse, modulus);
      matrix[row][column] = 0;
      for (let next = column + 1; next < size; next++)
        matrix[row][next] = mod(matrix[row][next] - factor * matrix[column][next], modulus);
    }
  }
  return { value, swaps, pivots: size };
}

function decodedRows(rows, size, width, modulus, label) {
  requireThat(rows.length === size, 'Packed row count mismatch: ' + label);
  const bits = BigInt(width), mask = (1n << bits) - 1n;
  return rows.map((packed, row) => {
    requireThat(typeof packed === 'bigint' && packed >= 0n, 'Invalid packed Nat: ' + label);
    const entries = [];
    let remaining = packed;
    for (let column = 0; column < size; column++) {
      entries.push(Number(remaining & mask));
      remaining >>= bits;
    }
    requireThat(remaining === 0n, 'Nonzero unused high packed digits: ' + label);
    canonical(entries, modulus, label + ' row ' + row);
    return entries;
  });
}

function exactProducts(matrix, inverse, packedMatrix, packedInverse, width, modulus) {
  const size = matrix.length;
  requireThat(inverse.length === size &&
    matrix.every(row => row.length === size) && inverse.every(row => row.length === size),
    'Product shape mismatch');
  requireThat(size * (modulus - 1) * (modulus - 1) <= Number.MAX_SAFE_INTEGER,
    'Unsafe integer dot-product bound');
  matrix.forEach((row, i) => canonical(row, modulus, 'matrix row ' + i));
  inverse.forEach((row, i) => canonical(row, modulus, 'inverse row ' + i));
  requireThat(packedMatrix.length === size && packedInverse.length === size,
    'Packed product shape mismatch');
  const sums = [], leftResidues = [], rightResidues = [];
  let maxIntegerDotSum = 0, matchedBigIntSums = 0;
  for (let row = 0; row < size; row++) for (let column = 0; column < size; column++) {
    let left = 0, right = 0;
    for (let index = 0; index < size; index++) {
      left += inverse[row][index] * matrix[index][column];
      right += matrix[row][index] * inverse[index][column];
    }
    requireThat(Number.isSafeInteger(left) && Number.isSafeInteger(right), 'Unsafe integer sum');
    const expected = row === column ? 1 : 0;
    requireThat(left % modulus === expected, 'Left product mismatch: ' + row + ',' + column);
    requireThat(right % modulus === expected, 'Right product mismatch: ' + row + ',' + column);
    sums.push(left);
    leftResidues.push(left % modulus);
    rightResidues.push(right % modulus);
    maxIntegerDotSum = Math.max(maxIntegerDotSum, left, right);
  }
  const bits = BigInt(width), mask = (1n << bits) - 1n;
  for (let row = 0; row < size; row++) for (let column = 0; column < size; column++) {
    let remaining = packedInverse[row], sum = 0n;
    const shift = bits * BigInt(column);
    for (let index = 0; index < size; index++) {
      sum += (remaining & mask) * ((packedMatrix[index] >> shift) & mask);
      remaining >>= bits;
    }
    requireThat(sum === BigInt(sums[row * size + column]),
      'Independent BigInt sum mismatch: ' + row + ',' + column);
    matchedBigIntSums++;
  }
  return { sums, leftResidues, rightResidues, maxIntegerDotSum, matchedBigIntSums };
}

function borderCheck(matrix, augmented, solution, modulus) {
  const size = matrix.length;
  requireThat(solution.length === size && augmented.length === size + 1 &&
    augmented.every(row => row.length === size + 1), 'Border shape mismatch');
  let bottomRowIntegerDot = 0;
  for (let row = 0; row < size; row++) {
    let sum = 0;
    for (let column = 0; column < size; column++)
      sum += matrix[row][column] * solution[column];
    requireThat(mod(sum, modulus) === augmented[row][size], 'Border solve mismatch: ' + row);
    bottomRowIntegerDot += augmented[size][row] * solution[row];
  }
  return {
    matchedEntries: size,
    bottomRowIntegerDot,
    schurResidue: mod(augmented[size][size] - bottomRowIntegerDot, modulus),
  };
}

export function verifyWitness(packedSource, literalSource, digest) {
  requireThat(typeof packedSource === 'string' && typeof literalSource === 'string',
    'Source text required');
  requireThat(packedSource.length <= 1000000 && literalSource.length <= 1000000,
    'Unexpected source size');
  const sourceSha256 = { packed: digest(packedSource), literal: digest(literalSource) };
  for (const kind of ['packed', 'literal'])
    requireThat(sourceSha256[kind] === INPUTS[kind].sha256, 'Source SHA256 mismatch: ' + kind);
  const size = 172, modulus = 3943, width = 12;
  requireThat(isPrime(modulus), 'Composite field modulus');
  const packedMatrix = namedNatArray(packedSource, 'minorRows', true);
  const packedInverse = namedNatArray(packedSource, 'inverseRows', true);
  const decodedMatrix = decodedRows(packedMatrix, size, width, modulus, 'minor');
  const decodedInverse = decodedRows(packedInverse, size, width, modulus, 'inverse');
  const columns = [], inverse = [];
  for (let column = 0; column <= size; column++) {
    const entries = namedNatArray(literalSource, 'minorCol' + column, false);
    requireThat(entries.length === size + 1, 'Literal column length mismatch');
    canonical(entries, modulus, 'literal column ' + column);
    columns.push(entries);
  }
  for (let row = 0; row < size; row++) {
    const entries = namedNatArray(literalSource, 'leftRow' + row, false);
    requireThat(entries.length === size, 'Literal inverse row length mismatch');
    canonical(entries, modulus, 'literal inverse row ' + row);
    inverse.push(entries);
  }
  const solution = namedNatArray(literalSource, 'borderValues', false);
  canonical(solution, modulus, 'literal border solution');
  referenceOrder(literalSource, 'minorCols', 'minorCol', size + 1);
  referenceOrder(literalSource, 'leftRows', 'leftRow', size);
  const matrix = Array.from({ length: size }, (_, row) =>
    Array.from({ length: size }, (_, column) => columns[column][row]));
  for (let row = 0; row < size; row++) for (let column = 0; column < size; column++) {
    requireThat(matrix[row][column] === decodedMatrix[row][column],
      'Exact Nat minor binding mismatch: ' + row + ',' + column);
    requireThat(inverse[row][column] === decodedInverse[row][column],
      'Exact Nat inverse binding mismatch: ' + row + ',' + column);
  }
  const product = exactProducts(matrix, inverse, packedMatrix, packedInverse, width, modulus);
  const augmented = Array.from({ length: size + 1 }, (_, row) =>
    Array.from({ length: size + 1 }, (_, column) => columns[column][row]));
  const leadingDeterminant = determinant(matrix, modulus);
  const augmentedDeterminant = determinant(augmented, modulus);
  const border = borderCheck(matrix, augmented, solution, modulus);
  requireThat(augmentedDeterminant.value === mod(leadingDeterminant.value * border.schurResidue, modulus),
    'Direct bordered determinant mismatch');
  requireThat(leadingDeterminant.value === 2776 && augmentedDeterminant.value === 2660 &&
    border.schurResidue === 2052, 'Expected physical witness arithmetic changed');
  return {
    schema: 1,
    result: 'arithmetic-consistency-verified',
    sourceSha256,
    dimension: size,
    modulus,
    primeVerifiedByTrialDivision: true,
    exactNatMinorBindings: size * size,
    exactNatInverseBindings: size * size,
    aggregateIndexBindingVerified: true,
    leftProductEntries: product.leftResidues.length,
    rightProductEntries: product.rightResidues.length,
    independentlyMatchedBigIntSums: product.matchedBigIntSums,
    integerDotSumsSha256: digest(JSON.stringify(product.sums)),
    leftProductResiduesSha256: digest(JSON.stringify(product.leftResidues)),
    rightProductResiduesSha256: digest(JSON.stringify(product.rightResidues)),
    maxIntegerDotSum: product.maxIntegerDotSum,
    safeIntegerBound: size * (modulus - 1) * (modulus - 1),
    leadingDeterminant,
    augmentedDeterminant,
    border,
    boundary: 'Arithmetic consistency only. No physical Jacobian binding, Lean compilation, kernel acceptance, artifact attestation, or production acceptance.',
  };
}

export function selfTest() {
  let count = 0;
  function check(condition, label) {
    requireThat(condition, 'Self-test failed: ' + label);
    count++;
  }
  function rejects(action, fragment) {
    let message = '';
    try { action(); } catch (error) { message = String(error.message); }
    check(message.includes(fragment), 'expected rejection: ' + fragment);
  }
  check(isPrime(3943) && !isPrime(3945), 'prime and composite');
  check(JSON.stringify(namedNatArray('def a : Array Nat := #[1,2,3]\n', 'a', false)) === '[1,2,3]',
    'literal parser');
  rejects(() => namedNatArray('def a : Array Nat := #[1+1]\n', 'a', false), 'exactly one');
  rejects(() => namedNatArray('def a : Array Nat := #[1] + #[2]\n', 'a', false), 'exactly one');
  rejects(() => namedNatArray('def a : Array Nat := #[1]\ndef a : Array Nat := #[2]\n', 'a', false),
    'exactly one');
  rejects(() => canonical([1, 3944], 3943, 'fixture'), 'Noncanonical');
  rejects(() => canonical([Number.MAX_SAFE_INTEGER + 1], 3943, 'fixture'), 'Noncanonical');
  referenceOrder('def cols : Array (Array Nat) := #[col0,col1]\n', 'cols', 'col', 2);
  check(true, 'aggregate order');
  rejects(() => referenceOrder('def cols : Array (Array Nat) := #[col1,col0]\n', 'cols', 'col', 2),
    'Aggregate order');
  rejects(() => decodedRows([65n, 8n], 2, 3, 7, 'fixture'), 'unused high');
  rejects(() => decodedRows([7n, 8n], 2, 3, 7, 'fixture'), 'Noncanonical');
  check(determinant([[1, 2], [3, 4]], 7).value === 5, 'determinant');
  check(determinant([[0, 1], [1, 0]], 7).value === 6, 'determinant swap sign');
  check(determinant([[1, 0], [0, 0]], 7).value === 0, 'singular determinant');
  check(determinant([], 7).value === 1, 'empty determinant');
  const matrix = [[1, 1], [0, 1]], inverse = [[1, 6], [0, 1]];
  const product = exactProducts(matrix, inverse, [9n, 8n], [49n, 8n], 3, 7);
  check(product.matchedBigIntSums === 4, 'independent products');
  rejects(() => exactProducts(matrix, [[1, 5], [0, 1]], [9n, 8n], [41n, 8n], 3, 7),
    'Left product');
  rejects(() => exactProducts(matrix, inverse, [9n, 8n], [48n, 8n], 3, 7),
    'BigInt sum');
  const augmented = [[1, 1, 2], [0, 1, 1], [2, 3, 6]];
  check(borderCheck(matrix, augmented, [1, 1], 7).schurResidue === 1, 'border solve');
  rejects(() => borderCheck(matrix, augmented, [1, 2], 7), 'Border solve');
  rejects(() => verifyWitness('', '', () => 'incorrect'), 'Source SHA256');
  return { passed: count, boundary: 'Pure JavaScript fixtures; no Lean execution.' };
}
// END PURE CORE


/*
The original pure core and its historical representation pins above are unchanged.
Pin every current source before reconstructing those two exact text representations.
The packed facade now imports its two tables from a separate source provider; the
literal facade imports 44 leaves. These adapters perform no arithmetic or Lean work.
*/
export const PARTITION_INPUTS = Object.freeze([
  Object.freeze({"kind":"packedFacade","path":"lean/Brent/Paper2/Residual/ActualAnchorNaturalMinorProduct.lean","sha256":"163ff8862f8b0bc85a98d21c9f7f8f2c83a789d281655e2f4aad997efb93d707"}),
  Object.freeze({"kind":"packedRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalMinorPackedRows.lean","sha256":"060646b9e2978441efe9e19ebd3ea67f19b4f8423cf14afe975b377edb01cb97"}),
  Object.freeze({"kind":"literalFacade","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitness.lean","sha256":"7094444218f1f6d6a879a51e4822dc77be36a91fc3538f000dbfd4e567583394"}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns000To007.lean","sha256":"c11ce1808c18404f27a8410629872bf5e8e514738c832a1c0211b55bc1d6c28c","prefix":"minorCol","first":0,"last":7}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns008To015.lean","sha256":"63021545209c0faa19f96713cb63ba3bcf0df0aa7dbe03e5f0bef48d82feff2d","prefix":"minorCol","first":8,"last":15}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns016To023.lean","sha256":"848c0859f41cd41cefa49918650183f0f7a1b69205918aac7a5788f816ca6b6b","prefix":"minorCol","first":16,"last":23}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns024To031.lean","sha256":"a63177d2248436ec443898d09c4b7ef3d7adc65aa0a48932cf057a0bc43bda56","prefix":"minorCol","first":24,"last":31}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns032To039.lean","sha256":"e4c68174eefc4c66deab6eca0349c03508f7bc722b71431f023f68c67b4a6f95","prefix":"minorCol","first":32,"last":39}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns040To047.lean","sha256":"b39ea616eb17dbb20f8acedd11ea55e1383bd5d1831c9dad83485178a3df16a0","prefix":"minorCol","first":40,"last":47}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns048To055.lean","sha256":"e9179676238c82c6109459036cbcdd695c0d0e06484d25d7a26d9c56bef103d0","prefix":"minorCol","first":48,"last":55}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns056To063.lean","sha256":"3fd60d8857fa304645e92fa8f1acfbe82b8365e797e989beaa0c9e2530a64f93","prefix":"minorCol","first":56,"last":63}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns064To071.lean","sha256":"12b85e3300e36b8b9a17d16003c14cd60be2f49f58c28e7b7676dfc17e3bb805","prefix":"minorCol","first":64,"last":71}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns072To079.lean","sha256":"8e5f58dda4fd984532a3d1477cd81e50d88828cc37aa2f6d0ec5f4e66557e32e","prefix":"minorCol","first":72,"last":79}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns080To087.lean","sha256":"2daced4af4901a51ad66b3be28e8de1f516006f0f5330bea10a55f503ae2f7c9","prefix":"minorCol","first":80,"last":87}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns088To095.lean","sha256":"65a282514288c8b91604e2c1de854ae7643fbf5d36460ca9ad6d379b4a977c87","prefix":"minorCol","first":88,"last":95}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns096To103.lean","sha256":"4ebddc67cc9764fce39a5d5edbf469b651f367872be8d0b0c6222f3900bea940","prefix":"minorCol","first":96,"last":103}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns104To111.lean","sha256":"f668c454b44a18cd7afc8b34ad86bff1790d662cd8a71aff11f999499a7d8bc9","prefix":"minorCol","first":104,"last":111}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns112To119.lean","sha256":"fb5140650ab9102e61ca1a4f8fd074bcba0b50fd24c63bb9ab31349db6d40eea","prefix":"minorCol","first":112,"last":119}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns120To127.lean","sha256":"816f762f0a703e7c23a4fcf09bab8e87d9c1187107ae69caf93f6169fe1a4bc3","prefix":"minorCol","first":120,"last":127}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns128To135.lean","sha256":"660a81c57010dce3631f6e6108cfb80519d2c37c62ec7d7ae8ed1777f6bb13f6","prefix":"minorCol","first":128,"last":135}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns136To143.lean","sha256":"fa460db5451f45c3bf55cbf64fa670e68da0baf35e416db3a744989857f4e4dd","prefix":"minorCol","first":136,"last":143}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns144To151.lean","sha256":"b7c24c0bdd2947d1043cbe2ec8226330f70a6b03f3e421aebf648d5268b02a1e","prefix":"minorCol","first":144,"last":151}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns152To159.lean","sha256":"cfd75dad1524cc733872f0228700a898b2164d6bb2e76850f2a62f0447de1ad3","prefix":"minorCol","first":152,"last":159}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns160To167.lean","sha256":"a2295f5d61d724e6ecd8ca085707f0aecef8484e0dced27f3eaa682bf55744b7","prefix":"minorCol","first":160,"last":167}),
  Object.freeze({"kind":"columns","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns168To172.lean","sha256":"68e3c21c7f115cc4091825fd00cbfa1ea1a47b9c2d8e9e4c2b3897dead3f5484","prefix":"minorCol","first":168,"last":172}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows000To007.lean","sha256":"0b794fa164ae55dc19b0249d1c20323be4800fbbfe21a8dc79766e3d28e56bde","prefix":"leftRow","first":0,"last":7}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows008To015.lean","sha256":"be97eee0d23b57f2109428d866fb46165314bf782ac7c5a3e0d9133b8de14053","prefix":"leftRow","first":8,"last":15}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows016To023.lean","sha256":"595e4aa45dfe785e23234fbfce2b67ba78421261e69d2f1befa2811247ba1ee7","prefix":"leftRow","first":16,"last":23}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows024To031.lean","sha256":"a0348075a58b1a7f8a8d049241af1e05787241c70b548a17682494709bb34cd5","prefix":"leftRow","first":24,"last":31}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows032To039.lean","sha256":"bbf6c0671b76beb578a8e0d56379e5899f0268616f46b6cca33c5eb71900366b","prefix":"leftRow","first":32,"last":39}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows040To047.lean","sha256":"5b779128f46c258b9d23577ec40a88145f4bbe077dfb4ffeb3940e761e4c54ac","prefix":"leftRow","first":40,"last":47}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows048To055.lean","sha256":"35608816000dd0297cdf65fbd00accaaf1009ed8a2b12333b6d3431c8c2ecea1","prefix":"leftRow","first":48,"last":55}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows056To063.lean","sha256":"22b3f3dc07b27035b024155ab27ea8d9de823d48638e7cec9075d9d3ed5022e2","prefix":"leftRow","first":56,"last":63}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows064To071.lean","sha256":"114c1dfbd8d69bd5aabbfe927801172188c7c7706ab505d6ec58c4588d597fac","prefix":"leftRow","first":64,"last":71}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows072To079.lean","sha256":"d06ad46bbd00b6e2bef1ebd8a367ecf014d91bfde8d49e781656e0ba5e080690","prefix":"leftRow","first":72,"last":79}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows080To087.lean","sha256":"5a731ee38a1d8e608a394063b47a552fd99bf5ac25f6083fbd625843d00e0d76","prefix":"leftRow","first":80,"last":87}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows088To095.lean","sha256":"ffb260dedef6b3414ee1e99ea1e3af62412312a1bb7f277cb6b9912b62d70ef6","prefix":"leftRow","first":88,"last":95}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows096To103.lean","sha256":"b2cbddc586e401f0e7df4b227b89f459d32e6ce5e862fb552cbf1dff7d014641","prefix":"leftRow","first":96,"last":103}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows104To111.lean","sha256":"31e0673d719ab06d30f754db79ca3fbbbfc2f9246e39b704a97c214972c4efea","prefix":"leftRow","first":104,"last":111}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows112To119.lean","sha256":"040f88491d63003fbc1fe77eee852e5df4cf2311689bf0fa7e331c53c3e2b93c","prefix":"leftRow","first":112,"last":119}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows120To127.lean","sha256":"c24e9689794a9116051f43ce436321209967c50b7b6d99d3031d9557a2cba550","prefix":"leftRow","first":120,"last":127}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows128To135.lean","sha256":"72d2cc118f80d69e988c874145905188312a03a53aeefeded309d195e31d0309","prefix":"leftRow","first":128,"last":135}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows136To143.lean","sha256":"b7bd8cc9a48a2abc74df5ab682296ef662a2998079dcbca7138c05febd1c7e2a","prefix":"leftRow","first":136,"last":143}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows144To151.lean","sha256":"1442a9cfd00762ab0ef19c393c20ab6d47eb3729997fe5727ee960ebe177fb9e","prefix":"leftRow","first":144,"last":151}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows152To159.lean","sha256":"024d4c238e547997200a6fd1b5883a8aeb81a700892038ce58d18f3acb2a4f30","prefix":"leftRow","first":152,"last":159}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows160To167.lean","sha256":"26e8f4788aae8dd6277f0f3cb54eddd2478160f1a3bfbc042a6a63d83276567f","prefix":"leftRow","first":160,"last":167}),
  Object.freeze({"kind":"inverseRows","path":"lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows168To171.lean","sha256":"3802aaaee91a040b4c179974e64bb0a01ad8d8b6a63e11e00b34cd70af48bc68","prefix":"leftRow","first":168,"last":171}),
]);

const PACKED_REPRESENTATION = Object.freeze({
  prefix: "/-! Natural arithmetic for independently checkable physical-minor product rows.\nThis module uses only Lean's default core imports. Its literal tables are bound\nback to the existing packed matrix tables in a separate mathematical module. -/\nnamespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct\n\ndef naturalEntry (rows : Array Nat) (i j : Nat) : Nat :=\n  (rows.getD i 0 >>> (12 * j)) % 4096\n\n",
  between: "\n\n",
  suffix: "\n\ndef value (i j : Fin 172) : Nat :=\n  ((List.range 172).map fun k =>\n    naturalEntry inverseRows i.val k * naturalEntry minorRows k j.val).sum\n\nend Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct\n",
});

function exactDeclarationText(source, name) {
  requireThat(/^[A-Za-z][A-Za-z0-9]*$/.test(name), 'Invalid fixed declaration name');
  const pattern = new RegExp('^def ' + name +
    ' : Array Nat := #\\[([0-9,\\s]*)\\][ \\t]*$', 'gm');
  const matches = [...source.matchAll(pattern)];
  requireThat(matches.length === 1, 'Expected exactly one declaration: ' + name);
  return matches[0][0];
}

function insertDeclarations(source, aggregate, declarations) {
  const marker = 'def ' + aggregate + ' : Array (Array Nat) := #[';
  const at = source.indexOf(marker);
  requireThat(at >= 0 && source.lastIndexOf(marker) === at,
    'Expected exactly one aggregate marker: ' + aggregate);
  return source.slice(0, at) + declarations.join('\n') + '\n' + source.slice(at);
}

export function verifyPartitionedWitness(sourceFiles, digest) {
  requireThat(sourceFiles !== null && typeof sourceFiles === 'object',
    'Pinned source mapping required');
  const expectedPaths = PARTITION_INPUTS.map(input => input.path);
  const actualPaths = Object.keys(sourceFiles).sort();
  requireThat(JSON.stringify(actualPaths) === JSON.stringify(expectedPaths.slice().sort()),
    'Source path inventory mismatch');
  const sourceFilesSha256 = {};
  for (const input of PARTITION_INPUTS) {
    const text = sourceFiles[input.path];
    requireThat(typeof text === 'string' && text.length <= 1000000,
      'Unexpected source size or type: ' + input.path);
    const actual = digest(text);
    requireThat(actual === input.sha256, 'Source SHA256 mismatch: ' + input.path);
    sourceFilesSha256[input.path] = actual;
  }
  const sourceOf = kind => sourceFiles[PARTITION_INPUTS.find(input => input.kind === kind).path];
  requireThat(sourceOf('packedFacade').split('\n').includes(
    'import Brent.Paper2.Residual.ActualAnchorPhysicalMinorPackedRows'),
    'Packed source provider import mismatch');
  const rows = sourceOf('packedRows');
  const packed = PACKED_REPRESENTATION.prefix + exactDeclarationText(rows, 'minorRows') +
    PACKED_REPRESENTATION.between + exactDeclarationText(rows, 'inverseRows') +
    PACKED_REPRESENTATION.suffix;

  const leaves = PARTITION_INPUTS.filter(input => input.kind === 'columns' || input.kind === 'inverseRows');
  requireThat(leaves.length === 44, 'Expected 44 physical witness leaves');
  const provider = sourceOf('literalFacade');
  const imports = [...provider.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(match => match[1]);
  const expectedImports = leaves.map(input => input.path.slice(5, -5).replaceAll('/', '.'));
  requireThat(JSON.stringify(imports) === JSON.stringify(expectedImports),
    'Physical witness leaf import inventory mismatch');
  const declarations = { columns: [], inverseRows: [] };
  for (const input of leaves) {
    const leaf = sourceFiles[input.path];
    const names = [...leaf.matchAll(/^def ((?:minorCol|leftRow)[0-9]+) : Array Nat :=/gm)]
      .map(match => match[1]);
    const expectedNames = Array.from({ length: input.last - input.first + 1 },
      (_, offset) => input.prefix + (input.first + offset));
    requireThat(JSON.stringify(names) === JSON.stringify(expectedNames),
      'Leaf declaration inventory mismatch: ' + input.path);
    for (const name of expectedNames)
      declarations[input.kind].push(exactDeclarationText(leaf, name));
  }
  requireThat(declarations.columns.length === 173 && declarations.inverseRows.length === 172,
    'Literal declaration count mismatch');
  const header = provider.indexOf('/-!');
  requireThat(header >= 0, 'Physical witness header missing');
  let literal = provider.slice(header);
  literal = insertDeclarations(literal, 'minorCols', declarations.columns);
  literal = insertDeclarations(literal, 'leftRows', declarations.inverseRows);
  // The unchanged pure core requires the original exact representation hashes,
  // then checks every Nat binding, both inverse products, the border and determinants.
  const report = verifyWitness(packed, literal, digest);
  return {
    ...report,
    sourceLayout: 'partitioned-literal-and-packed-providers',
    sourceSha256Role: 'Exact historical text representations reconstructed from pinned current sources',
    currentSourceFiles: expectedPaths.length,
    sourceFilesSha256,
    literalLeafFiles: leaves.length,
  };
}

function readUtf8Exact(path) {
  const bytes = readFileSync(path);
  const source = bytes.toString('utf8');
  requireThat(Buffer.from(source, 'utf8').equals(bytes), 'Invalid UTF-8 source: ' + path);
  return source;
}

function main(args) {
  let root = process.cwd(), tests = false;
  for (let index = 0; index < args.length; index++) {
    if (args[index] === '--self-test') tests = true;
    else if (args[index] === '--root' && index + 1 < args.length) root = resolve(args[++index]);
    else throw new Error('Usage: check_physical_witness.mjs [--root REPOSITORY] [--self-test]');
  }
  if (tests) {
    process.stdout.write(JSON.stringify(selfTest(), null, 2) + '\n');
    return;
  }
  const digest = source => createHash('sha256').update(source, 'utf8').digest('hex');
  const sourceFiles = Object.fromEntries(PARTITION_INPUTS.map(input =>
    [input.path, readUtf8Exact(resolve(root, input.path))]));
  const report = verifyPartitionedWitness(sourceFiles, digest);
  process.stdout.write(JSON.stringify(report, null, 2) + '\n');
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try { main(process.argv.slice(2)); }
  catch (error) {
    process.stderr.write('Physical witness arithmetic check failed: ' + String(error.message) + '\n');
    process.exitCode = 1;
  }
}
