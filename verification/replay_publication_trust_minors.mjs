#!/usr/bin/env node
// Independent modular replay of the Veridon 2206/2831 targets.
// This reads the original Lean literals and reconstructs the Schur derivative;
// it does not invoke Lean, CI, or the Gaussian inverse program.
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';
import { spawnSync } from 'node:child_process';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const DIR = path.join(ROOT, 'lean/Brent/Paper2/Residual');
const PRIME = 3943;
const EXPECTED_GIT_BLOBS = {
  'ActualAnchorInputData.lean': '1937d87a00a75b245b2d8e6e9ea797ff5dce2e00',
  'ActualAnchorVertical.lean': 'b97c994e10db3dfe39d32b675294b7f2305c7dee',
  'ActualAnchorSchurData.lean': '04852644db088a407047f47f54b4fa470a80cffc',
  'ActualAnchorSchurComplement.lean': 'f871919dff114ac631c0d0df3382a63e5ec75e88',
};
const mod = x => ((x % PRIME) + PRIME) % PRIME;
const requireThat = (condition, message) => {
  if (!condition) throw new Error(message);
};

function read(name) {
  const bytes = fs.readFileSync(path.join(DIR, name));
  const gitBlobSha1 = crypto.createHash('sha1')
    .update(Buffer.concat([Buffer.from('blob ' + bytes.length + '\0'), bytes]))
    .digest('hex');
  requireThat(gitBlobSha1 === EXPECTED_GIT_BLOBS[name],
    'source blob changed for ' + name + ': ' + gitBlobSha1);
  return {
    text: bytes.toString('utf8'),
    sha256: crypto.createHash('sha256').update(bytes).digest('hex'),
    git_blob_sha1: gitBlobSha1,
  };
}

function parseNestedNatArray(source, name) {
  const declaration = source.indexOf('def ' + name + ' :');
  requireThat(declaration >= 0, 'missing ' + name);
  const equals = source.indexOf(':=', declaration);
  const start = source.indexOf('#[', equals);
  requireThat(equals >= 0 && start >= 0, 'missing literal for ' + name);
  let cursor = start;

  function whitespace() {
    while (/\s/.test(source[cursor] || '')) cursor++;
  }

  function array() {
    whitespace();
    requireThat(source.slice(cursor, cursor + 2) === '#[',
      'expected nested array at offset ' + cursor);
    cursor += 2;
    const result = [];
    while (true) {
      whitespace();
      if (source[cursor] === ']') {
        cursor++;
        return result;
      }
      if (source.slice(cursor, cursor + 2) === '#[') {
        result.push(array());
      } else {
        const match = source.slice(cursor).match(/^\d+/);
        requireThat(match, 'invalid natural literal at offset ' + cursor);
        result.push(Number(match[0]));
        cursor += match[0].length;
      }
      whitespace();
      if (source[cursor] === ',') {
        cursor++;
        continue;
      }
      if (source[cursor] === ']') {
        cursor++;
        return result;
      }
      throw new Error('expected comma or closing bracket at offset ' + cursor);
    }
  }

  return array();
}

function parseFlatNatArray(source, name) {
  const declaration = source.indexOf('def ' + name + ' :');
  requireThat(declaration >= 0, 'missing ' + name);
  const equals = source.indexOf(':=', declaration);
  const match = source.slice(equals).match(/:=\s*!\[([^\]]+)\]/);
  requireThat(match, 'missing flat array literal for ' + name);
  return match[1].split(',').map(x => Number(x.trim()));
}

function parseMatrix(source, name) {
  const declaration = source.indexOf('def ' + name + ' :');
  requireThat(declaration >= 0, 'missing ' + name);
  const equals = source.indexOf(':=', declaration);
  const match = source.slice(equals).match(/:=\s*!!\[([^\]]+)\]/);
  requireThat(match, 'missing matrix literal for ' + name);
  return match[1].split(';').map(row =>
    row.split(',').map(value => mod(Number(value.trim()))));
}

function inverseMod(value) {
  let a = mod(value);
  let b = 1;
  let exponent = PRIME - 2;
  while (exponent > 0) {
    if (exponent % 2) b = mod(b * a);
    a = mod(a * a);
    exponent = Math.floor(exponent / 2);
  }
  return b;
}

function determinant(matrix) {
  const a = matrix.map(row => row.map(mod));
  let result = 1;
  for (let column = 0; column < a.length; column++) {
    let pivot = column;
    while (pivot < a.length && a[pivot][column] === 0) pivot++;
    if (pivot === a.length) return 0;
    if (pivot !== column) {
      [a[pivot], a[column]] = [a[column], a[pivot]];
      result = mod(-result);
    }
    const value = a[column][column];
    result = mod(result * value);
    const inv = inverseMod(value);
    for (let row = column + 1; row < a.length; row++) {
      const scale = mod(a[row][column] * inv);
      for (let j = column; j < a.length; j++)
        a[row][j] = mod(a[row][j] - scale * a[column][j]);
    }
  }
  return result;
}

function inverseMatrix(matrix) {
  const n = matrix.length;
  const a = matrix.map((row, i) => [
    ...row.map(mod),
    ...Array.from({ length: n }, (_, j) => i === j ? 1 : 0),
  ]);
  for (let column = 0; column < n; column++) {
    let pivot = column;
    while (pivot < n && a[pivot][column] === 0) pivot++;
    requireThat(pivot < n, 'singular Schur pivot');
    [a[pivot], a[column]] = [a[column], a[pivot]];
    const inv = inverseMod(a[column][column]);
    for (let j = 0; j < 2 * n; j++) a[column][j] = mod(a[column][j] * inv);
    for (let row = 0; row < n; row++) {
      if (row === column) continue;
      const scale = a[row][column];
      for (let j = 0; j < 2 * n; j++)
        a[row][j] = mod(a[row][j] - scale * a[column][j]);
    }
  }
  return a.map(row => row.slice(n));
}

function multiply(A, B) {
  requireThat(A[0].length === B.length, 'matrix product shape mismatch');
  return A.map(row => Array.from({ length: B[0].length }, (_, j) =>
    mod(row.reduce((sum, value, k) => sum + value * B[k][j], 0))));
}

function add(A, B) {
  return A.map((row, i) => row.map((value, j) => mod(value + B[i][j])));
}

function subtract(A, B) {
  return A.map((row, i) => row.map((value, j) => mod(value - B[i][j])));
}

function unpack(parity, packed) {
  requireThat(packed.length === 32, 'packed slice must have 32 entries');
  return Array.from({ length: 8 }, (_, i) =>
    Array.from({ length: 8 }, (_, j) =>
      ((Math.floor(i / 4) + Math.floor(j / 4)) % 2 === parity)
        ? mod(packed[i * 4 + (j % 4)]) : 0));
}

function flatten(slices) {
  return Array.from({ length: 8 }, (_, k) =>
    Array.from({ length: 64 }, (_, l) => slices[k][Math.floor(l / 8)][l % 8]));
}

function selectRows(matrix, rows) {
  return rows.map(i => matrix[i].slice());
}

function selectColumns(matrix, columns) {
  return matrix.map(row => columns.map(j => row[j]));
}

function main() {
  const input = read('ActualAnchorInputData.lean');
  const vertical = read('ActualAnchorVertical.lean');
  const schurData = read('ActualAnchorSchurData.lean');
  const schurProof = read('ActualAnchorSchurComplement.lean');

  const packedT = parseNestedNatArray(input.text, 'packedT');
  const packedVelocity = parseNestedNatArray(input.text, 'packedVelocity');
  requireThat(packedT.length === 2 && packedT.every(g => g.length === 8),
    'unexpected packedT shape');
  requireThat(packedVelocity.length === 2 && packedVelocity.every(g => g.length === 4),
    'unexpected packedVelocity shape');

  // Reproduce InputData.parity, unpack, T, velocity, and normalReceiver.
  const T0 = Array.from({ length: 8 }, (_, k) =>
    unpack(Math.floor(k / 2) % 2, packedT[0][k]));
  const normalReceiver = Array.from({ length: 8 }, (_, k) =>
    k < 4 ? unpack(Math.floor(k / 2), packedVelocity[0][k])
      : Array.from({ length: 8 }, () => Array(8).fill(0)));

  // Reproduce ActualAnchorSchurData.flatten, schurRows, and schurCols.
  const A = flatten(T0);
  const V = flatten(normalReceiver);
  const rows = parseFlatNatArray(schurData.text, 'schurRows');
  const columns = parseFlatNatArray(schurData.text, 'schurCols');
  requireThat(rows.join(',') === '4,5,6,7', 'unexpected Schur row selection');
  requireThat(columns.join(',') === '0,1,4,5', 'unexpected Schur column selection');

  const schurPivot = selectColumns(selectRows(A, rows), columns);
  const B = inverseMatrix(schurPivot);
  const Arows = selectRows(A, rows);
  const Vrows = selectRows(V, rows);
  const Acols = selectColumns(A, columns);
  const Vcols = selectColumns(V, columns);
  const VrowsCols = selectColumns(Vrows, columns);

  // Exact modular reconstruction of ActualAnchorSchurData.schurDerivative.
  const derivative = add(
    subtract(
      subtract(V, multiply(multiply(Vcols, B), Arows)),
      multiply(multiply(Acols, B), Vrows)),
    multiply(multiply(multiply(multiply(Acols, B), VrowsCols), B), Arows));

  const verticalMinor = parseMatrix(vertical.text, 'verticalMinorF');
  const verticalDet = determinant(verticalMinor);
  const schurDet = determinant(schurPivot);
  const normalDerivative = derivative[0][2];

  // Reuse the separately maintained exact replay for the 84- and 172-square
  // stored witnesses (1785 and 2776); this is not a source regeneration.
  const stored = spawnSync(process.execPath,
    [path.join(ROOT, 'lean/ci/replay_publication_minors.mjs')],
    { cwd: ROOT, encoding: 'utf8' });
  requireThat(stored.status === 0,
    'stored-witness replay failed: ' + (stored.stderr || stored.stdout));
  const storedWitnesses = JSON.parse(stored.stdout);

  requireThat(verticalDet === 2206, 'vertical minor determinant mismatch: ' + verticalDet);
  requireThat(schurDet === 1629, 'Schur pivot determinant mismatch: ' + schurDet);
  requireThat(normalDerivative === 2831,
    'normal derivative mismatch: ' + normalDerivative);

  const receipt = {
    scope: 'independent modular replay from original Lean literals',
    prime: PRIME,
    vertical_minor: { shape: [3, 3], determinant: verticalDet, expected: 2206 },
    schur_pivot: { shape: [4, 4], determinant: schurDet, expected: 1629 },
    normal_derivative: { row: 0, column: 2, value: normalDerivative, expected: 2831 },
    stored_witnesses: storedWitnesses,
    source_git_blob_sha1: {
      'ActualAnchorInputData.lean': input.git_blob_sha1,
      'ActualAnchorVertical.lean': vertical.git_blob_sha1,
      'ActualAnchorSchurData.lean': schurData.git_blob_sha1,
      'ActualAnchorSchurComplement.lean': schurProof.git_blob_sha1,
    },
    source_sha256: {
      'ActualAnchorInputData.lean': input.sha256,
      'ActualAnchorVertical.lean': vertical.sha256,
      'ActualAnchorSchurData.lean': schurData.sha256,
      'ActualAnchorSchurComplement.lean': schurProof.sha256,
    },
  };
  process.stdout.write(JSON.stringify(receipt, null, 2) + '\n');
}

main();
