#!/usr/bin/env python3
"""Generate candidate target literals; Lean independently certifies every value."""

import argparse
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import re
import sys


DIGITS = '0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_'


def number(text):
    result = 0
    for char in text:
        result = result * 64 + DIGITS.index(char)
    return result


def signed(value):
    return value // 2 if value % 2 == 0 else -(value // 2 + 1)


def fraction(text):
    fields = text.split('.')
    def ids(value):
        return tuple(number(value[i:i+2]) for i in range(0, len(value)//2*2, 2))
    return (Fraction(signed(number(fields[0])), number(fields[1])),
            ids(fields[2]), ids(fields[3]))


def polynomial(text):
    result = {}
    for term in filter(None, text.split('.')):
        encoded = number(term[:3])
        exponent = tuple(encoded // 8**i % 8 for i in range(6))
        coefficient = Fraction(signed(number(term[3:])))
        result[exponent] = result.get(exponent, Fraction(0)) + coefficient
    return {e: q for e, q in result.items() if q}


def rat(value):
    if value.denominator == 1:
        return f'({value.numerator} : Rat)'
    return f'(({value.numerator} : Rat) / {value.denominator})'


def nat_list(values):
    return '[' + ','.join(map(str, values)) + ']'


def lean_poly(name, terms):
    if not terms:
        return f'private def {name} : S := []\n'
    encoded = [f'    (fun i => ({nat_list(e)} : List Nat).getD i.val 0, {rat(q)})'
               for e, q in terms]
    return f'private def {name} : S :=\n  [\n' + ',\n'.join(encoded) + ']\n'


def vector(values, indent='  '):
    return '![' + (',\n'+indent+'  ').join(values) + ']'


def cube(values):
    planes = []
    for a in range(8):
        rows = ['![' + ','.join(str(values[64*a+8*b+c]) for c in range(8)) + ']'
                for b in range(8)]
        planes.append('![' + ',\n      '.join(rows) + ']')
    return '![' + ',\n    '.join(planes) + ']'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repo', nargs='?', type=Path,
                        default=Path(__file__).resolve().parents[2])
    parser.add_argument('--json', type=Path,
                        help=('Export the candidate polynomial inventory after generation or '
                              'a successful --check; this requested export is also written in '
                              'check mode.'))
    parser.add_argument('--check', action='store_true',
                        help=('Compare committed Lean/manifest bytes without changing them; '
                              'an optional --json export is written only after a successful check.'))
    args = parser.parse_args()
    text = (args.repo / 'lean/Brent/Paper2/Archive/Transport/TransportLineData.lean').read_text()
    fields = {int(i): bytes(map(int, filter(None, raw.split(',')))).decode('ascii')
              for i, raw in re.findall(r'def field(\d+) : Field 10 :=\s*⟨\[([\d,]*)\]', text)}
    assert set(fields) == set(range(981))
    dictionary = [polynomial(fields[i]) for i in range(266)]

    @lru_cache(None)
    def expand(scalar, factors):
        result = {(0,)*6: scalar} if scalar else {}
        for factor in factors:
            next_result = {}
            for a, x in result.items():
                for b, y in dictionary[factor].items():
                    exponent = tuple(u+v for u, v in zip(a, b))
                    next_result[exponent] = next_result.get(exponent, Fraction(0)) + x*y
            result = {e: q for e, q in next_result.items() if q}
        return tuple(sorted(result.items(), key=lambda item: sum(e*64**i for i, e in enumerate(item[0]))))

    records = [fraction(fields[267+i]) for i in range(512)]
    num_inputs = list(dict.fromkeys((q, factors) for q, factors, _ in records))
    den_inputs = list(dict.fromkeys(factors for _, _, factors in records))
    assert len(num_inputs) == 218 and len(den_inputs) == 47
    num_index = {x: i for i, x in enumerate(num_inputs)}
    den_index = {x: i for i, x in enumerate(den_inputs)}
    num_indices = [num_index[q, factors] for q, factors, _ in records]
    den_indices = [den_index[factors] for _, _, factors in records]
    num_values = [expand(q, factors) for q, factors in num_inputs]
    den_values = [expand(Fraction(1), factors) for factors in den_inputs]

    def json_terms(poly):
        return [{'exponents': e, 'numerator': q.numerator, 'denominator': q.denominator}
                for e, q in poly]

    inventory = json.dumps({
        'status': 'generated candidates; Lean bindings are authoritative',
        'equation_order': '64*a+8*b+c',
        'numerator_indices': num_indices,
        'denominator_indices': den_indices,
        'numerator_inputs': [{'scalar_num': q.numerator, 'scalar_den': q.denominator,
                              'factors': factors} for q, factors in num_inputs],
        'denominator_inputs': den_inputs,
        'numerators': [json_terms(x) for x in num_values],
        'denominators': [json_terms(x) for x in den_values],
    }, indent=2) + '\n'

    output = [
        'import Brent.Paper2.Archive.Ambient.Residual\n'
        'import Brent.Paper2.Archive.Transport.SourceReader\n'
        'import Brent.Paper2.Archive.SparseExponentTable\n\n'
        'import Brent.Paper2.Archive.KernelReflexivity\n'
        'import Mathlib.Tactic.FinCases\n\n'
        '/-! Reusable projected target values, certified against the unchanged archive.\n'
        'The 512 fraction records select 218 numerator and 47 denominator expansions.\n'
        'Each distinct expansion is kernel-checked once; each coordinate only checks\n'
        'its original parsed scalar and factor lists. No sampled or replacement target\n'
        'is introduced: `original_eq_values` starts at the original `projectedCheck`. -/\n'
        'namespace Brent.Paper2.Archive.AmbientChart.ProjectedSource\n'
        'open SparseRat SparsePullback TransportCheck ActualTransport\n'
        'open scoped AmbientChart\n\n'
        'set_option Elab.async false\n\n'
        'def readLine (i : Nat) : List Nat := TransportLineData.lineList.getD i []\n\n'
        'def readerData : Data := SourceReader.fromReader readLine\n\n'
        'theorem actual_eq_readerData : actual = readerData :=\n'
        '  SourceReader.actual_eq_reader\n\n'
        'def targetNum (a b c : Fin 8) : S :=\n'
        '  SourceReader.numeratorAt readLine (SourceReader.tensorAt readLine (a,b,c))\n\n'
        'def targetDen (a b c : Fin 8) : S :=\n'
        '  SourceReader.denominatorAt readLine (SourceReader.tensorAt readLine (a,b,c))\n'
    ]
    output += [lean_poly(f'numerator{i:03}', p) for i, p in enumerate(num_values)]
    output += [lean_poly(f'denominator{i:02}', p) for i, p in enumerate(den_values)]
    output.append('private def numeratorScalar : Fin 218 → Rat :=\n  ' + vector([rat(q) for q, _ in num_inputs]) + '\n')
    output.append('private def numeratorFactors : Fin 218 → List Nat :=\n  ' + vector([nat_list(fs) for _, fs in num_inputs]) + '\n')
    output.append('private def denominatorFactors : Fin 47 → List Nat :=\n  ' + vector([nat_list(fs) for fs in den_inputs]) + '\n')
    output.append('private def numeratorBasisValue : Fin 218 → S :=\n  ' + vector([f'numerator{i:03}' for i in range(218)]) + '\n')
    output.append('private def denominatorBasisValue : Fin 47 → S :=\n  ' + vector([f'denominator{i:02}' for i in range(47)]) + '\n')
    output.append('private def numeratorIndex : Fin 8 → Fin 8 → Fin 8 → Fin 218 :=\n  ' + cube(num_indices) + '\n')
    output.append('private def denominatorIndex : Fin 8 → Fin 8 → Fin 8 → Fin 47 :=\n  ' + cube(den_indices) + '\n')
    output.append('''
private def fractionValue (a b c : Fin 8) : Factored :=
  ⟨numeratorScalar (numeratorIndex a b c),
    numeratorFactors (numeratorIndex a b c),
    denominatorFactors (denominatorIndex a b c)⟩

def targetNumValue (a b c : Fin 8) : S :=
  numeratorBasisValue (numeratorIndex a b c)

def targetDenValue (a b c : Fin 8) : S :=
  denominatorBasisValue (denominatorIndex a b c)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem numerator_basis_binding (i : Fin 218) :
    SourceReader.expandAt readLine (numeratorScalar i) (numeratorFactors i) =
      numeratorBasisValue i := by
  fin_cases i <;> apply eq_of_tableExponents <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem denominator_basis_binding (i : Fin 47) :
    SourceReader.expandAt readLine 1 (denominatorFactors i) =
      denominatorBasisValue i := by
  fin_cases i <;> apply eq_of_tableExponents <;> kernel_rfl
''')
    for a in range(8):
        output.append(f'''set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem fraction_binding{a} (b c : Fin 8) :
    SourceReader.tensorAt readLine ({a},b,c) = fractionValue {a} b c := by
  fin_cases b <;> fin_cases c <;> kernel_rfl
''')
    output.append('''private theorem fraction_binding (a b c : Fin 8) :
    SourceReader.tensorAt readLine (a,b,c) = fractionValue a b c := by
  fin_cases a
''')
    output.extend(f'  · exact fraction_binding{a} b c\n' for a in range(8))
    output.append('''
theorem targetNum_binding (a b c : Fin 8) :
    targetNum a b c = targetNumValue a b c := by
  change SourceReader.expandAt readLine
    (SourceReader.tensorAt readLine (a,b,c)).scalar
    (SourceReader.tensorAt readLine (a,b,c)).numerator = _
  simp only [fraction_binding a b c, fractionValue]
  exact numerator_basis_binding (numeratorIndex a b c)

theorem targetDen_binding (a b c : Fin 8) :
    targetDen a b c = targetDenValue a b c := by
  change SourceReader.expandAt readLine 1
    (SourceReader.tensorAt readLine (a,b,c)).denominator = _
  simp only [fraction_binding a b c, fractionValue]
  exact denominator_basis_binding (denominatorIndex a b c)

theorem actual_targetNum_binding (a b c : Fin 8) :
    actual.tensorNum (a,b,c) = targetNumValue a b c :=
  (congrArg (fun d : Data => d.tensorNum (a,b,c)) actual_eq_readerData).trans
    (targetNum_binding a b c)

theorem actual_targetDen_binding (a b c : Fin 8) :
    actual.tensorDen (a,b,c) = targetDenValue a b c :=
  (congrArg (fun d : Data => d.tensorDen (a,b,c)) actual_eq_readerData).trans
    (targetDen_binding a b c)

def readerCheck (a b c : Fin 8) : Bool :=
  eqCheck (targetDen a b c * residual (pivots 0 a) (pivots 1 b) (pivots 2 c))
    (denominator * targetNum a b c)

/-- Transport the two source fields before applying the checker. Keeping
`Data` out of the checker congruence prevents reduction of the full archived
data record while Lean matches the endpoints of the equality. -/
theorem original_eq_reader (a b c : Fin 8) :
    AmbientChart.projectedCheck a b c = readerCheck a b c := by
  have hden : actual.tensorDen (a,b,c) = targetDen a b c :=
    congrArg (fun d : Data => d.tensorDen (a,b,c)) actual_eq_readerData
  have hnum : actual.tensorNum (a,b,c) = targetNum a b c :=
    congrArg (fun d : Data => d.tensorNum (a,b,c)) actual_eq_readerData
  unfold AmbientChart.projectedCheck readerCheck
  exact congrArg₂
    (fun den num : S =>
      eqCheck (den * residual (pivots 0 a) (pivots 1 b) (pivots 2 c))
        (denominator * num)) hden hnum

theorem original_eq_values (a b c : Fin 8) :
    AmbientChart.projectedCheck a b c =
      eqCheck (targetDenValue a b c * residual (pivots 0 a) (pivots 1 b) (pivots 2 c))
        (denominator * targetNumValue a b c) := by
  unfold AmbientChart.projectedCheck
  exact congrArg₂
    (fun den num : S =>
      eqCheck (den * residual (pivots 0 a) (pivots 1 b) (pivots 2 c))
        (denominator * num))
    (actual_targetDen_binding a b c) (actual_targetNum_binding a b c)

end Brent.Paper2.Archive.AmbientChart.ProjectedSource
''')
    path = args.repo / 'lean/Brent/Paper2/Archive/Ambient/ProjectedSource.lean'
    rendered = '\n'.join(output)
    source_path = args.repo / 'lean/Brent/Paper2/Archive/Transport/TransportLineData.lean'
    manifest_path = args.repo / 'lean/ci/projected-source-manifest.json'
    manifest = {
        'schema_version': 1,
        'generator': 'lean/ci/generate_projected_source.py',
        'generator_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'source': 'lean/Brent/Paper2/Archive/Transport/TransportLineData.lean',
        'source_sha256': hashlib.sha256(source_path.read_bytes()).hexdigest(),
        'output': 'lean/Brent/Paper2/Archive/Ambient/ProjectedSource.lean',
        'output_sha256': hashlib.sha256(rendered.encode()).hexdigest(),
        'entries': 512,
        'unique_fraction_records': len(set(records)),
        'unique_numerator_inputs': len(num_inputs),
        'unique_denominator_inputs': len(den_inputs),
        'unique_numerator_terms': sum(map(len, num_values)),
        'unique_denominator_terms': sum(map(len, den_values)),
        'maximum_numerator_terms': max(map(len, num_values)),
        'maximum_denominator_terms': max(map(len, den_values)),
        'verification': 'Deterministic generation only; this manifest does not record a Lean compilation.',
    }
    targets = [(path, rendered), (manifest_path, json.dumps(manifest, indent=2) + '\n')]
    if args.check:
        changed = [str(p) for p, expected in targets
                   if not p.exists() or p.read_text() != expected]
        if changed:
            print(json.dumps({'status': 'generated_output_mismatch', 'paths': changed}, indent=2))
            sys.exit(1)
    else:
        for target, contents in targets:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(contents)
    if args.json is not None:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(inventory)
    print(json.dumps({'status': 'deterministic_check_passed' if args.check else 'candidates_generated',
                      'lean_file': str(path), 'bytes': len(rendered.encode()),
                      'numerator_inputs': len(num_inputs), 'denominator_inputs': len(den_inputs),
                      'numerator_terms': sum(map(len,num_values)), 'denominator_terms':sum(map(len,den_values)),
                      'manifest': str(manifest_path),
                      'json': str(args.json) if args.json else None}, indent=2))


if __name__ == '__main__':
    main()
