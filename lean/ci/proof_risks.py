#!/usr/bin/env python3
"""Advisory Lean proof-risk inventory; never a parser or a trust gate."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess


def mask(text):
    """Preserve offsets and newlines; mask strings and nested comments."""
    out = list(text)
    docs = []
    i = 0
    while i < len(text):
        start = i
        if text.startswith('--', i):
            i = text.find('\n', i)
            if i == -1:
                i = len(text)
        elif text.startswith('/-', i):
            depth = 1
            i += 2
            while i < len(text) and depth:
                if text.startswith('/-', i):
                    depth += 1
                    i += 2
                elif text.startswith('-/', i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if not depth and text.startswith('/--', start):
                docs.append((start, i))
        elif text[i] == '"':
            i += 1
            while i < len(text):
                ch = text[i]
                i += 1
                if ch == '\\' and i < len(text):
                    i += 1
                elif ch == '"':
                    break
        else:
            i += 1
            continue
        out[start:i] = ['\n' if ch == '\n' else ' ' for ch in text[start:i]]
    return ''.join(out), docs


RULES = {
    'bare-sum-comm-rewrite': (r'\brw\s*\[\s*(?:←\s*)?Finset\.sum_comm\s*[,\]]',
        'Use an explicitly typed sum exchange or a calc step.'),
    'old-matrix-transpose-name': (r'\bMatrix\.map_transpose\b',
        'Check Matrix.transpose_map and rewrite direction at the pinned Mathlib revision.'),
    'old-matrix-basic-import': (r'^[ \t]*import[ \t]+Mathlib\.LinearAlgebra\.Matrix\.Basic\b',
        'Check Mathlib.Data.Matrix.Basic at the pinned Mathlib revision.'),
    'large-prime-decide': (r'\bFact\s*\(\s*Nat\.Prime\s+\d{4,}\s*\)\s*:=\s*⟨\s*by\s+decide\s*⟩',
        'Prefer a checked norm_num primality proof where applicable.'),
}
TACTIC_LIST = re.compile(r'\b(?:simp|simpa|norm_num|rw)\s*(?:only\s*)?\[([^\]]{0,4000})\]', re.S)
BARE_FLIP = re.compile(r'(?<![\w.])flip(?![\w.\'])')
PHYSICAL_SCOPE = re.compile(r'^\s*(?:open|namespace)\b[^\n]*\bPhysicalSource\b', re.M)
DOC_COMMAND = re.compile(r'\s*(?:set_option|namespace|section|noncomputable\s+section|variable|open)\b')


def scan(path, source):
    clean, docs = mask(source)
    findings = []

    def add(rule, offset, hint):
        findings.append({'path': path, 'line': source.count('\n', 0, offset) + 1,
                         'rule': rule, 'hint': hint})

    for rule, (pattern, hint) in RULES.items():
        for match in re.finditer(pattern, clean, re.M):
            add(rule, match.start(), hint)
    if PHYSICAL_SCOPE.search(clean):
        for match in TACTIC_LIST.finditer(clean):
            for flip in BARE_FLIP.finditer(match.group(1)):
                add('ambiguous-physical-flip', match.start(1) + flip.start(),
                    'Qualify PhysicalSource.flip if the physical source involution is intended.')
    for start, end in docs:
        if DOC_COMMAND.match(clean, end):
            add('doc-before-nondeclaration', start,
                'Attach the declaration doc comment to its declaration; move options before it or use a module/ordinary comment.')
    return sorted(findings, key=lambda x: (x['line'], x['rule']))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[2])
    args = parser.parse_args()
    root = args.root.resolve()
    tracked = subprocess.check_output(['git', 'ls-files', '-z', '--', 'lean'], cwd=root).decode().split('\0')
    paths = sorted(p for p in tracked if p.endswith('.lean'))
    findings = [f for p in paths for f in scan(p, (root / p).read_text(encoding='utf-8'))]
    counts = dict(sorted(Counter(f['rule'] for f in findings).items()))
    report = {'advisory_only': True, 'commit': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=root, text=True).strip(),
              'files_scanned': len(paths), 'counts': counts, 'findings': findings}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')
    print(json.dumps({k: report[k] for k in ('advisory_only', 'commit', 'files_scanned', 'counts')}, indent=2))
    for f in findings[:40]:
        print(f"{f['path']}:{f['line']}: {f['rule']}: {f['hint']}")
    if len(findings) > 40:
        print(f'{len(findings) - 40} more findings in {args.output}')


if __name__ == '__main__':
    main()
