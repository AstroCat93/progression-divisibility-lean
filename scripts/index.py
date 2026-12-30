#!/usr/bin/env python3
"""Check the paper-to-Lean links offline. Use --write to regenerate the index."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
if sys.argv[1:] not in ([], ['--write']):
    sys.exit('Usage: python3 scripts/index.py [--write]')


def source(path):
    return (root / path).read_text(encoding='utf-8')


def lines(path, regex):
    return [(n, m.group(1)) for n, line in enumerate(source(path).splitlines(), 1)
            if (m := re.match(regex, line))]


def unique(pairs, label):
    data = {}
    for name, line in pairs:
        if name in data:
            sys.exit(f'Duplicate {label} name {name}')
        data[name] = line
    if not data:
        sys.exit(f'Missing {label}')
    return data


decl = r'^(?:@\[[^\]]+\]\s*)?(?:theorem|lemma)\s+([^\s({:]+)'
files = sorted((root / 'Detectors').glob('*.lean'))
loc = unique(((name, (f.name, line)) for f in files
              for line, name in lines(f, decl)), 'source')
printed = [name for line, name in lines('Audit.lean', r'^#print axioms Detector\.(.+)$')]
review = [name for line, name in lines('Review.lean', r'^#check Detector\.(.+)$')]
ax = unique(((name, line) for line, name in lines('verification/axioms.txt',
            r"^'Detector\.([^']+)' (?:depends on axioms|does not depend on any axioms)")), 'axiom')
sig = unique(((name, line) for line, name in lines('verification/statements.txt',
             r'^Detector\.(\S+)\s')), 'signature')
if list(loc) != printed or set(loc) != set(ax):
    sys.exit('Disagreement among source declarations, Audit.lean and the axiom transcript')
if list(sig) != review or not set(sig) <= set(loc):
    sys.exit('Disagreement among Review.lean, the signature transcript and sources')

sections = {
    'weight_six': 'Normalization, positivity and tail invariance',
    'exists_reduced': 'Theorem 1 · Coordinates and exact formulas',
    'uniform_bound': 'Theorem 2 · Sharp bounds',
    'unit_formula': 'Theorem 3 and Proposition 1 · All prime-power cases',
    'joint_unit_table': 'Proposition 2 and the step-prime supplement',
    'realize_odd': 'Theorem 4 · Odd values',
    'finite_nesting': 'Theorem 5 · Chains and translates',
    'indistinguishable': 'Theorem 6 and Proposition 3 · Prefixes and fixed targets',
    'line_formula': 'Theorem 7 · Exact powers of two',
    'eleven_two': 'Illustrations and counterexamples',
    'productG_spec': 'Executable calculation'
}
if not set(sections) <= set(sig):
    sys.exit('A section heading has lost its anchor')
out = [
    '# Proof index', '',
    f'This index covers {len(review)} selected statements. The source and axiom',
    f'inventories agree on {len(ax)} named theorems across {len(files)} modules.',
    'Each link opens the corresponding source line, signature or axiom report.',
    'All declarations below are in the **Detector** namespace.', '',
    'See the [mathematical guide](Results.md) for scope and the',
    '[full dependency list](../verification/axioms.txt) for other results.',
]
for name in review:
    if name in sections:
        out += ['', '## ' + sections[name], '', '| Theorem | Proof | Lean output |',
                '| --- | --- | --- |']
    file, line = loc[name]
    out.append(f'| {name} | [{file} L{line}](../Detectors/{file}#L{line}) | '
               f'[Statement](../verification/statements.txt#L{sig[name]}) · '
               f'[Axioms](../verification/axioms.txt#L{ax[name]}) |')
expected = '\n'.join(out) + '\n'
dest = root / 'docs/Theorems.md'
if sys.argv[1:] == ['--write']:
    dest.write_text(expected, encoding='utf-8')
elif source(dest) != expected:
    sys.exit('Run scripts/index.py --write to refresh docs/Theorems.md')
print('Source and axiom entries checked', len(ax))
print('Linked statements checked', len(sig))
