#!/usr/bin/env python3
"""Check source hygiene and the kernel's axiom inventory for public theorems."""
import pathlib
import re
import subprocess
import sys

root = pathlib.Path(__file__).resolve().parents[1]
files = sorted((root / 'Detectors').glob('*.lean')) + [root / 'Detectors.lean']
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
decl = re.compile(r'^(?:@\[[^\]]+\]\s*)?(?:theorem|lemma)\s+([^\s({:]+)', re.M)
forbidden = re.compile(r'\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|ofReduceBool|ofReduceNat)\b')
names = []
reachable = set()
pending = [root / 'Detectors.lean']
while pending:
    f = pending.pop()
    if f in reachable:
        continue
    reachable.add(f)
    for mod in re.findall(r'^import (Detectors\.\w+)$', f.read_text(encoding='utf-8'), re.M):
        pending.append(root / (mod.replace('.', '/') + '.lean'))
if reachable != set(files):
    sys.exit(f'Unreachable or missing source modules: {set(files) ^ reachable}')
for f in files + [root / 'Main.lean', root / 'QuickAudit.lean']:
    txt = f.read_text(encoding='utf-8')
    hit = forbidden.search(txt)
    if hit:
        sys.exit(f'Unexpected source token {hit.group(0)!r} in {f.name}')
    if f in files:
        names.extend('Detector.' + n for n in decl.findall(txt))
if not names or len(names) != len(set(names)):
    sys.exit('Empty or repeated theorem name')
source = 'import Detectors\n\n' + ''.join('#print axioms ' + n + '\n' for n in names)
if sys.argv[1:] == ['--emit']:
    (root / 'Audit.lean').write_text(source, encoding='utf-8')
    sys.exit(0)
if sys.argv[1:] not in ([], ['--all']):
    sys.exit('Usage: python3 scripts/audit.py [--emit | --all]')
if (root / 'Audit.lean').read_text(encoding='utf-8') != source:
    sys.exit('Refresh Audit.lean with python3 scripts/audit.py --emit')
if not sys.argv[1:]:
    proc = subprocess.run(['lake','env','lean','QuickAudit.lean'], cwd=root, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(proc.stdout, end='')
    proc.check_returncode()
    found = re.search(r'Union of (\d+) theorem dependencies = \[([^\]]*)\]', proc.stdout)
    if not found or int(found.group(1)) < len(names):
        sys.exit('Missing or incomplete kernel inventory')
    if {s.strip() for s in found.group(2).split(',') if s.strip()} - allowed:
        sys.exit('Unexpected dependencies')
    print(f'Inventory includes {len(names)} named public theorems in {len(files)-1} source modules.')
    sys.exit(0)
proc = subprocess.run(['lake','env','lean','Audit.lean'], cwd=root, text=True,
                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
print(proc.stdout, end='')
proc.check_returncode()
matches = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", proc.stdout))
for name in re.findall(r"'([^']+)' does not depend on any axioms", proc.stdout):
    matches[name] = ''
if set(names) != set(matches):
    sys.exit(f'Axiom inventory mismatch {set(names).symmetric_difference(matches)}')
seen = set()
for name, found in matches.items():
    used = {s.strip() for s in found.split(',') if s.strip()}
    if used - allowed:
        sys.exit(f'Unexpected axiom dependencies for {name}: {used - allowed}')
    seen |= used
print(f'Checked {len(names)} named public theorems in {len(files)-1} modules.')
print('Observed dependencies:', ', '.join(sorted(seen)) or '(none)')
