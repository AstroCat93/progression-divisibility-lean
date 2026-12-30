#!/usr/bin/env python3
"""Exercise the public CLI process including signed input and error exits."""
from pathlib import Path
import subprocess

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

base = Path(__file__).resolve().parents[1]
cases = [
    (('6', '5040', '4007'), 483840),
    (('all', '5040', '4007'), 120960),
    (('all', '16', '-9'), 128),
    (('10', '208', '88'), 65),
    (('all', '94208', '3072'), 1),
    (('all', '94208', '7168'), 23),
    (('7', '16', '7'), None),
    (('4', '16', '7'), None),
    (('six', '16', '7'), None),
    (('6', '0', '7'), None),
    (('all', '-16', '7'), None),
    (('all', '16', 'abc'), None),
    (('all', '16'), None)
]
for args, expected in cases:
    proc = subprocess.run(['sh', 'scripts/gcd.sh', *args],
                          cwd=base, capture_output=True, encoding='utf-8')
    print(' '.join(args), 'exit', proc.returncode, 'result', proc.stdout.strip() or '(empty)')
    if expected is None:
        assert proc.returncode == 2 and not proc.stdout.strip(), (args, proc.stderr)
        assert 'WEIGHT STEP SHIFT' in proc.stderr, (args, proc.stderr)
    else:
        assert proc.returncode == 0, (args, proc.stderr)
        assert proc.stdout.strip() == str(expected), (args, proc.stdout)
print('CLI process tests passed', len(cases))
