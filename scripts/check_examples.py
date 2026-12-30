#!/usr/bin/env python3
"""Finite upper bounds on the actual CLI examples, using two integer formulas.

This check imports no project code. It either executes the entry point or reads
the supplied build transcript. Its witnesses establish only upper divisibility
bounds. The kernel proofs independently establish the lower bounds.
"""
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path
import re
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

root = Path(__file__).resolve().parents[1]
if len(sys.argv) == 1:
    output = subprocess.check_output(
        ['lake', 'env', 'lean', '--run', 'Main.lean', 'examples'],
        cwd=root, encoding='utf-8')
elif len(sys.argv) == 2:
    output = Path(sys.argv[1]).read_text(encoding='utf-8')
else:
    sys.exit('Use check_examples.py [verification/entrypoint.txt]')

@lru_cache(None)
def divisors(n):
    ds = []
    for d in range(1, isqrt(n) + 1):
        e, rem = divmod(n, d)
        if rem == 0:
            ds.append(d)
            if e != d:
                ds.append(e)
    return tuple(ds)

@lru_cache(None)
def coefficient(n, k):
    assert n > 0 and k >= 6 and k % 2 == 0
    s = k - 5
    ds = divisors(n)
    raw = sum(d**s * (d*d - 1) * ((n//d)**2 - 1) for d in ds)
    if k == 6:
        signed = (n*n - n + 1)*sum(ds) - sum(d**3 for d in ds)
        c = 6
    else:
        signed = ((n*n + 1)*sum(d**s for d in ds)
                  - n*n*sum(d**(s - 2) for d in ds) - sum(d**(s + 2) for d in ds))
        c = 24
    assert signed == raw and raw >= 0 and raw % c == 0
    return raw // c

def window(a, b, tag, count):
    first = (b - 1) % a + 1
    ks = range(6, 16, 2) if tag == 'all' else (int(tag),)
    return gcd(*(coefficient(first + i*a, k) for i in range(count) for k in ks))

# Witness indices from the deep-lift examples in the manuscript.
deep = {('40', 2187, 3): (2190, 1589952), ('54', 3125, 5): (62505, 1946880)}
rows = re.findall(r'^(all|[0-9]+) ([0-9]+) (-?[0-9]+) -> ([0-9]+)$', output, re.M)
assert len(rows) == 50
seen = set()
extra5 = extra64 = 0
print('weight,step,shift,calculator,first5,first64,with_witnesses')
for tag, aa, bb, nn in rows:
    a, b, n = int(aa), int(bb), int(nn)
    key = (tag, a, b)
    assert a > 0 and n > 0 and key not in seen
    seen.add(key)
    x = window(a, b, tag, 5)
    y = window(a, b, tag, 64)
    z = y
    for m in deep.get(key, ()):
        assert m > 0 and (m - b) % a == 0
        z = gcd(z, coefficient(m, int(tag)))
    print(tag, a, b, n, x, y, z, sep=',')
    assert x % n == y % n == z % n == 0
    extra5 += x != n
    extra64 += y != n
    assert z == n, (key, n, z)
print('Distinct (n,k) pairs recomputed', coefficient.cache_info().currsize)
print('Rows with a strict upper bound at 5 and 64 inputs', extra5, extra64)
print('All-weight rows use weights 6, 8, 10, 12 and 14 only for upper bounds.')

# The direct table at the start of the review. All twelve values were
# already evaluated above in the two step-16 rows.
points = (7, 23, 39, 55, 71, 119)
for k, expected in [(6, (0, 0, 3584, 7680, 0, 55296)),
                    (8, (0, 0, 124544, 174720, 0, 3027456))]:
    values = tuple(coefficient(n, k) for n in points)
    assert values == expected
    assert gcd(*values[:5]) == (512 if k == 6 else 896)
    assert gcd(*values) == (512 if k == 6 else 128)
    print('Review weight', k, 'at', points, 'scores', values)
print('PASS')
