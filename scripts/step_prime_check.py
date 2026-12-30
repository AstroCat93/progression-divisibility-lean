#!/usr/bin/env python3
"""Supplemental two-weight certificate. Standard Python 3.10+, no archive needed.
Run with: python3 -I -B step_prime_check.py
Uses exact integer arithmetic and the finite-difference proof in the report.
"""
from functools import lru_cache
from math import gcd, isqrt
from collections import Counter

if not __debug__:
    raise RuntimeError("Do not disable assertions.")


def order(n, p):
    if n == 0:
        return float("inf")
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def primes_of(n):
    d = 2
    while d*d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        yield n


def divisors(n):
    for d in range(1, isqrt(n)+1):
        if n % d == 0:
            yield d
            if d*d != n:
                yield n//d


def coeff(n, k):
    # Original convolution, without any local reductions.
    assert n >= 1 and k >= 6 and k % 2 == 0
    s = k-5
    tot = sum(d**s*(d*d-1)*((n//d)**2-1) for d in divisors(n))
    value, extra = divmod(tot, 6 if s == 1 else 24)
    assert not extra
    return value


@lru_cache(None)
def split(A, B, p):
    D = gcd(A, B)
    a = A//D
    L = D
    while (r := gcd(L, a)) > 1:
        L //= r
    U = D//L
    return U, a, B//U, order(a, p), order(L, p)


def square_odd(C, a):
    # a is the odd part of the reduced step. Euler and Hensel are enough.
    return all(pow(C, (q-1)//2, q) == 1 for q in primes_of(a))


@lru_cache(maxsize=4096)
def moments(U, p, j, s, Q):
    # Enumerate the (small) divisors of U, then use a separate p^j.
    # Every U in this calculation is small or supplied explicitly as a power.
    if U == 1:
        ds = (1,)
    elif U == p**order(U, p):
        ds = tuple(p**i for i in range(order(U, p)+1))
    else:
        ds = tuple(divisors(U))
    assert not j or U % p
    out = []
    for i, l in ((s,0), (s,2), (s+2,0), (s+2,2)):
        base = sum(pow(d,i,Q)*pow(U//d,l,Q) for d in ds)
        local = sum(pow(p,i*b+l*(j-b),Q) for b in range(j+1))
        out.append(base*local % Q)
    return tuple(out)


def pair(m, x, y, s, Q):
    a,b,c,d = m
    x2,y2 = x*x % Q, y*y % Q
    return (pow(x,s,Q)*(a-b*y2-c*x2+d*x2*y2)
            +pow(y,s,Q)*(a-b*x2-c*y2+d*x2*y2)) % Q


def root_order(m, T):
    a,b,c,d = m
    return a-(b+c)*T+d*T*T


def nodes(p, f, C, Q, degree):
    # Per residue class, degree+1 terms of an arithmetic progression suffice.
    step = min(Q,p**max(f,1))
    starts = (C % step,) if f else range(1,p)
    for i in range(min(degree+1,Q//step)):
        for a in starts:
            yield a+i*step


@lru_cache(maxsize=32768)
def fixed_test(p, w, s, m, f, C, square):
    """x^(s+2) P_h(x,T/x) has degrees at most 2s+4 and s+2."""
    Q = p**w
    Ts = tuple(nodes(p, f, C, Q, s+2))
    for x in nodes(p, 0, 0, Q, 2*s+4):
        inv = pow(x,-1,Q)
        for T in Ts:
            if pair(m, x, T*inv % Q, s, Q):
                return False
    if p == 2 and square and (C-1) % 2**min(f,3) == 0:
        # Central term after stripping z^s has degree 2 in T=z^2.
        z0 = C if f >= 3 else 1
        for i in range(3):
            if root_order(m,z0+i*2**max(f,3)) % Q:
                return False
    return True


def guaranteed(A, B, p, k, e):
    """Exact certificate of p^e | G_k(A,B) at the specified precision."""
    assert A >= 1 and k >= 6 and k % 2 == 0 and e >= 0
    if not e:
        return True
    s = k-5
    w = e+order(6 if s == 1 else 24, p)
    Q = p**w
    U,a,C,f,d = split(A,B,p)
    # For j>=w moments stabilize and the odd-part square test uses only parity.
    for j in ((0,) if f else range(d,max(d,w)+2)):
        other = a//p**f
        ok = p == 2 and square_odd(C*pow(2,-j,other),other)
        m = moments(U,p,j,s,Q)
        # Keep C modulo p^f for the global and local square conditions.
        if not fixed_test(p,w,s,m,f,C % p**f,ok):
            return False
    return True


def local(A,B,p,k):
    e = 0
    while guaranteed(A,B,p,k,e+1):
        e += 1
    return e


def cutoff(p,e):
    """Number of successive weights starting at 8, with 6 separate."""
    w = e+order(24,p)
    r = max(0,(w-2)//2)
    if p == 2:
        return r+(w+2)//3-1
    return r+((p-1)//2)*(w-int(p == 3))


def comparison(A,B,p,upper):
    # The actual finite sample only bounds the required minimum from above.
    # Establish its exact value, then use a coefficientwise weight recurrence.
    e = upper
    while e > 0 and not (guaranteed(A,B,p,6,e) and guaranteed(A,B,p,10,e)):
        e -= 1
    if e:
        for i in range(cutoff(p,e)):
            k = 8+2*i
            if k != 10 and not guaranteed(A,B,p,k,e):
                return e,k
    return e,None


def minimality():
    # Minimize by A first, then test EVERY shift and step prime at A=208.
    limit = 208
    upto = 20*limit
    sample = [0]+[gcd(coeff(n,6),coeff(n,10)) for n in range(1,upto+1)]
    count = Counter()
    failures = []
    stats = Counter()
    for A in range(2,limit+1):
        for B in range(A):
            bound = gcd(*sample[B or A::A])
            assert bound
            for p in primes_of(A):
                E = order(bound,p)
                e,bad = comparison(A,B,p,E)
                count["all"] += 1
                count["nonreduced"] += gcd(A,B) != 1
                count["below"] += A < limit
                count["positive"] += bool(e)
                count["refined"] += E != e
                if e:
                    stats[p] += 1
                if bad:
                    failures.append((A,B,p,e,bad))
    # Independent count by prime divisibility, instead of factoring each A.
    def expected_count(high):
        return sum(p*i for p in range(2,high+1)
                   if all(p%d for d in range(2,isqrt(p)+1))
                   for i in range(1,high//p+1))
    assert count["all"] == expected_count(208) == 42594
    assert count["below"] == expected_count(207) == 42178
    assert failures == [(208,56,13,1,8),(208,88,13,1,8)], failures
    print("All shifts at every step prime",dict(count))
    print("Positive minima of 6 and 10 by step prime",dict(sorted(stats.items())))
    print("Failures (A,B,p,E,first weight dropping below E)",failures)

def primitive_probe(p,g,s,x,T,Q):
    """Sum the contributions for de=p^g directly, independent of moments()."""
    y = T*pow(x,-1,Q) % Q
    def phi(i,j):
        return pow(i,s,Q)*(i*i-1)*(j*j-1)
    return sum(phi(p**b*x,p**(g-b)*y)+phi(p**b*y,p**(g-b)*x)
               for b in range(g+1)) % Q


def higher_three():
    # b>=lambda+1. Exhaust every unit x at T=1, one power above the
    # asserted minimum. Also force the product away from 1, at several depths.
    tally = 0
    for g,m in [(1,4),(1,6),(1,12),(1,18),(1,36),(1,90),(1,144),(1,198),
                (2,108),(2,162),(2,324),(2,810)]:
        s,r,t = m-1,2*g,order(m,3)
        u = m//3**t
        lam = 2+min(r,t)+int(r==t and u%3==1)+int(r==t and u%9==4)
        assert lam < s
        Q = 3**(lam+1)
        best = min(order(primitive_probe(3,g,s,x,1,Q),3)
                   for x in range(1,Q) if x%3)
        tally += Q-Q//3
        assert best == lam, (g,m,best,lam)
        for depth in {1,lam-1,lam}:
            assert order(primitive_probe(3,g,s,1,1+3**depth,Q),3) == depth
        if r == t:
            print("Tie at 3: g, m, u mod 9, numerator order",g,m,u%9,best)
    print("Complete unit checks at 3",tally)


def dyadic():
    # Test the independent closed form at T=1 and the sharpness witnesses.
    for s in (1,3,5,7,9,11,13,29,65):
        for x in range(1,128,2):
            X = x*x
            R = (X-1)*((4+2**s)*X*(X**(s-1)-1)-(1+2**(s+2))*(X**(s+1)-1))
            mod = 2**24
            assert R % mod == pow(x,s+2,mod)*primitive_probe(2,1,s,x,1,mod) % mod
            if x > 1:
                assert order(R,2) >= 2*order(X-1,2)+1+int(s%4==3)
                if s%4 == 1:
                    assert order(R,2) == 2*order(X-1,2)+1
            if x == 3 and s == 5:
                assert R == -531442560
    rows = 0
    for a in (1,3,4,5,7,8,9,10,12,18):
        A = 2**a
        Bs = set(range(A)) if a <= 8 else {0,2,-2,2+512,2-512,2+A,2**(a-1)}
        if a >= 9:
            Bs.update(2**g*c for g in (1,2,a-4) for c in
                      [1,3,5,7,9,15,17,31,33,65,129,257,-1,-3,-7,-13])
        for B in sorted(Bs):
            vals = [local(A,B,2,k) for k in (6,8,10,12,14,18,22)]
            e = min(vals)
            assert (min(vals[:2]) > e) == (a>=9 and B%512==2), (a,B,vals)
            assert all(min(vals[i],vals[j])==e for i in (0,1) for j in (2,4,5,6))
            assert comparison(A,B,2,e) == (e,None)
            if B%A and B%2==0:
                g = order(B,2)
                f,C = a-g,B//2**g
                b = min(f,order(C-1,2))
                pred = (1 if f>=3 and C%8==7 else min(4,b-3)
                        if g==1 and f>=3 and C%8==1 else 0)
                assert e == pred, (a,B,vals,pred)
            rows += 1
    print("Dyadic cases including both signs and high lifts",rows)


def examples():
    for A,B,p,expected in [
          (81,9,3,[0,1,1,1,1]), (81,36,3,[1,0,0,0,0]),
          (512,2,2,[6,5,4,5,4]), (64,4,2,[0,0,1,1,1]),
          (96,4,2,[0,0,0,0,0]), (96,68,2,[1,1,1,1,1]),
          (288,114,2,[7,4,5,4,5]), (208,56,13,[1,0,1,1,0]),
          (208,88,13,[1,0,1,1,0])]:
        got = [local(A,B,p,k) for k in range(6,16,2)]
        assert got == expected, (A,B,got)
        for i,e in enumerate(expected):
            # Each reported valuation is actually realized on a positive input.
            assert any(order(coeff(B+t*A,6+2*i),p)==e for t in range(1,65))
        print("A, B, p and orders at 6 to 14",A,B,p,got)
    # For k=12 the minimum on 512n+2 first occurs at n=63.
    assert all(order(coeff(2+512*t,12),2)>5 for t in range(63))
    assert order(coeff(2*127**2,12),2)==5
    for B,n in [(56,56),(88,920)]:
        assert order(coeff(B,6),13)==order(coeff(B,10),13)==1
        assert n%208==B and coeff(n,8)%13==(5 if n==56 else 7)
        print("Explicit 13-adic witness",B,coeff(B,6),coeff(B,10),n,coeff(n,8))
    whole = [gcd(*(coeff(1024+2048*i,k) for i in range(1,6))) for k in range(6,16,2)]
    assert whole == [2047,2047,2047,2047,1]
    print("Five-input upper bounds at (2048,1024)",whole)


if __name__ == "__main__":
    examples()
    dyadic()
    higher_three()
    minimality()
    print("PASS")
