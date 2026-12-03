"""Verify all forbidden-residue certificates and recompute the infimum enclosure."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path

def primes(limit):
    smallest = [0]*(limit+1)
    seen = []
    for n in range(2, limit+1):
        if smallest[n] == 0:
            smallest[n] = n
            seen.append(n)
            yield n
        for p in seen:
            if p > smallest[n] or p*n > limit:
                break
            smallest[p*n] = p

def check(line, p):
    values = list(map(int, line.split()))
    if not values or values[0] != p:
        raise ValueError(f"missing or incorrect prime {p}")
    bad = set(values[1:])
    if len(bad) != len(values)-1 or any(not 0 <= x < p for x in bad):
        raise ValueError(f"invalid residues at {p}")
    if p == 2:
        assert not bad
        return Fraction(1)
    linear = (p-1)//2
    cubic = {x for x in bad if (2*pow(x,3,p)+1)%p == 0}
    d = gcd(3, p-1)
    # The d-to-one cube map on its image tests completeness of the root list.
    expected = d if pow(linear, (p-1)//d, p) == 1 else 0
    assert len(cubic) == expected and cubic | {linear} == bad
    hist = Counter()
    for a,b,c in combinations_with_replacement(sorted(bad), 3):
        weight = 1 if a == c else 3 if a == b or b == c else 6
        hist[(a+b+c)%p] += weight
    b = len(bad)
    assert sum(hist.values()) == b**3
    delta = b**3 - p*max(hist.values(),default=0)
    return 1 + Fraction(delta,(p-b)**3)

def verify(path, limit):
    if limit < 256:
        raise ValueError('minimum cutoff is 256')
    scale = 10**35
    lo = hi = scale
    count = 0
    with path.open() as inp:
        for p in primes(limit):
            factor = check(inp.readline(),p)
            assert factor > 0
            lo = lo*factor.numerator//factor.denominator
            hi = (hi*factor.numerator + factor.denominator-1)//factor.denominator
            count += 1
        if inp.read().strip():
            raise ValueError('unexpected trailing primes')
    tail = Fraction(17,limit)
    low,high = Fraction(lo,scale)*(1-tail), Fraction(hi,scale)/(1-tail)
    if limit == 1048576:
        assert Fraction(4926386,10**7) < low < high < Fraction(4926547,10**7)
    print(f'Checked {count} primes through {limit}.')
    print(f'Lower endpoint {low}. Upper endpoint {high}.')

if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('certificate',type=Path)
    parser.add_argument('--limit',type=int,default=1048576)
    args = parser.parse_args()
    verify(args.certificate,args.limit)
