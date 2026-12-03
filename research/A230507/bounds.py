"""Enclose the infimum of the sum-constraint correction over all integer targets."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
import argparse

def primes_through(limit):
    sieve = bytearray([1])*(limit+1)
    sieve[:2] = b'\0\0'
    for p in range(2, isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = b'\0'*len(range(p*p, limit+1, p))
    return [p for p in range(2, limit+1) if sieve[p]]

def forbidden(p):
    if p == 2:
        return set()
    target = (p-1)//2
    if p == 3:
        roots = [target]
    elif p % 3 == 2:
        roots = [pow(target, pow(3, -1, p-1), p)]
    elif pow(target, (p-1)//3, p) == 1:
        # Correct a cube root modulo the prime-to-three part of p-1
        # by a discrete logarithm in its cyclic 3-power subgroup.
        t, power = p-1, 1
        while t % 3 == 0:
            t //= 3
            power *= 3
        a = next(x for x in range(2, p) if pow(x, (p-1)//3, p) != 1)
        g = pow(a, t, p)
        w = pow(g, power//3, p)
        digits = {1: 0, w: 1, w*w%p: 2}
        provisional = pow(target, pow(3, -1, t), p)
        correction = target*pow(provisional, -3, p)%p
        exponent, place = 0, 1
        while place < power:
            residual = correction*pow(g, -exponent, p)%p
            digit = digits[pow(residual, power//(3*place), p)]
            exponent += digit*place
            place *= 3
        assert exponent % 3 == 0
        root = provisional*pow(g, exponent//3, p)%p
        roots = [root, root*w%p, root*w*w%p]
        assert len(set(roots)) == 3
    else:
        roots = []
    assert all(2*x**3 % p == p-1 for x in roots)
    return {target, *roots}

def finite_minimum(p, bad):
    b = len(bad)
    counts = Counter((x+y+z)%p for x,y,z in product(bad, repeat=3))
    peak = max(counts.values(), default=0)
    good_min = p*p - 3*p*b + 3*b*b - peak
    if p <= 43:
        good = set(range(p))-bad
        hist = Counter((x+y+z)%p for x,y,z in product(good, repeat=3))
        assert good_min == min(hist[n] for n in range(p))
    return Fraction(p*good_min, (p-b)**3)

def bounds(limit, certificate=None):
    if limit < 256:
        raise ValueError("the sharp tail estimate applies from 256")
    scale = 10**18
    low = high = scale
    primes = primes_through(limit)
    for p in primes:
        bad = forbidden(p)
        if certificate is not None:
            print(p, *sorted(bad), file=certificate)
        ratio = finite_minimum(p, bad)
        low = low*ratio.numerator//ratio.denominator
        high = -(-high*ratio.numerator//ratio.denominator)
    # For p >= 256 the exact-count error is <= 17/p^2.
    # Sum 1/(n*(n-1)) over all n>limit to majorize the error tail.
    tail = Fraction(17, limit)
    lo = Fraction(low, scale)*(1-tail)
    hi = Fraction(high, scale)/(1-tail)
    print(f'{len(primes)} primes through {limit}')
    print(f'{low}/{scale} <= product of local minima <= {high}/{scale}')
    print(f'{lo} <= infimum <= {hi}')
    digits = 10**7
    left = lo.numerator*digits//lo.denominator
    right = -(-hi.numerator*digits//hi.denominator)
    print(f'Outward decimal enclosure: {left//digits}.{left%digits:07d} .. {right//digits}.{right%digits:07d}')
    return lo, hi

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--limit', type=int, default=1048576)
    parser.add_argument('--certificate', type=argparse.FileType('w'))
    args = parser.parse_args()
    bounds(args.limit, args.certificate)
