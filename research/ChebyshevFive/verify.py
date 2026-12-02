"""Exhaust the five-prime signed cofactor and divisibility conditions."""

from math import gcd, isqrt, lcm
from bisect import bisect_right
from collections import Counter
import argparse


if not __debug__:
    raise RuntimeError("Run Python without -O.")


def primes_to(n):
    s = bytearray([1]) * (n + 1)
    s[:2] = bytes(2)
    for a in range(2, isqrt(n) + 1):
        if s[a]:
            s[a * a :: a] = bytes(len(s[a * a :: a]))
    return [p for p in range(2, n + 1) if s[p]]


def recover(W, T):
    """Return sorted (u,v,sign_u,sign_v) with u*v=W and sign_u*v+sign_v*u=T."""
    if T == 0:
        return
    sign = 1 if T > 0 else -1
    S = abs(T)
    for same in (True, False):
        disc = S * S + (-4 if same else 4) * W
        if disc < 0:
            continue
        root = isqrt(disc)
        if root * root != disc:
            continue
        total, diff = (S, root) if same else (root, S)
        if (total - diff) % 2:
            continue
        u, v = (total - diff) // 2, (total + diff) // 2
        if u > 0 and v > u and u * v == W:
            yield u, v, sign, sign if same else -sign


def completions(factors, signs):
    p, s, t = factors
    N = p * s * t
    A = sum(e * (N // v) for v, e in zip(factors, signs))
    M = lcm(*(v - e for v, e in zip(factors, signs)))
    U = min(N - 1, (2 * N + 1) // abs(A))
    if U <= t or gcd(N, M) != 1:
        return
    V = min(N, 1 + isqrt(N * U + 1))
    w0 = pow(A, -1, N)
    inv = pow(N, -1, M)
    period = N * M
    residue = w0 + N * (((inv - w0) * inv) % M)
    low = (t + 1) * (t + 2)
    start = low + (residue - low) % period
    for W in range(start, U * V + 1, period):
        T = (1 - A * W) // N
        for u, v, d, e in recover(W, T):
            if not t < u <= U or v > V:
                continue
            yield (*factors, u, v), (*signs, d, e)


def passes_local(factors, signs):
    n = factors[0] * factors[1] * factors[2] * factors[3] * factors[4]
    return all(
        (n - 1) % (x - e) == 0 and (n - 1) % (x + e) != 0 and (n // x - e) % x == 0
        for x, e in zip(factors, signs)
    )


def search(limit, first=5):
    # After choosing p, s <= 4p+1. After choosing s, t is largest
    # when the first two signs differ and s-p is smallest (at least 2).
    sieve_limit = max(10, 3 * limit * (limit + 2) // 2 + 2, 4 * limit + 1)
    table = primes_to(sieve_limit)
    stats = Counter()
    hits = []
    for pi, p in enumerate(table):
        if p < max(5, first):
            continue
        if p > limit:
            break
        stats["first_primes"] += 1
        for s in table[pi + 1 : bisect_right(table, 4 * p + 1)]:
            for a in (-1, 1):
                for b in (-1, 1):
                    if (s - b) % p == 0:
                        continue
                    A = a * s + b * p
                    tmax = (3 * p * s + 1) // abs(A)
                    assert tmax <= sieve_limit
                    for t in table[bisect_right(table, s) : bisect_right(table, tmax)]:
                        for c in (-1, 1):
                            stats["signed_prefixes"] += 1
                            for fs, es in completions((p, s, t), (a, b, c)):
                                stats["pairs_after_reconstruction"] += 1
                                if passes_local(fs, es):
                                    hits.append((fs, es))
    return stats, hits


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-prime-through", type=int, default=100)
    parser.add_argument("--min-prime-from", type=int, default=5)
    args = parser.parse_args()
    counts, hits = search(args.min_prime_through, args.min_prime_from)
    print(dict(counts), "survivors", hits)
