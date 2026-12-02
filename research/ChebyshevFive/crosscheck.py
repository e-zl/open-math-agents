"""Compare CRT completions with direct division for every small signed prefix."""

from itertools import product
from math import isqrt, lcm, prod

from verify import completions, passes_local, recover


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def direct(prefix, signs):
    N = prod(prefix)
    A = sum(sign * (N // x) for x, sign in zip(prefix, signs))
    t = prefix[-1]
    U = min(N - 1, (2 * N + 1) // abs(A))
    V = min(N, 1 + isqrt(N * U + 1)) if U > t else 0
    M = lcm(*(x - e for x, e in zip(prefix, signs)))
    candidates = set()
    raw = 0
    for u in range(t + 1, U + 1):
        for d, e in product((-1, 1), repeat=2):
            divisor = A * u + d * N
            if not divisor:
                continue
            v, rem = divmod(1 - e * N * u, divisor)
            if rem or not u < v <= V:
                continue
            raw += 1
            if (N * u * v - 1) % M == 0:
                candidates.add(((*prefix, u, v), (*signs, d, e)))
    return candidates, raw


def main():
    for x in range(2, 32):
        for y in range(x + 1, 64):
            for d, e in product((-1, 1), repeat=2):
                assert (x, y, d, e) in set(recover(x * y, d * y + e * x))
    # The one completion seen by the full 2,000 search exercises the positive
    # reconstruction path. The fifth factor is composite and the fourth local
    # divisibility already fails.
    factors = (149, 151, 11251, 44782349, 95429851)
    signs = (-1, 1, 1, 1, -1)
    assert (factors, signs) in completions(factors[:3], signs[:3])
    n = prod(factors)
    assert sum(sign * (n // x) for x, sign in zip(factors, signs)) == 1
    assert (n - 1) % (factors[3] - signs[3]) == 2037626
    assert factors[4] % 11 == 0 and not passes_local(factors, signs)
    agree = survived = raw = 0
    for p in range(5, 44):
        if not prime(p):
            continue
        for s in range(p + 1, 4 * p + 2):
            if not prime(s):
                continue
            for a, b in product((-1, 1), repeat=2):
                for t in range(s + 1, (3 * p * s + 1) // abs(a * s + b * p) + 1):
                    if not prime(t):
                        continue
                    for c in (-1, 1):
                        prefix, signs = (p, s, t), (a, b, c)
                        expected, raw_count = direct(prefix, signs)
                        found = set(completions(prefix, signs))
                        assert found == expected, (prefix, signs, expected, found)
                        assert all(not passes_local(fs, es) for fs, es in found)
                        raw += raw_count
                        survived += len(found)
                        agree += 1
    print(
        f"{agree} signed prefixes checked by both methods; {raw} raw signed solutions; "
        f"{survived} candidates after prefix divisibility; no local-test survivors"
    )


if __name__ == "__main__":
    main()
