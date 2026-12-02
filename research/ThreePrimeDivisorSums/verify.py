"""Certify the absence of fifth powers (p^5+1)(q^5+1) in a rectangle.

Only exact integer arithmetic is used. The certificate generator may be
replaced: verify_row checks all of the inequalities needed for coverage.
"""

import argparse
from math import isqrt


if not __debug__:
    raise RuntimeError("Run Python without -O so every certificate is checked.")


def fifth_root(n):
    """Integer fifth root, rounded down."""
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 4) // 5)
    while True:
        y = (4 * x + n // x**4) // 5
        if y >= x:
            assert x**5 <= n < (x + 1) ** 5
            return x
        x = y


def neighbours(num, den, bound):
    """Adjacent fractions bracketing num/den with denominator at most bound."""
    a, b, c, d = 0, 1, 1, 0
    while den:
        step, remainder = divmod(num, den)
        if b + step * d > bound:
            step = (bound - b) // d
            a, b = a + step * c, b + step * d
            break
        a, b, c, d = c, d, a + step * c, b + step * d
        num, den = den, remainder
    if a * d > c * b:
        a, b, c, d = c, d, a, b
    return a, b, c, d


def covers(A, B, L, a, b, c, d):
    return (
        b > 0
        and d > 0
        and b * c == a * d + 1
        and a**5 <= A * b**5
        and B * d**5 < (c**5 - A * d**5) * L**5
    )


def make_interval(A, B, L, limit):
    # Approximate the fifth root only to choose endpoints. Neither the
    # approximation nor the continued-fraction algorithm is trusted by replay.
    precision = 16 * limit**3
    num = fifth_root(A * precision**5)
    row = []
    while L <= limit:
        bound = min(limit, L**2)
        while bound >= L:
            a, b, c, d = neighbours(num, precision, bound)
            if covers(A, B, L, a, b, c, d) and b + d > L:
                row.append((a, b, c, d))
                L = b + d
                break
            bound //= 2
        else:
            # An unusually close rational can make a one-term interval necessary.
            z = fifth_root((A * L**5 + B))
            assert z**5 < (A * L**5 + B) < (z + 1) ** 5, (A, B, L, z)
            row.append((z,))
            L += 1
    return row


def verify_interval(A, B, L, limit, row):
    for entry in row:
        if len(entry) == 1:
            (z,) = entry
            assert z**5 < (A * L**5 + B) < (z + 1) ** 5
            L += 1
        else:
            a, b, c, d = entry
            assert covers(A, B, L, a, b, c, d) and L < b + d
            L = b + d
    assert limit < L
    return len(row)


def make_row(p, limit):
    return make_interval(p**5 + 1, p**5 + 1, 5 * p**4 + 1, limit)


def verify_row(p, limit, row):
    return verify_interval(p**5 + 1, p**5 + 1, 5 * p**4 + 1, limit, row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--p-max", type=int, default=1000)
    parser.add_argument("--q-max", type=int, default=10**100)
    parser.add_argument("--all-integers", action="store_true")
    args = parser.parse_args()
    assert args.p_max >= 2 and args.q_max >= args.p_max
    sieve = bytearray(b"\x01") * (args.p_max + 1)
    for p in range(2, isqrt(args.p_max) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes(len(sieve[p * p :: p]))
    rows = intervals = singletons = 0
    for p in range(2, args.p_max + 1):
        if args.all_integers or sieve[p]:
            row = make_row(p, args.q_max)
            intervals += verify_row(p, args.q_max, row)
            singletons += sum(len(entry) == 1 for entry in row)
            rows += 1
    print(
        f"{rows} rows, {intervals} certificates ({singletons} singletons); "
        f"no fifth powers with p <= {args.p_max}, p <= q <= {args.q_max}"
    )


if __name__ == "__main__":
    main()
