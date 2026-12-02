"""Exact search for the balanced prime triples in OEIS A297844."""

import argparse
from math import isqrt
from verify import fifth_root, make_interval, verify_interval


if not __debug__:
    raise RuntimeError("Run Python without -O so every certificate is checked.")


def prime_sieve(limit):
    table = bytearray([1]) * (limit + 1)
    table[0:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if table[p]:
            table[p * p :: p] = bytes(len(table[p * p :: p]))
    return [p for p in range(2, limit + 1) if table[p]]


def convergents(num, den):
    a, b, c, d = 0, 1, 1, 0
    while den:
        step, rem = divmod(num, den)
        a, b, c, d = c, d, step * c + a, step * d + b
        yield c, d
        num, den = den, rem


def recovered_pair(p, z, product):
    """Recover q and r from q^5+r^5 and q*r, if they exist."""
    excess = z**5 - (p**5 + 1) * product**5
    if excess <= 0 or excess % p**5:
        return None
    total = excess // p**5
    disc = total**2 - 4 * product**5
    if disc < 0:
        return None
    diff = isqrt(disc)
    if diff**2 != disc or (total - diff) % 2:
        return None
    u, v = (total - diff) // 2, (total + diff) // 2
    q, r = fifth_root(u), fifth_root(v)
    if q**5 == u and r**5 == v and q * r == product:
        return q, r
    return None


def check(p_max, q_max):
    primes = prime_sieve(max(p_max, min(p_max**3, q_max)))
    short = convergent_count = singletons = prime_count = 0
    for p in primes:
        if p > p_max:
            break
        prime_count += 1
        for q in primes:
            if q <= p:
                continue
            if q >= p**3 or q > q_max:
                break
            # The gap theorem excludes all smaller r up to this bound.
            L = max(q + 1, 5 * p**4 // (3 * q) + 1)
            H = p * q - 1
            if L > H:
                continue
            A = (p**5 + 1) * q**5 + p**5
            B = (p * q) ** 5
            row = make_interval(A, B, L, H)
            verify_interval(A, B, L, H, row)
            short += 1
            singletons += sum(len(entry) == 1 for entry in row)
        if p**3 > q_max:
            continue
        max_den = p * q_max**2
        scale = 20 * max_den**2
        num = fifth_root((p**5 + 1) * scale**5)
        for z, product in convergents(num, scale):
            if product > max_den:
                break
            if product < p**6:
                continue
            convergent_count += 1
            pair = recovered_pair(p, z, product)
            if pair:
                q, r = pair
                assert not (p**3 <= q <= q_max and q < r < p * q), (p, q, r, z)
    return prime_count, short, convergent_count, singletons


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--p-max", type=int, default=100)
    parser.add_argument("--q-max", type=int, default=10**100)
    args = parser.parse_args()
    assert 2 <= args.p_max <= args.q_max
    n, s, c, t = check(args.p_max, args.q_max)
    print(
        f"{n} primes, {s} finite q intervals ({t} individual r checks), "
        f"{c} convergents; no balanced prime triples with p <= {args.p_max}, q <= {args.q_max}"
    )
