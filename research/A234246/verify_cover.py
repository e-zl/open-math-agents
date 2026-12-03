"""Verify the torus-cover seed table by independent integer arithmetic."""
from functools import lru_cache
from math import gcd, isqrt
import json
from pathlib import Path
import sys

@lru_cache(maxsize=None)
def phi(n):
    if n < 1:
        raise ValueError(n)
    remainder = n
    value = n
    for p in range(2, isqrt(n) + 1):
        if remainder % p:
            continue
        value -= value // p
        while remainder % p == 0:
            remainder //= p
    if remainder > 1:
        value -= value // remainder
    return value

def verify(path):
    rows = json.loads(path.read_text())
    radix, base = 210, 2520
    if len(rows) != base:
        raise ValueError("missing base residues")
    rays = set()
    for residue, (a, b, q, m, t, period) in enumerate(rows):
        x = pow(q, t, base)
        jump, rem = divmod(q**period - 1, base)
        if not (a > 0 and b > 0 and q >= 2 and period > 0 and t >= 0
                and phi(q) == q - 1 and a % q == b % q == 0
                and phi(a) == m and phi(b) == m*m
                and gcd(q, radix) == gcd(jump, radix) == 1 and rem == 0
                and gcd(a + 2*b*x, radix) == 1 and (a*x + b*x*x) % base == residue):
            raise ValueError((residue, rows[residue]))
        rays.add((a, b, q, m, period))
    print(f"Verified all {len(rows)} residue classes modulo {base} using {len(rays)} distinct rays.")

if __name__ == "__main__":
    verify(Path(sys.argv[1]))
