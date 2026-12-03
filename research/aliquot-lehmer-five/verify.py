"""Verify certificate.json using only exact arithmetic in the Python standard library."""
from collections import Counter
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import json

FIVE = (276, 552, 564, 660, 966)
MERGERS = ((306,276,1,1),(396,276,0,1),(696,276,0,2),(780,564,0,1),
           (828,660,1,1),(888,552,0,1),(996,660,1,1))


def require(ok, description):
    if not ok:
        raise ValueError(description)


def iterate_small(n, steps):
    for _ in range(steps):
        n = sum(d for d in range(1,n) if n % d == 0)
    return n


def verify(path):
    raw = path.read_bytes()
    book = json.loads(raw)
    primes = []
    for p, witness, factors in book["primes"]:
        require(p >= 2 and (not primes or p > primes[-1]), f"prime order: {p}")
        if p <= 2048:
            require(all(p % d for d in range(2, isqrt(p)+1)), f"trial division: {p}")
        else:
            require(all(0 <= i < len(primes) for i in factors), f"Lucas dependencies: {p}")
            qs = [primes[i] for i in factors]
            require(prod(qs) == p-1 and pow(witness,p-1,p) == 1, f"Lucas order: {p}")
            require(all(pow(witness,(p-1)//q,p) != 1 for q in set(qs)), f"Lucas factors: {p}")
        primes.append(p)
    vertices = book["vertices"]
    starts = [v[0] for v in vertices]
    require(starts == sorted(set(starts)) and starts[0] == 0, "distinct ordered vertices")
    for n, j, factors in vertices:
        require(0 <= j < len(vertices), f"outgoing edge: {n}")
        if n == 0:
            require(starts[j] == 0, "zero is fixed")
            continue
        require(all(0 <= i < len(primes) and e >= 1 for i,e in factors), f"factor indices: {n}")
        fs = [(primes[i],e) for i,e in factors]
        require(len(set(p for p,_ in fs)) == len(fs) and prod(p**e for p,e in fs) == n,
                f"factorization: {n}")
        sigma = prod(sum(p**k for k in range(e+1)) for p,e in fs)
        require(sigma - n == starts[j], f"aliquot edge: {n}")
    exc = set(FIVE) | {row[0] for row in MERGERS}
    positions = book["positions"]
    require(len(positions) == 1001, "start count")
    for n, i in enumerate(positions):
        if n not in exc:
            require(0 <= i < len(vertices) and starts[i] == n, f"certified start: {n}")
        else:
            require(n not in starts, f"exception recorded in finite graph: {n}")
    for x,y,i,j in MERGERS:
        require(y in FIVE and iterate_small(x,i) == iterate_small(y,j), f"merger: {x}")
    counts = Counter()
    for n,i in enumerate(positions):
        if n in exc:
            continue
        seen = {}
        while i not in seen:
            seen[i] = len(seen)
            i = vertices[i][1]
        counts[len(seen)-seen[i]] += 1
    print(f"{len(primes)} prime certificates, {len(vertices)} closed vertices, {1001-len(exc)} certified starts.")
    print(f"Maximum {max(starts)}. Eventual periods by number of starts: {dict(sorted(counts.items()))}.")
    print(f"Seven mergers checked. Remaining representatives: {FIVE}.")
    print(f"Certificate SHA-256 {sha256(raw).hexdigest()}")


if __name__ == "__main__":
    verify(Path(__file__).with_name("certificate.json"))
