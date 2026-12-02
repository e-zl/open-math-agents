"""Choose one witness per input by increasing prime parameter and totient fibres."""
from math import isqrt
from pathlib import Path
import sys


def prime_list(bound):
    table = bytearray([1]) * (bound + 1)
    table[:2] = bytes(2)
    for d in range(2, isqrt(bound) + 1):
        if table[d]:
            table[d*d::d] = bytes(1 + (bound-d*d)//d)
    return [i for i, is_prime in enumerate(table) if is_prime]


def choose(last, witnesses, ranks):
    if not 1000 <= last <= 50000:
        raise ValueError('expected upper bound from 1000 through 50000')
    phi = list(range(last + 1))
    for d in range(2, last + 1):
        if phi[d] == d:
            for x in range(d, last + 1, d):
                phi[x] -= phi[x]//d
    fibres = [[] for _ in phi]
    for x in range(1, last + 1):
        fibres[phi[x]].append(x)

    bound = 10*last
    primes = prime_list(bound)
    while len(primes) < last:
        bound *= 2
        primes = prime_list(bound)

    def is_prime(x):
        if x < 2:
            return False
        for d in primes:
            if d*d > x:
                return True
            if x % d == 0:
                return False
        raise ValueError('insufficient trial divisors')

    chosen = [0]*(last + 1)
    used = []
    remaining = last-84
    for p in primes:
        if p > last or remaining == 0:
            break
        r = primes[p-1]
        if not is_prime(r-p+1) or not is_prime(p*(p+1)-r):
            continue
        before = remaining
        for v in range(1, min(p-1,last//2+1)):
            if not fibres[2*v]:
                continue
            for k in fibres[p-1-v]:
                for m in fibres[2*v]:
                    n = k+m
                    if n > last:
                        break
                    if m > 2 and n >= 85 and chosen[n] == 0:
                        chosen[n] = k
                        remaining -= 1
        if before != remaining:
            used.append((p,r))
    if remaining:
        raise ValueError(f'{remaining} inputs have no witness')
    witnesses.write_text(''.join(f'{k}\n' for k in chosen[85:]))
    ranks.write_text(''.join(f'{p} {r}\n' for p,r in used))


if __name__ == '__main__':
    choose(int(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]))
