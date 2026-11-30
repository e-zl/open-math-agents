"""Exact residue counts for fixed-width decimal strings using only digits 1 to 9."""
from array import array
from itertools import product
from math import log


def zero_free_blocks(width: int) -> array:
    """Histogram of width-digit strings modulo 2**width."""
    counts = array("Q", [1])
    for digits in range(1, width + 1):
        modulus = 1 << digits
        previous = modulus // 2
        inverse = pow(5, -1, previous) if previous > 1 else 0
        current = array("Q")
        for residue in range(modulus):
            first = 1 if residue % 2 else 2
            count = sum(
                counts[(((residue - digit) // 2) * inverse) % previous]
                for digit in range(first, 10, 2)
            )
            current.append(count)
        assert sum(current) == 9**digits
        counts = current
    return counts


def forward_histogram(width: int) -> array:
    """Append each possible final digit, scattering counts into their residues."""
    counts = array("Q", [1])
    for digits in range(1, width + 1):
        modulus = 1 << digits
        new = array("Q", [0]) * modulus
        for prefix, count in enumerate(counts):
            base = 10 * prefix
            for digit in range(1, 10):
                new[(base + digit) % modulus] += count
        counts = new
    return counts


def independent_histogram(width: int) -> list[int]:
    """Enumerate strings directly. Only used for small widths."""
    counts = [0] * (1 << width)
    for digits in product(range(1, 10), repeat=width):
        value = 0
        for digit in digits:
            value = 10 * value + digit
        counts[value % len(counts)] += 1
    return counts


if __name__ == "__main__":
    for width in range(1, 6):
        assert list(zero_free_blocks(width)) == independent_histogram(width)
    weights = [10005674, 12229076, 10000000, 12724435, 10000000, 12229076,
               10005674, 12864306, 10036749, 12260192, 10036785, 12754454,
               10030059, 12260372, 10030051, 12864278, 10005646, 12235731,
               10012324, 12729804, 10012324, 12235731, 10005646, 12864278,
               10030051, 12260372, 10030059, 12754454, 10036785, 12260192,
               10036749, 12864306]
    for t in range(64):
        successors = [weights[u] for u in range(32) for a in range(1, 10)
                      if (10 * u + a) % 64 == t]
        assert 100000 * sum(successors) <= 450016 * weights[t % 32]
    assert 450016**6250 < 5**5841 * 100000**6250
    assert 3147**6250 <= 10**6250 * 500**5841
    assert 500**409 <= 10**6250
    print("32 weights and all 64 inequalities verified; exponent < 0.93456")
    width = 20
    counts = zero_free_blocks(width)
    assert counts == forward_histogram(width)
    largest = max(counts)
    exponent = log(largest) / (width * log(5))
    print(f"width={width} max={largest} first_maximizer={counts.index(largest)}")
    print(f"sum={sum(counts)} exponent={exponent:.10f}")
    assert largest**1000 < 5**(939*width)
