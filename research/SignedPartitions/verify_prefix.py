"""Verify the signed partition product by direct convolution and by one modular integer product."""
from collections import Counter

DEGREE = 148
SIGN_BITS = 0xd4670454425191d2f6311a9101118018ba642860b82be9db52b1b715f51ab5ebaa9e355fd6a2541544aaeaac3ff8b2a8117ff1135552e0aaaa000535555749a2c62aaaa88401125b0baaaaaaaa4525694b0dc75637dbfec2bffffff8000007f  # part size first, then positive multiplicity, least-significant bit first

def verify():
    n = DEGREE
    bits = SIGN_BITS
    coefficients = [1] + [0] * n
    # Each coefficient counts at most 2^n signed summands (partitions inject into compositions).
    radix = 1 << (n + 3)
    modulus = radix ** (n + 1)
    product = 1
    for k in range(1, n + 1):
        old = coefficients.copy()
        factor = 1
        for m in range(1, n // k + 1):
            sign = 2 * (bits & 1) - 1
            bits >>= 1
            degree = k * m
            for i in range(degree, n + 1):
                coefficients[i] += sign * old[i - degree]
            factor += sign * radix ** degree
        product = product * factor % modulus
    assert bits == 0
    for c in coefficients:
        digit = (product + radix // 2) % radix - radix // 2
        assert digit == c and c in (-1, 0, 1)
        product = (product - digit) // radix
    return dict(sorted(Counter(coefficients).items()))

if __name__ == '__main__':
    print(DEGREE, verify())
