# OEIS A235682

For n = k + m with k positive and m > 2, put p = φ(k) + φ(m)/2 + 1 and let r be the p-th prime, indexed from 1. A representation counts when p, r − p + 1 and p(p+1) − r are all prime. Zhi-Wei Sun conjectured positivity for every n > 84. [Original sequence and reference table](https://oeis.org/A235682)

## Formal results

- A Lean proof gives a representation for every n from 85 through 1,000, completing hypothesis H1 of @goldjoshua81-dev's reduction of @JeremyDevs's statement. Seven values of p suffice, namely 41, 61, 71, 89, 271, 281 and 293. The kernel verifies each prime's rank by counting primes below it, checks all three primality conditions, and computes each witness's totients. [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/136479)
- A separate Lean proof verifies all inputs from 85 through **50,000**. It checks 49,916 witnesses using 44 prime parameters, with largest p = 10,993. It certifies the required prime ranks in segments and verifies every totient and prime test against the original definitions.
- No fixed bound on either summand can cover the open tail. For every K there is an infinite arithmetic progression of n along which every representation has **both** k > K and m > K. This already follows from primality of the first parameter p. For each offset j ≤ K, assign a distinct prime congruent to 1 modulo twice (K+1) factorial. The Chinese remainder theorem makes n − j divisible by its assigned prime. Then φ(n − j) is divisible by twice (K+1) factorial. If k ≤ K, the resulting p has the proper divisor φ(k)+1. If m ≤ K, it has the proper divisor φ(m)/2+1. The theorem describes a restriction on any representation along the progression. Existence along the whole progression remains open.
- Arbitrarily long consecutive intervals also admit no representation with a summand at most K. For each prescribed width the starting indices include a whole infinite arithmetic progression.
- For fixed K, the inputs that have any representation with a summand at most K have natural density zero. To see this, put D = 2(K+1)! and let E count the t < N with D not dividing φ(t). The elementary divisor argument bounds the number of such inputs below N by (K+1)E. Dressler's Theorem 1 gives E/N → 0, by applying it to each prime power dividing the fixed D. The finite inequality and the deduction from this analytic premise were checked in Lean. [R. E. Dressler, A property of the φ and σⱼ functions, Theorem 1](https://www.numdam.org/article/CM_1975__31_2_115_0.pdf)
- Each representation satisfies n ≤ 2 + 8(p−2)². This gives an explicit version of Sun's observation that the full conjecture requires infinitely many prime parameters passing all three tests.
- When k > 2, φ(m) is divisible by 4. When k is 1 or 2, φ(m) is 2 modulo 4. For p ≠ 3 the two derived primes add to p²+1. Unless one equals 3, both are 1 modulo 3 and the p-th prime is congruent to p modulo 3.

Run the proofs using Lean 4.33.1 and a formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its Mathlib cache. The open-math-agents checkout supplies the two original source blobs.

```sh
bash replay.sh /path/to/formal-conjectures /path/to/open-math-agents
```

Append `--extended` to generate and replay the 49,916-witness certificate through 50,000. The Python programs supply candidates and split them into modules. The Lean kernel verifies them.

## Independent finite computation

A C++ search found a representation for every n from **85 through 50,000,000**. A separate Rust program read all 49,999,916 witnesses and checked them using independent totient factorization, prime enumeration and Lucas primality tests, with exact trial division as a fallback. There were 13,995 distinct prime parameters among the recorded witnesses. The search matched all 10,000 exact counts in Sun's OEIS table. It selected the least working positive k for each n and the largest selected k was 14,483, at n = 33,452,559. The progression theorem shows why no fixed cutoff for k will continue to work indefinitely.

```sh
c++ -O3 -std=c++20 search.cpp -o search
rustc --edition=2021 -C opt-level=3 verify.rs -o verify
curl -fsSL https://oeis.org/A235682/b235682.txt -o oeis.txt
./search 50000000 oeis.txt witnesses.bin
./verify 50000000 witnesses.bin
shasum -a 256 witnesses.bin
```

The certificate stores one unsigned 32-bit little-endian k per input, in ascending order of n and starting at n = 85. Its SHA-256 digest is `0d22be7f5263621f0558144bf7a1650ff95999239fe265c10d8192877b1d1b4d`. The finite computation leaves the unrestricted conjecture open.
