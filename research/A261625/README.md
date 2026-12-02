# OEIS A261625

For n > 1, Zhi-Wei Sun asks whether some prime p ≤ n makes (p−1)n+1 prime. Call such a p a witness. [Original conjecture and reference table](https://oeis.org/A261625)

## Which prime can be the least witness?

Fix a prime p, a modulus M > 0 and a residue a. The following are equivalent.

1. There are arbitrarily large n congruent to a modulo M with **p as their least witness**.
2. The integers (p−1)a+1 and M are coprime.

Consequently **every prime is the least witness for infinitely many inputs**. For this special case, take n congruent to 1 modulo (p−1) factorial. Every smaller prime r then divides (r−1)n+1. For n > 1 this is a proper divisor. Dirichlet's theorem gives arbitrarily large primes (p−1)n+1 in the resulting progression.

For the general case, keep the modulus coprime to the chosen candidate's linear value. For each smaller candidate r ≥ 2, choose a fresh large prime s congruent to 1 modulo r−1. Prescribe n congruent to (s−1)/(r−1) modulo s. This makes the r-candidate divisible by s. The p-candidate stays nonzero modulo s because the difference of the two candidates is (p−r)n. Combine the new congruence with the previous one using the Chinese remainder theorem, then apply Dirichlet's theorem in the final progression. In the reverse direction, any common divisor of (p−1)a+1 and M divides the p-candidate throughout the progression, ruling out arbitrarily large prime values.

The equivalence concerns infinitely many individual inputs in each admissible class. Whether **every** n > 1 has a witness remains open.

The first-order frequency of a fixed least witness can also be computed. In an admissible class the count up to x is asymptotic to (p−1)x / (φ((p−1)M) log x). The written proof applies the prime number theorem for arithmetic progressions to fixed moduli and removes smaller witnesses with a finite sieve. The Lean files check the local sieve factors. [Derivation and references](LeastWitnessCounts.md)

## A large explicit witness

At **n = 115,516,626,147,317**, the least prime witness is **3,469**. Its linear value is **400,611,659,478,895,357**. The kernel verifies its primality with Lucas's test, using base 2 and the complete factorization of the value minus one. It rules out all smaller candidates by checking a proper divisor of the candidate or of its linear value.

## Verification

Use Lean 4.33.1, a formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its Mathlib cache, and an open-math-agents checkout containing the original statement and reduction. The replay prints each result's axiom dependencies.

```sh
bash replay.sh /path/to/formal-conjectures /path/to/open-math-agents
```

An exact C++ search matched all 10,000 counts in the OEIS reference table and found the least witness for every n from 2 through 10,000,000. A separate Rust verifier checked the chosen prime and its linear prime value, and ruled out each smaller prime by trial division. It uses the full factorization of (p−1)n to verify the selected prime value by Lucas's test, with exact trial division as a fallback. The largest least witness was **1,171**, first occurring at **n = 2,196,017**.

```sh
c++ -O3 -std=c++20 search.cpp -o search
rustc --edition=2021 -C opt-level=3 verify.rs -o verify
curl -fsSL https://oeis.org/A261625/b261625.txt -o oeis.txt
./search 10000000 oeis.txt witnesses.bin
./verify 10000000 witnesses.bin
shasum -a 256 witnesses.bin
```

The file has one unsigned 32-bit little-endian p for every n, beginning with n = 2. Its SHA-256 digest is `00930d3f7cd592e166bf7a8f0803742fab4efb1892ea45d92f8669aa2e2efa9c`.
