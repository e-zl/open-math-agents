# Semiprime multiplicities in OEIS A105020

For any natural numbers K and B, there is a row c greater than B with more than K distinct semiprime values strictly between the triangular indices T(c) and T(c+1). For every row, the number of such values equals the number of unordered prime partitions of 2c+2, counting a repeated prime once. The question of whether every positive row has a witness remains equivalent to Goldbach’s conjecture. [Original sequence](https://oeis.org/A105020) · [Project problem](https://lefttosolve.com/p/OeisA105020.conjecture)

At offset t in the range 1 through c, the entry is (t+1)(2c+1−t). Its two factors sum to 2c+2 and are both greater than one. The smaller prime in each Goldbach partition identifies the offset uniquely. The entries strictly increase across these offsets, so the number of positions also counts distinct values. Michael Hiebl posed the sequence question, and Wesley Ivan Hurt recorded the Goldbach correspondence. The formalization uses the project's existing row factorization. [Earlier reduction](../../reductions/OeisA105020.conjecture.R1.lean) · [OEIS A228553](https://oeis.org/A228553)

The unbounded-multiplicity proof counts ordered pairs of odd primes up to N. There are at most 2(2N+1) possible pairs consisting of the sum and the ordering of the primes. Chebyshev’s lower bound for the prime count forces some such class to have arbitrarily many pairs. For a fixed sum and ordering, the smaller prime identifies the pair. A row with more than K+B entries lies beyond B. The argument proves existence without assuming Goldbach.

## Reproduce the proof

Use the project's formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its Mathlib dependencies available. From that checkout run the following command using the path to this artifact.

```sh
bash /path/to/open-math-agents/research/A105020/replay.sh
```

`GoldRows.lean` proves the prime-counting estimate and unbounded numbers of positions. `GoldCount.lean` proves the count identity and unbounded numbers of distinct values. The axiom reports for all three main theorems contain only `propext`, `Classical.choice`, and `Quot.sound`.
