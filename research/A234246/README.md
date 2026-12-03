# Totient sums in arithmetic progressions

Call n represented when some integer k with 0 < k < n satisfies φ(k) + φ(n−k) = m(m+1) for a natural number m. For every modulus of the form 2ᵃ3ᵇ5ᶜ7ᵈ and every residue r, there are arbitrarily large represented integers congruent to r. The exponents can be chosen independently, including zero. The project asks whether every n > 100 is represented. [Project statement](https://lefttosolve.com/p/OeisA234246.conjecture_6.R2.H2) · [Sun’s conjecture in OEIS A234246](https://oeis.org/A234246)

## Proof

For positive a and b, choose a prime q dividing both and an m with φ(a) = m and φ(b) = m². Then for x = qᵗ, the two summands ax and bx² have totients mx and (mx)². Their sum is represented with k = ax.

The 2,520 rows of `seeds.json` give one such family and a starting exponent for each residue modulo 2,520. Across the rows there are 1,196 different families. Each row verifies that q is coprime to 210, that qᴸ = 1 + 2520u for a unit u modulo 210, and that the derivative a + 2bx at the starting exponent is also a unit modulo 210. A binomial expansion lets us choose an exponent increment to set the next base-210 digit while preserving the preceding digits. Starting sufficiently far along the family makes n exceed any prescribed bound. Every allowed modulus divides a power of 210.

`SmoothClass.lean` gives the result for independent exponents. `Smooth210.lean` contains the checked finite cover. `Radix.lean` and `Rays.lean` prove the lifting and totient arguments. `FastTable.lean` and `FastRays.lean` reuse individually proved primality certificates. `Dyadic.lean` also gives a shorter standalone proof for powers of two using eight starting cases.

## Independent finite search

A C++ totient sieve finds a witness for each of the 9,999,900 integers from 101 through 10,000,000. Among these integers the largest least k is 26,053, attained at n = 8,934,030. A second implementation uses a linear totient sieve and integer square roots to check each witness. It checks every smaller k at the reported maximum. The witness file consists of consecutive little-endian unsigned 32-bit integers and has SHA-256 `9f0e4e2077453b4040be1b9dd5befefc722489832b4b7d632795a735529eb819`.

These results leave open whether a represented integer occurs at every individual n beyond the search bound.

## Reproduce

From the pinned formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with Mathlib built, run:

```sh
bash /path/to/open-math-agents/research/A234246/replay.sh
```

From this artifact's directory, reproduce the finite search and independently check the seed table:

```sh
c++ -O3 -std=c++17 search.cpp -o /tmp/a234246-search
/tmp/a234246-search 10000000 /tmp/a234246.u32
python3 check_witnesses.py /tmp/a234246.u32 10000000
python3 verify_cover.py seeds.json
```
