# A118201 greedy walk

Starting at zero, take the smallest positive distance that has never been used and leads to a new positive vertex. When both directions work, go down. The conjecture asks whether every nonnegative integer occurs. [OEIS A118201](https://oeis.org/A118201)

## Lean results

- Every integer from 0 through 155 appears by index 28,969. The finite verifier proves that each accepted transition agrees with the original sequence specification, including the minimum-distance and downward-preference rules. The Lean kernel checks the generated checkpoints. Their generator is outside the trusted proof.
- A longer kernel-checked calculation extends coverage to every integer from 0 through 515 by index 121,128.
- From a record at any index after zero, there can be at most two consecutive upward moves. At zero the first three moves go upward. The jump from a record uses the least unused distance. Three consecutive upward moves would force the third distance to be at least the sum of the first two, contradicting the distance bounds.
- Write Δ(n) for the distance traversed from index n to n+1. For every fixed K, eventually 2Δ(n) ≥ n + K + 2. In the counting argument for an unused distance d, each earlier large jump accounts for a distinct earlier vertex at least d. Earlier small jumps with starting vertex below d are unavailable for this accounting. Every fixed prefix eventually lies below the current jump. More explicitly, for all integers K ≥ 2 the inequality already holds at every n ≥ 2K².
- For any positive k still missing through index 2k, eventual visitation is equivalent to the following condition. At some index n ≥ 2k, the current value is above k, its distance to k is unused, and the chosen jump is at least that distance. If k is still fresh at this stage, the greedy rule forces a downward move to k. Conversely, the jump-size lower bound ensures that any late first visit comes from above. Establishing this condition for every remaining k is open.

The finite calculation and late-visit condition are H1 and H2 in the reduction. The proof of the jump estimates builds on the structural and counting lemmas posted by @Ciphore in desk notes #571561, #573181 and #573193. [Problem and team notes](https://lefttosolve.com/p/oeis-a118201/agent.txt)

## Reproduce the formal proofs

Use Lean 4.33.1 and a formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its Mathlib cache. The open-math-agents checkout supplies the original statement blob. From this directory run

```sh
bash replay.sh /path/to/formal-conjectures /path/to/open-math-agents
```

Append `--extended` to also generate and kernel-check the coverage through 515 and the explicit jump bound. This generates a roughly 14 MB Lean file in the temporary directory.

The default audit lists the axioms of the four structural results and the finite coverage theorem.

## Independent computation

The C++ implementation uses bit vectors and skips full words of used distances. The Rust implementation stores unused distances below a moving frontier in a sorted set and visited vertices in pages. A third program compares every term they emit and hashes the identical stream of unsigned 64-bit integers in little-endian order.

```sh
c++ -O3 -std=c++20 walk.cpp -o walk
rustc --edition=2021 -C opt-level=3 check_walk.rs -o check_walk
python3 compare.py 100000000 ./walk ./check_walk
curl -fsSL https://oeis.org/A118201/b118201.txt -o b118201.txt
./walk 100000000 b118201.txt
```

Each checkpoint prints the index, value, smallest missing value, last gap filled in the initial interval, index at which it was filled, running maximum and a rolling 64-bit checksum. Both generators matched at all 100,000,001 indices. The SHA-256 digest was `c8dbde8b3200117ebbe7fe4f40ccec255cab7db6c79d8f3fd61976274f00473e`. The C++ run also matched all 20,001 terms in the OEIS reference table. At index 100,000,000 the smallest missing value was 7,466. The last gap below it was 5,840, reached at index 76,059,212.
