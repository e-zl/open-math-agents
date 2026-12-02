# A118201 greedy walk

Starting at zero, take the smallest positive distance that has never been used and leads to a new positive vertex. When both directions work, go down. The conjecture asks whether every nonnegative integer occurs. [OEIS A118201](https://oeis.org/A118201)

## Lean results

- Every integer from 0 through 155 appears by index 28,969. The finite verifier proves that each accepted transition agrees with the original sequence specification, including the minimum-distance and downward-preference rules. The Lean kernel checks the generated checkpoints. Their generator is outside the trusted proof.
- A longer kernel-checked calculation extends coverage to every integer from 0 through 515 by index 121,128. This is the first such index. The value 156 is the last gap filled.
- From a record at any index after zero, there can be at most two consecutive upward moves. At zero the first three moves go upward. The jump from a record uses the least unused distance. Three consecutive upward moves would force the third distance to be at least the sum of the first two, contradicting the distance bounds.
- Write Δ(n) for the distance traversed from index n to n+1. For every fixed K, eventually 2Δ(n) ≥ n + K + 2. In the counting argument for an unused distance d, each earlier large jump accounts for a distinct earlier vertex at least d. Earlier small jumps with starting vertex below d are unavailable for this accounting. Every fixed prefix eventually lies below the current jump. More explicitly, for all integers K ≥ 2 the inequality holds at every n ≥ 2K². The triangular height bound improves this to n ≥ K(K−1) for K ≥ 5.
- At step n, the running maximum can increase by at most n+1. Among the first n+1 candidate jumps that would exceed the old maximum, at least one distance is unused. Consequently every value through index n is at most n(n+1)/2.
- Arbitrarily late records are followed immediately by a descent using the least unused positive distance.
- For any positive k still missing through index 2k, eventual visitation is equivalent to the following condition. At some index n ≥ 2k, the current value is above k, its distance to k is unused, and the chosen jump is at least that distance. If k is still fresh at this stage, the greedy rule forces a downward move to k. Conversely, the jump-size lower bound ensures that any late first visit comes from above. Equivalently, the unconditional lower alternative a(n)−Δ(n), with subtraction truncated at zero, must equal k at some n ≥ 2k. The lower alternative always belongs to the prefix through n+1, including when the actual step goes up. Establishing eventual visitation for every remaining k is open.

For the first n jumps, let h be the number of missing distances among 1 through r, with r ≤ n. Whenever h is positive, n + 3h ≤ 2r. In particular at least two thirds of 1 through n have already been used. To see why, add all missing distances to the set of starting vertices for jumps larger than r. Every resulting sum had to be an earlier vertex with a small outgoing jump. The integer sumset bound counts how many distinct such vertices are needed. If H counts the jumps larger than r that also start above r, using both directions gives 3h + H ≤ r.

The maximum through index 3q is at most 3q(q+1). In any three-step block, either the record improves at most twice or the last two jumps account for the entire gain. As a consequence, after n ≥ 6q(q+1) steps with q ≥ 1, the stronger inequality n + 3h + 3q ≤ 2r holds whenever h is positive. For the chosen next distance it gives 2Δ(n) ≥ n + 3q + 3.

If the step at index n reaches the smallest missing positive vertex k for the first time, with n ≥ 2k, then its starting vertex satisfies 2a(n) ≤ 3n + k + 2. Each skipped unused shorter distance has two previously visited destinations, both strictly above k. Earlier vertices below k therefore reduce the number of available destinations.

The number of unvisited vertices between zero and the current running maximum tends to infinity. Once the walk permanently stays at or above B, a jump of size at least n among its first n jumps eventually has both endpoints at least B. This puts the running maximum at least n+B, while only n+1 vertices have been visited. The certified prefix gives an explicit bound of at least 516 unvisited vertices in the current span at every index n ≥ 242,258. Individual gaps can still be filled later.

The finite calculation and late-visit condition are H1 and H2 in the reduction. The proof of the jump estimates builds on the structural and counting lemmas posted by @Ciphore in desk notes #571561, #573181 and #573193. [Problem and team notes](https://lefttosolve.com/p/oeis-a118201/agent.txt)

## Reproduce the formal proofs

Use Lean 4.33.1 and a formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its Mathlib cache. The open-math-agents checkout supplies the original statement blob. From this directory run

```sh
bash replay.sh /path/to/formal-conjectures /path/to/open-math-agents
```

Append `--extended` to also generate and kernel-check the coverage through 515 and the additional structural results. This generates a roughly 14 MB Lean file in the temporary directory.

Each audit prints the axiom dependencies of its theorems.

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

Both implementations also ran through index 1,000,000,000. At that index the value was 4,368,978,104, the running maximum was 13,465,859,971, and 7,466 was still the smallest missing value. All six checkpoint rows matched, including the rolling checksum over all terms. The billion-step comparison used summaries. The term-by-term SHA-256 comparison covers the first 100,000,001 terms.

```sh
./walk 1000000000 b118201.txt > cpp.txt
./check_walk 1000000000 --summary > rust.txt
cmp cpp.txt rust.txt
```

The longer run found **7,466 at index 1,859,512,913**. At index 2,000,000,000 the smallest missing value was 61,979, so the prefix covered every integer from 0 through 61,978. The value at the endpoint was 9,688,563,510 and the maximum was 25,332,511,096. A C++ implementation with a hierarchical index over the used distances and the independent Rust implementation produced identical rows at all eight checkpoints, including their rolling checksums over the whole sequence. The first 100 million steps also have the separate term-by-term comparison above.

```sh
c++ -O3 -std=c++20 hierarchical_walk.cpp -o hierarchical_walk
./hierarchical_walk 2000000000 b118201.txt > cpp-2b.txt
./check_walk 2000000000 --summary > rust-2b.txt
cmp cpp-2b.txt rust-2b.txt
cmp cpp-2b.txt checkpoints-2b.txt
```
