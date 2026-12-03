# Binary Ducci cycles at prime-square widths

Let D replace each bit in a cyclic word by its sum modulo two with the next bit. For every odd prime p below 1,048,576, the map at width p² has at least two distinct nonzero cycle lengths. The same conclusion holds at every odd width divisible by any such p². The Lean proof applies to the project's original definition of a nonzero periodic configuration and its minimal period.

The existing reduction by @mwiederrecht proves that uniformity descends to every nontrivial divisor and characterizes equal orders of two. This forces any uniform prime square to satisfy the base-two Wieferich congruence. A kernel-checked sieve leaves 1093 and 3511 below the cutoff. The former is eliminated using the reduction's even-order theorem.

At width 3511² = 12,327,121 set T = (2¹⁷⁵⁵ − 1)/7 and start with the adjacent pair of bits encoded by the integer 3. The pair returns after 7T steps. XOR its seven images at times 0, T, …, 6T. The resulting configuration is fixed after T steps, and bit 3 is set because only the image at 2T contributes there. The original pair moves at 2T. Thus the period of the XOR divides 2T, while the period of the pair does not. Binary jumps use the identity D^(2^s) = I + shift^(2^s). Independently, the Python replay counts 6,157,248 set bits in the fixed configuration.

The remaining project hypothesis asks for a nonzero orbit sum and a moved pair at a divisor of the Fermat period for larger candidate primes. The general prime-square case and the separate case of two distinct primes remain open. The supplementary reflection theorem proves that any common nonzero cycle length at an odd width is divisible by that width.

## Replay

The two project files are under `reductions/oeis-a138004.R1.H1.R1.lean` and `proofs/oeis-a138004.R1.H1.R1.H1.lean`. With the project's pinned formal-conjectures checkout and Mathlib already built, run from the repository root:

```sh
tools/check.sh reductions/oeis-a138004.R1.H1.R1.lean /tmp/ducci-reduction.json
tools/check.sh proofs/oeis-a138004.R1.H1.R1.H1.lean /tmp/ducci-finite.json
python3 research/A138004/verify_walk.py
```

Set `OMA_FC` if the formal-conjectures checkout is outside the project's default location. Both submission files compile against the upstream sources at `cba9d3fb332ccab597ae2d7a02f72d48b7788295`. The independent replay uses the Python standard library. The SHA-256 of the fixed binary word, stored little-endian in ceil(12,327,121/8) bytes, is `e36a7f5bd30de06c38a1d0d05fa40a68fc58fdc374489eb02c1fe5a45208c5f4`.

The OEIS conjecture concerns all odd widths with a common nonzero period. Dorais and Klyve's published base-two Wieferich search gives a much higher external arithmetic cutoff. The bound above is independently checked in Lean. [OEIS A138004](https://oeis.org/A138004) · [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/133070) · [Dorais and Klyve](https://cs.uwaterloo.ca/journals/JIS/VOL14/Klyve/klyve3.html)
