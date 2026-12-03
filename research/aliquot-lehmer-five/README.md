# The Lehmer five below 1,000

For the aliquot map (sum of proper divisors, with 0 fixed), a closed graph of 3,132 integers contains the full future of 989 of the 1,001 starting values from 0 through 1,000. Of these, 986 reach a fixed point and three reach a two-cycle. The largest vertex is 3463982260143725017429794136098072146586526240388.

The remaining twelve starting values reduce to the five classical Lehmer sequences. Seven exact mergers give the identification.

| Start | Representative | First common value | Steps from start | Steps from representative |
|---:|---:|---:|---:|---:|
| 306 | 276 | 396 | 1 | 1 |
| 396 | 276 | 396 | 0 | 1 |
| 696 | 276 | 696 | 0 | 2 |
| 780 | 564 | 780 | 0 | 1 |
| 828 | 660 | 1356 | 1 | 1 |
| 888 | 552 | 888 | 0 | 1 |
| 996 | 660 | 1356 | 1 | 1 |

The representatives are 276, 552, 564, 660, and 966. Their boundedness remains open. The classification is classical. See [Paul Zimmermann's aliquot-sequence records](https://members.loria.fr/PZimmermann/records/aliquot.html) and [OEIS A131884](https://oeis.org/A131884).

## Reproduce the certificate

Run `python3 verify.py` in this directory. The verifier uses integer arithmetic from the Python standard library. It checks recursive Lucas witnesses and trial division for 6,400 prime rows, every factorization, every divisor sum and successor, the start indices, the seven mergers, and the eventual period counts. The SHA-256 of `certificate.json` is `ba04003576ad7ad251f68286c0eda3a9e4395bd5b34ba1608af4f3470ea19d82`.

The Lean proof in `proofs/wp-catalan-dickson-conjecture-on-aliquot-sequences.R1.H2.R1.H1.lean` checks the prime certificates and graph edges in the kernel and proves the bound for every iterate of each covered start. Its parent reduction in `reductions/` proves the seven mergers. For starts above 1,000, strong induction reduces the question to abundant starting values whose orbit never meets the orbit of any smaller starting value. It remains to prove that each such orbit repeats.
