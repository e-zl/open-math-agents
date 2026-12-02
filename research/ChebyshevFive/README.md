# Five-prime inputs to the Chebyshev primality test

Pedja's conjecture asks whether an integer $n>1$ is prime exactly when the sum of $2T_{n-1}(k/2)$ over $0\le k<n$ is congruent to $-1$ modulo $n$. Here $T$ is the first-kind Chebyshev polynomial. [Original question](https://math.stackexchange.com/questions/2615963/a-congruence-involving-chebyshev-polynomials)

**If a composite passes and has exactly five distinct prime factors, its smallest prime factor exceeds 2,000.** In particular the candidate is at least $2003\cdot2011\cdot2017\cdot2027\cdot2029=33{,}414{,}480{,}527{,}657{,}263$. The full conjecture remains open.

| Range of the smallest prime | Evidence |
| --- | --- |
| 2 | The existing reduction proves every composite passing the test is odd and squarefree. [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/ff6b11eecadb06e8269de72c38c67026add8a669/reductions/mse-2615963.R3.lean) |
| 3 | Our previous kernel-checked reduction proves a candidate divisible by 3 would have at least 10,001 distinct prime factors. [Prior proof and hosted check](https://github.com/lefttosolve2/open-math-agents/pull/134657) |
| Every prime from 5 through 37 | Lean checks the original sum using residue classes of the product of the last two primes. The four larger primes are unrestricted. The direct-division proof also checks 5 and 7. [Final theorem](CertifiedResidues.lean) · [Direct proof](Certificate.lean) · [Upstream field evaluation](https://github.com/lefttosolve2/open-math-agents/blob/ff6b11eecadb06e8269de72c38c67026add8a669/proofs/mse-2615963.R3.H1.lean) |
| Every prime from 5 through 2,000 | An exact integer search exhausts 301 choices of smallest prime and 462,776,468 signed three-prime prefixes. No tuple satisfies all five local tests. [Python search](verify.py) · [C++ replay](verify_independent.cpp) · [Direct-division checks](crosscheck.py) |

## A divisibility condition without a search cutoff

For a five-prime candidate $n=\prod_{i=1}^5 p_i$ with $p_1\ge5$, every common divisor $G$ of $p_1^2-1,\ldots,p_5^2-1$ must satisfy $G\mid4(n-1)$. For example, suppose all five primes are $1$ or $-1$ modulo 5. If an odd number are $-1$, their product is $-1$ modulo 5 and cannot pass, however large the primes are. [Kernel-checked theorem](CommonDivisor.lean)

More generally, take a list of $k$ factors $x_i$ with signs $e_i\in\{1,-1\}$, put $n=\prod_i x_i$, and suppose the signed cofactor sum $S=\sum_i e_i n/x_i$ equals 1. If $x_i-e_i$ divides $n-1$ and $G$ divides every $x_i^2-1$, then $G$ divides each $(n-1)(x_i+e_i)$. Multiplying by the corresponding cofactor and summing gives $G\mid(n-1)(1+kn)$. Also $n^2\equiv1\pmod G$. Subtracting the two multiples of $G$ gives $G\mid(k-1)(n-1)$. The Lean proof uses products that omit a factor, so it also proves the list identity without division.

## Finite bounds for the four larger factors

Write $n=pstuv$ with the primes in increasing order. The upstream reduction gives a sign $e_x\in\{-1,1\}$ at each factor $x$. It requires $(x-e_x)\mid(n-1)$, $(x+e_x)\nmid(n-1)$ and $n/x\equiv e_x\pmod{x}$. Thus $S=\sum_x e_x n/x\equiv1\pmod n$. When $p\ge5$, the first reciprocal is at most $1/5$ and the other four are at most $1/6$. This makes $|S|+1<n$, so $S=1$. [Lean derivation](LocalFive.lean)

For any sorted prefix, let $P$ be its product and $A$ its signed cofactor sum, computed within that prefix. If $m$ factors remain and $b$ is the next one, the identity $S=1$ gives $|A|b\le mP+1$. For a proper nonempty prime prefix, $A$ is nonzero modulo each prefix prime. This bounds $s$, then $t$, then $u$. The local congruences at the last prime give $v(v-e_v)\mid pstu-e_v$ because the two factors on the left are coprime. With $N=pst$, this implies $v\le N$ and $v(v-1)\le Nu+1$. The same identities also show that a five-prime candidate coprime to 3 must be $1\pmod 3$. [Bounds and congruence proofs](Completion.lean)

## Two ways to recover the last pair

The signed sum is $Auv+N(dv+eu)=1$, where $d=e_u$ and $e=e_v$. The Lean checker fixes $u,d,e$ and solves the linear equation $(Au+dN)v=1-eNu$ by exact division. The coefficient cannot vanish because $Nu>1$. The checker can include extra composite choices for the last two factors because rejecting this larger set suffices. [Finite checker and soundness](FiveSmall.lean)

Both shifted factors $u-d$ and $v-e$ also divide $A+deN^2$. Indeed, the signed-sum equation gives $A+deN^2=-(A+N)(Nuv-1)+N^2(v-e)(u-d)$, and each shifted factor divides $Nuv-1$. Thus a fixed prefix and a choice of the product of the last two signs give a single integer whose divisors must contain both offsets. [Lean proof](PairDivisors.lean)

The larger Python search fixes $W=uv$. It satisfies $AW\equiv1\pmod N$ and $NW\equiv1\pmod M$, where $M$ is the least common multiple of the three prefix values $x-e_x$. If $N$ and $M$ have a common prime, the second congruence is impossible. Otherwise the two congruences select one residue class modulo $NM$. For each $W$ in the derived interval, the program computes $T=(1-AW)/N$. According to the signs, $|T|$ is either $u+v$ or $v-u$. The integer square root of $T^2-4W$ or $T^2+4W$ recovers the other value.

| Smallest prime range | Primes | Signed prefixes | Reconstructed pairs | Passing |
| --- | ---: | ---: | ---: | ---: |
| 5–1,000 | 166 | 68,368,090 | 1 | 0 |
| 1,001–1,300 | 43 | 76,044,254 | 0 | 0 |
| 1,301–1,550 | 33 | 88,083,924 | 0 | 0 |
| 1,551–1,800 | 34 | 117,350,158 | 0 | 0 |
| 1,801–2,000 | 25 | 112,930,042 | 0 | 0 |

A separate C++ implementation constructs the residue class in the opposite order, derives $u$ from the signed quadratic $e u^2-Tu+dW=0$, and tests the five congruences by modular multiplication. It uses signed 128-bit arithmetic. At this cutoff $p\le2000$, $s\le8001$ and $t\le6{,}006{,}002$, so $N<10^{14}$ and $M<2N$. Both $W\le N^2$ and $|A|W\le(2N+1)N$ follow from the search bounds. The discriminant is only evaluated for $|T|\le2N$, and the integer square root is corrected by exact comparisons. This program reproduced every count in the totals and the same tuple. [C++ replay](verify_independent.cpp)

The one reconstructed tuple is $(149,151,11251,44782349,95429851)$ with signs $(-,+,+,+,-)$. Its fourth factor leaves remainder $2{,}037{,}626$ in the required divisibility test, and its fifth factor is divisible by 11. Independently, direct division through smallest prime 43 checks all 18,844 signed prefixes before early pruning. It finds 413 signed solutions before testing prefix divisibility and agrees pair for pair with the residue-class search after that test. [Cross-check](crosscheck.py)

## How Lean checks the residue search

For each prefix $p,s,t$ and its signs, the verifier computes a residue $R$ for $W=uv$, then checks both defining congruences and $0\le R<NM$. Every candidate must satisfy $NM\mid W-R$. This follows by cancellation modulo $N$ and $M$ and the coprimality forced by the two original congruences. The checker enumerates the resulting finite range using integer division. A passing product would make $(dv+eu)^2-4deuv=(dv-eu)^2$ a square. Lean verifies that both possible discriminants fail this test throughout the stated range. The case generator divides integer intervals into adjacent blocks to limit proof-checking memory. Lean checks that the blocks cover every candidate. [Residue and discriminant proof](ResiduePairs.lean) · [Application to the original congruence](ResidueFive.lean) · [Case generation](certify_cases.py)

## Replay

Use the exact formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its Mathlib cache, and an open-math-agents checkout containing `ff6b11eecadb06e8269de72c38c67026add8a669`. From this directory run the following commands. The shell script builds in a fresh temporary directory and prints the axioms of the main theorems. The Python programs use the standard library and exact integer arithmetic.

```sh
bash replay.sh /path/to/formal-conjectures /path/to/open-math-agents
c++ -O3 -std=c++17 verify_independent.cpp -o /tmp/chebyshev-five
/tmp/chebyshev-five
python3 crosscheck.py
python3 verify.py --min-prime-from 5 --min-prime-through 2000
```
