# Three-prime inputs in OEIS A297844

For a positive integer $m$, write $a(m)=\sum_{d\mid m}\max(d,m/d)^5$. The conjecture asks whether $a(m)=2t^5$ forces $t$ to be prime. This note excludes equality for the following families with three distinct prime factors $m=pqr$, ordered $p<q<r$. [Original sequence](https://oeis.org/A297844)

| Hypotheses | Verification |
| --- | --- |
| $p\le13$ and $q\le10^{100}$, for every $r>q$ | The Lean kernel checks the full statement in `PrimeTriples.no_triple`. |
| $p\le100$ and $q\le10^{100}$, for every $r>q$ | Exact integer computation covering both $r<pq$ and $r>pq$. |
| $p\le10^6$ and $q\le10^{100}$, for every $r>pq$ | Exact integer computation. It covers 78,498 possible smallest primes in 235,659 certified intervals. |
| $q\le5p^4$ and $r>pq$, for all $p$ | Elementary gap between consecutive fifth powers, checked in Lean. |

For example, the third and fourth rows together exclude every $r>pq$ triple with $q\le5\times10^{24}$. All four exclusions are independent of Bennett's theorem. The conjecture for general composite inputs remains open.

## Divisor formulas

If $r>pq$, divisor pairing gives $a(m)/2=r^5(p^5+1)(q^5+1)$. Hence $a(m)=2t^5$ holds for some integer $t$ precisely when $(p^5+1)(q^5+1)=z^5$ for some integer $z$. If $q\le5p^4$, the product lies strictly between $(pq)^5$ and $(pq+1)^5$. The divisor-pairing lemmas come from ordinarybob's earlier submission. [Earlier pairing proof](https://github.com/lefttosolve2/open-math-agents/pull/133921) · [Lean formulas and gap proofs](Triples.lean)

If $r<pq$, the four larger divisors are $pq,pr,qr,pqr$. The equation becomes

$$
z^5=(p^5+1)(qr)^5+p^5(q^5+r^5).
$$

Consecutive fifth powers now force $3qr>5p^4$. Also $z$ is coprime to $qr$, by reduction modulo $q$ and $r$. When all three primes are odd and different from 11, the equation forces $22\mid z$. [Lean proofs](Triples.lean)

## How the finite certificates cover huge intervals

For $z^5=Aq^5+B$, choose fractions $a/b,c/d$ with $bc-ad=1$. Checking $a^5\le Ab^5$ and $Bd^5<(c^5-Ad^5)L^5$ puts $a/b<z/q<c/d$ for every solution with $q\ge L$. The positive integers $bz-aq$ and $cq-dz$ satisfy $d(bz-aq)+b(cq-dz)=q$, so $q\ge b+d$. Repeating this step covers an interval with no rounding error. The bounds concern every integer in the interval. [Certificate checker](verify.py) · [Lean soundness proof](Triples.lean)

For $r<pq$ the formal proof uses the same argument with denominator $qr$. When $L\le q\le H$, that denominator is at most $pH^2$, and $(q^5+r^5)L^5\le2(qr)^5$. A list of adjacent rational fractions bounds $z/(qr)$. An intermediate fraction with an admissible denominator is ruled out whenever its numerator and denominator violate the equation modulo $p^5$. The rational $z/(qr)$ is already reduced. [Interval checker in Lean](Balanced.lean) · [Main theorem](CertifiedTriples.lean)

The independent Python check uses continued fractions in the range $q\ge p^3$. Set $x=z/(qr)$ and $\alpha=(p^5+1)^{1/5}$. The balanced equation gives $0<x-\alpha\le 2p/(5q^5)$, so $(qr)^2(x-\alpha)\le 2p^3/(5q)\le2/5$. With $D=pq_{\max}^2$ and $C=20D^2$, replace $\alpha$ by $\lfloor C\alpha\rfloor/C$. The distance to $x$ is then strictly less than $1/(2(qr)^2)$. Legendre's theorem guarantees that $x$ occurs among the convergents of this rational. For each convergent $u/v$, the code tests whether $v=qr$ and $(u^5-(p^5+1)v^5)/p^5=q^5+r^5$ are compatible, using an integer square root and two integer fifth roots. The run through $p\le100$ covered 396,480 finite middle-prime intervals and tested 8,276 convergents. [Exact verifier](verify_balanced.py) · [Mathlib's Legendre criterion](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/DiophantineApproximation/Basic.html#Real.exists_rat_eq_convergent)

## Uniqueness for fixed smallest prime in the separated case

Bennett's Theorem 1.1 also gives a qualitative result without a size cutoff. For any fixed positive $A$, at most one positive $q$ can satisfy $A(q^5+1)=y^5$. Given two solutions, let $g$ be the gcd of the two fifth roots. Then $A\mid g^5$. Setting $B=g^5/A$ and dividing both roots by $g$ yields two positive solutions of $Bu^5-q^5=1$. Bennett's uniqueness gives the same $q$. Apply this to $A=p^5+1$. Lean verifies the deduction with Bennett's published theorem as an explicit hypothesis. [Theorem 1.1](https://personal.math.ubc.ca/~bennett/B-Crelle2.pdf) · [Lean deduction](Triples.lean)

## Reproduce

Use the project's pinned formal-conjectures checkout and its Mathlib cache. The second checkout supplies the registered statement from its Git tree. The script builds in a temporary directory and prints the axioms of the named results.

```sh
bash replay.sh /path/to/formal-conjectures /path/to/open-math-agents
python3 verify.py --p-max 1000000
python3 verify_balanced.py --p-max 100
```
