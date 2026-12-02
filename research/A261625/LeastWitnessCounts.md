# How often is a given prime the least witness?

Let $F_s(n)=(s-1)n+1$. Fix a prime $p$, a positive modulus $M$, and a nonnegative residue $a$. Let $L_p(x;a,M)$ count the integers $2\le n\le x$ congruent to $a$ modulo $M$ whose least prime witness in A261625 is $p$. In particular $p\le n$ and $F_p(n)$ is prime.

When $\gcd(F_p(a),M)=1$, the asymptotic count is

$$
L_p(x;a,M) \sim \frac{p-1}{\varphi((p-1)M)}\frac{x}{\log x}.
$$

When the gcd exceeds one, at most one input in the progression has $F_p(n)$ prime. A prime divisor of the gcd divides every value of the strictly increasing linear form on that progression. A prime value must equal that divisor.

## Counting the candidate

Put $d=p-1$. The map $n\mapsto dn+1$ takes the inputs in this progression to the residue $da+1$ modulo $dM$. This residue is coprime to $dM$ since it is 1 modulo $d$ and coprime to $M$. The prime number theorem for arithmetic progressions, applied at $dx+1$, therefore gives the displayed main term for inputs with $F_p(n)$ prime. Removing the finitely many indices below $p$ leaves this asymptotic unchanged. [Prime number theorem for arithmetic progressions, Chapter 11](https://personal.science.psu.edu/rcv4/568s20/568chapter11.pdf)

## Removing smaller witnesses

Fix a smaller prime $r<p$ and write $e=r-1$. Choose a finite set $S$ of primes $\ell$ avoiding the divisors of $Mde(d-e)$. Modulo each $\ell$, the two linear forms $dn+1$ and $en+1$ have distinct single zeros. There are $\ell-1$ residue classes avoiding the first zero and $\ell-2$ avoiding both. The Lean file SieveFactors.lean verifies the two local counts.

Set $P=\prod_{\ell\in S}\ell$. The Chinese remainder theorem combines the local choices independently with $n\equiv a\pmod M$. For each resulting residue of $n$ modulo $MP$ that avoids the first zero at every $\ell$, $dn+1$ occupies one reduced residue class modulo $dMP$. Different choices give different classes. With $S$ fixed the prime number theorem for arithmetic progressions assigns them equal asymptotic counts. The limiting fraction of candidates with $F_p(n)$ prime that also avoid all the second zeros is therefore

$$
\prod_{\ell\in S}\frac{\ell-2}{\ell-1}.
$$

If $F_r(n)$ is prime, it avoids these second zeros except for the finitely many cases $F_r(n)=\ell\in S$. Thus the product bounds the upper limiting fraction of candidates that also have $r$ as a witness. Increasing $S$ through the eligible primes makes the bound tend to zero, since $1-u\le e^{-u}$ and the sum of reciprocal primes diverges after any finite set is removed. Each invocation of the prime number theorem uses a fixed modulus before $S$ is enlarged. [Mathlib proof of divergence of the sum of reciprocal primes](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/SumPrimeReciprocals.html)

There are only finitely many smaller primes $r<p$. The union of their exceptional sets has size $o(x/\log x)$. Subtracting it gives the claimed asymptotic for the least witness. In particular, for every fixed finite set of allowed witnesses, the set of inputs it covers has natural density zero. The asymptotic concerns a fixed $p$ as $x$ grows and gives no uniform upper bound on the least witness.

This is a written analytic proof. The Lean files verify the exact unbounded-occurrence criterion and the local residue counts.
