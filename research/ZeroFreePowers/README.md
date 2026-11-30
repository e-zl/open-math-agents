# How often can a power of two have no decimal zero?

Let $E(N)$ count the integers $0\le k<N$ for which the decimal expansion of $2^k$ contains no zero. For every positive integer $N$,

$$
E(N)\le 10\,N^{5841/6250}
     =10\,N^{0.93456}.
$$

In particular these exponents have natural density zero. It remains open whether they are finite and whether 86 is the largest. [OEIS A298607](https://oeis.org/A298607) · [Tanya Khovanova’s account](https://blog.tanyakhovanova.com/2011/02/86-conjecture/)

The Lean theorem `ZeroFreePowers.power_saving` proves the equivalent integer inequality $E(N)^{6250}\le 10^{6250}N^{5841}$. All the numerical inequalities used in that theorem are checked in the kernel. [Lean proof](Arithmetic.lean)

## Proof

**A suffix distinguishes the exponents.** Powers of two whose exponents lie in $[0,4\cdot5^{d-1})$ are distinct modulo $5^d$ for $d\ge1$. Indeed, if the difference of two such exponents is $k>0$, a collision would give $2^k\equiv1\bmod 5^d$. Modulo 5 this forces $k=4m$. Lifting the exponent gives $v_5(16^m-1)=1+v_5(m)$, hence $4\cdot5^{d-1}\mid k$. This also gives distinct residues modulo $10^d$.

If $k\ge4d$, then $2^k\ge16^d$. Its last $d$ digits are actual decimal places and form a multiple of $2^d$. For $N\le4\cdot5^{d-1}$ this gives

$$
E(N)\le4d+C_d(0),
$$

where $C_d(r)$ counts length-$d$ strings on the digits 1 through 9 whose values are $r$ modulo $2^d$.

**Count possible suffixes.** Write a string as $10u+a$, with final digit $1\le a\le9$. For a fixed class $r\bmod 2^{d+1}$ and digit $a$ of the same parity, its prefix must lie in the single class $5^{-1}(r-a)/2\bmod 2^d$. Write $w$ for the 32 positive integer weights listed in the proof. For each $0\le t<64$ they satisfy

$$
100000\sum_{a=1}^{9}\ \sum_{\substack{0\le u<32\\10u+a\equiv t\bmod 64}}w(u)
\ \le\ 450016\,w(t\bmod32).
$$

For $d\ge5$, every prefix class has a well-defined residue modulo 32. Applying the displayed inequality when a digit is added proves by induction that

$$
3200\cdot100000^n C_{5+n}(r)
\le w(r\bmod32)\,450016^n
\le 12{,}864{,}306\,450016^n.
$$

At $n=0$ there are at most $100000/32=3125$ values in each residue class, and $3200\cdot3125$ is at most every weight. The proof checks all 64 induction inequalities directly.

**Pass to the cutoff.** For $N\ge500$, take $n=\lfloor\log_5\lfloor N/500\rfloor\rfloor$ and $d=5+n$. Then $500\cdot5^n\le N<2500\cdot5^n=4\cdot5^{d-1}$. Only the zero residue class contributes to the power-of-two suffixes. Its weight is 10,005,674, less than $3200\cdot3127$. Write $\lambda=450016/100000$. The suffix bound and $4(5+n)\le20\lambda^n$ give $E(N)\le3147\lambda^n$. The two exact comparisons
$$
450016^{6250}\le100000^{6250}5^{5841},
\qquad 3147^{6250}\le10^{6250}500^{5841}
$$
yield the claimed constant and exponent. For $N<500$, use $E(N)\le N$ and $500^{409}\le10^{6250}$.

## Independent checks

[verify.py](verify.py) rechecks the 64 inequalities using Python integers. It also implements a separate bound using disjoint 20-digit blocks. There are at most 13,233,283,433,681 zero-free strings in any class modulo $2^{20}$. Two exact recurrences agree on every one of the 1,048,576 class counts, and widths one through five are checked by enumerating decimal strings.

For that second bound, fix a suffix of length $j$ and append a block above it. If $u,v$ both extend the suffix to a multiple of $2^{j+20}$, then $2^{j+20}\mid10^j(u-v)$, so $u\equiv v\bmod 2^{20}$. This bounds the number of extensions at every stage and gives the exponent $0.938643113\ldots$.

With Mathlib and Lean 4.33.1, run `lake env lean /path/to/Arithmetic.lean`. Run `python3 verify.py` for the independent integer checks.
