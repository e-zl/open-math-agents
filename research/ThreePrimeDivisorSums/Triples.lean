import OMAStatements.S_oeis_a297844
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace PrimeTriples
open Finset OMA.S_oeis_a297844 ArithmeticFunction
open scoped ArithmeticFunction

/- The next three divisor-pairing lemmas are from the sibling reduction in
https://github.com/lefttosolve2/open-math-agents/pull/133921 (Apache-2.0). -/
theorem split_divisors (prime cofactor : ℕ) (primality : prime.Prime) (positive : 0 < cofactor) :
    (prime * cofactor).divisors = cofactor.divisors ∪ cofactor.divisors.image (prime * ·) := by
  ext divisor
  rw [mem_union, mem_image]
  have nonzero := (Nat.mul_pos primality.pos positive).ne'
  constructor
  · intro present
    have divides := (Nat.mem_divisors.mp present).1
    by_cases multiple : prime ∣ divisor
    · obtain ⟨smaller, rfl⟩ := multiple
      exact Or.inr ⟨smaller, Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left primality.pos divides,
        positive.ne'⟩, rfl⟩
    · have coprime := (primality.coprime_iff_not_dvd.mpr multiple).symm
      exact Or.inl (Nat.mem_divisors.mpr ⟨coprime.dvd_of_dvd_mul_left divides, positive.ne'⟩)
  · rintro (present | ⟨smaller, present, rfl⟩)
    · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp present).1.trans (Nat.dvd_mul_left _ _), nonzero⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left prime (Nat.mem_divisors.mp present).1, nonzero⟩

theorem split_disjoint (prime cofactor : ℕ) (positive : 0 < cofactor) (larger : cofactor < prime) :
    Disjoint cofactor.divisors (cofactor.divisors.image (prime * ·)) := by
  rw [Finset.disjoint_left]
  intro divisor present image
  obtain ⟨small, member, rfl⟩ := mem_image.mp image
  have upper := Nat.le_of_dvd positive (Nat.mem_divisors.mp present).1
  have smallPositive := Nat.pos_of_mem_divisors member
  have lower := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < prime) smallPositive) (Nat.dvd_mul_right prime small)
  omega

theorem separated_formula (prime cofactor : ℕ) (primality : prime.Prime)
    (positive : 0 < cofactor) (larger : cofactor < prime) :
    a (prime * cofactor) = 2 * (prime ^ 5 * ∑ divisor ∈ cofactor.divisors, divisor ^ 5) := by
  have injective : Function.Injective (prime * ·) := fun _ _ => Nat.eq_of_mul_eq_mul_left primality.pos
  rw [a, split_divisors prime cofactor primality positive, sum_union (split_disjoint prime cofactor positive larger),
    sum_image (fun _ _ _ _ eq => injective eq)]
  have smallSum : (∑ divisor ∈ cofactor.divisors, max divisor (prime * cofactor / divisor) ^ 5) =
      prime ^ 5 * ∑ divisor ∈ cofactor.divisors, divisor ^ 5 := by
    calc
      _ = ∑ divisor ∈ cofactor.divisors, prime ^ 5 * (cofactor / divisor) ^ 5 := by
        apply sum_congr rfl
        intro divisor mem
        have div := (Nat.mem_divisors.mp mem).1
        have small := Nat.le_of_dvd positive div
        have nonzero := Nat.pos_of_mem_divisors mem
        have quotientPositive := Nat.div_pos small nonzero
        have lower := Nat.le_of_dvd (Nat.mul_pos primality.pos quotientPositive) (Nat.dvd_mul_right prime (cofactor / divisor))
        rw [Nat.mul_div_assoc prime div, max_eq_right (by omega), mul_pow]
      _ = _ := by rw [← Finset.mul_sum, Nat.sum_div_divisors cofactor (fun divisor => divisor ^ 5)]
  have largeSum : (∑ divisor ∈ cofactor.divisors, max (prime * divisor) (prime * cofactor / (prime * divisor)) ^ 5) =
      prime ^ 5 * ∑ divisor ∈ cofactor.divisors, divisor ^ 5 := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro divisor mem
    have bound := Nat.div_le_self cofactor divisor
    have lower := Nat.le_of_dvd (Nat.mul_pos primality.pos (Nat.pos_of_mem_divisors mem)) (Nat.dvd_mul_right prime divisor)
    rw [Nat.mul_div_mul_left _ _ primality.pos, max_eq_left (by omega), mul_pow]
  rw [smallSum, largeSum, two_mul]

lemma cancel_fifth {s p v : ℕ} (hs : 0 < s) (h : s^5 * v = p^5) :
    ∃ y : ℕ, v = y^5 := by
  have hd : s^5 ∣ p^5 := ⟨v, h.symm⟩
  obtain ⟨y,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : (5:ℕ) ≠ 0)).mp hd
  rw [mul_pow] at h
  exact ⟨y, Nat.eq_of_mul_eq_mul_left (pow_pos hs _) h⟩


/-- The exact obstruction for a largest prime above the product of the other two. -/
theorem triple_iff {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hlarge : p * q < r) :
    (∃ t, a (r * (p*q)) = 2*t^5) ↔ ∃ z, (p^5+1)*(q^5+1) = z^5 := by
  have prime_sum (s : ℕ) (hs : s.Prime) : ArithmeticFunction.sigma 5 s = s^5+1 := by
    rw [sigma_apply, hs.divisors, sum_pair (Ne.symm hs.one_lt.ne')]
    simp [Nat.add_comm]
  have hf := separated_formula r (p*q) hr (Nat.mul_pos hp.pos hq.pos) hlarge
  rw [← sigma_apply, isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr
    (fun h => hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))), prime_sum p hp, prime_sum q hq] at hf
  rw [hf]
  constructor
  · rintro ⟨t, ht⟩
    exact cancel_fifth hr.pos (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ht)
  · rintro ⟨z, hz⟩
    exact ⟨r*z, by rw [hz, mul_pow]⟩

/-- A gap between consecutive fifth powers excludes the whole indicated range. -/
theorem size_gap {p q z : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (eq : (p^5+1)*(q^5+1) = z^5) : 5*p^4 < q := by
  have lo : (p*q)^5 < z^5 := by rw [← eq, mul_pow]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  have lz : p*q < z := by_contra fun h => (not_lt_of_ge (Nat.pow_le_pow_left (by omega : z ≤ p*q) 5)) lo
  have gap := Nat.pow_le_pow_left (show p*q+1 ≤ z by omega) 5
  by_contra! small
  have u := Nat.mul_le_mul_right (q^4) small
  have v := Nat.pow_le_pow_left hpq 3
  have v' := Nat.mul_le_mul_left (p^3) v
  have v'' : p^5 ≤ p^6 := Nat.pow_le_pow_right hp (by decide)
  rw [← eq] at gap
  rw [show p^3*p^3 = p^6 by ring] at v'
  rw [show q*q^4=q^5 by ring] at u
  rw [show (p*q+1)^5 = p^5*q^5 + 5*p^4*q^4 + 10*(p^3*q^3) + 10*(p*q)^2 + 5*(p*q) + 1 by ring,
      show (p^5+1)*(q^5+1) = p^5*q^5+q^5+p^5+1 by ring] at gap
  have pos : 0 < p*q := Nat.mul_pos hp (by omega)
  omega

/-- Positive-solution uniqueness in the one-sided exponent-five instance of
Bennett's Theorem 1.1 (J. reine angew. Math. 535, 2001). -/
def BennettFive : Prop := ∀ B u v q s : ℕ, 0 < B → 0 < u → 0 < v → 0 < q → 0 < s →
    B*u^5=q^5+1 → B*v^5=s^5+1 → q=s

theorem unique_partner (hb : BennettFive) {A q s y z : ℕ} (hA : 0 < A)
    (hq : 0 < q) (hs : 0 < s)
    (hy : A*(q^5+1) = y^5) (hz : A*(s^5+1) = z^5) : q = s := by
  let g := y.gcd z
  have hd : A ∣ g^5 := by
    dsimp [g]
    rw [← Nat.pow_gcd_pow]
    exact Nat.dvd_gcd ⟨_,hy.symm⟩ ⟨_,hz.symm⟩
  obtain ⟨B,hB⟩ := hd
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_left y z
  obtain ⟨v,hv⟩ := Nat.gcd_dvd_right y z
  change y = g*u at hu
  change z = g*v at hv
  rw [hu,mul_pow,hB,Nat.mul_assoc] at hy
  rw [hv,mul_pow,hB,Nat.mul_assoc] at hz
  have h1 := (Nat.eq_of_mul_eq_mul_left hA hy).symm
  have h2 := (Nat.eq_of_mul_eq_mul_left hA hz).symm
  apply hb B u v q s _ _ _ hq hs h1 h2 <;>
    first | (by_contra! h; simp [show B=0 by omega] at h1) |
            (by_contra! h; simp [show u=0 by omega] at h1) |
            (by_contra! h; simp [show v=0 by omega] at h2)

/-- An integer certificate excludes all q from L up to, but excluding, b+d.
The two rational endpoints a/b and c/d are adjacent Farey fractions. -/
theorem farey_exclude {A B L a b c d q z : ℕ}
    (hB : 0 < B) (hb : 0 < b) (hdet : c*b = a*d+1)
    (hlo : a^5 ≤ A*b^5) (hgap : B*d^5 < (c^5-A*d^5)*L^5)
    (hL : L ≤ q) (eq : A*q^5+B = z^5) : b+d ≤ q := by
  have bl : (a*q)^5 < (b*z)^5 := by
    rw [mul_pow, mul_pow, ← eq]
    have h := Nat.mul_le_mul_right (q^5) hlo
    nlinarith [Nat.mul_pos hB (pow_pos hb 5)]
  have l : a*q < b*z := by_contra fun h => (not_lt_of_ge (Nat.pow_le_pow_left (by omega : b*z ≤ a*q) 5)) bl
  have kd : A*d^5 ≤ c^5 := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le] at hgap
    simp at hgap
  have scale := Nat.mul_le_mul_left (c^5-A*d^5) (Nat.pow_le_pow_left hL 5)
  have up : (d*z)^5 < (c*q)^5 := by
    rw [mul_pow, mul_pow, ← eq]
    have sub := Nat.sub_add_cancel kd
    have key : (c^5-A*d^5)*q^5 + A*d^5*q^5 = c^5*q^5 := by rw [← Nat.add_mul,sub]
    nlinarith
  have h : d*z < c*q := by_contra fun k => (not_lt_of_ge (Nat.pow_le_pow_left (by omega : c*q ≤ d*z) 5)) up
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show a*q+1 ≤ b*z by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show d*z+1 ≤ c*q by omega)
  have I := congrArg (d*·) hi
  have J := congrArg (b*·) hj
  have K := congrArg (·*q) hdet
  change d*(b*z) = d*(a*q+1+i) at I
  change b*(c*q) = b*(d*z+1+j) at J
  change (c*b)*q = (a*d+1)*q at K
  nlinarith [Nat.zero_le (d*i), Nat.zero_le (b*j)]


/-- Replay explicit intervals using only integer arithmetic. -/
def chain (A B target L : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => decide (target < L)
  | (a,b,c,d) :: rest =>
    decide (0 < b ∧ c*b = a*d+1 ∧ a^5 ≤ A*b^5 ∧ B*d^5 < (c^5-A*d^5)*L^5) &&
      chain A B target (b+d) rest

theorem chain_sound {A B target : ℕ} (hp : 0 < B)
    (rows : List (ℕ × ℕ × ℕ × ℕ)) {L q z : ℕ} (h : chain A B target L rows = true)
    (lo : L ≤ q) (eq : A*q^5+B = z^5) : target < q := by
  induction rows generalizing L with
  | nil => simpa [chain] using lt_of_lt_of_le (of_decide_eq_true h) lo
  | cons head tail ih =>
    obtain ⟨a,b,c,d⟩ := head
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ih h.2 (farey_exclude hp h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 lo eq)

/-- For three distinct primes with largest below the product of the smaller
two, the four largest divisors are the three pairwise products and the input. -/
theorem balanced_formula {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hbal : r < p*q) :
    a (r*(p*q)) = 2*((p^5+1)*(q*r)^5+p^5*(q^5+r^5)) := by
  have pqpos := Nat.mul_pos hp.pos hq.pos
  have cop := (hr.coprime_iff_not_dvd.mpr (fun d => by
    rcases hr.dvd_mul.mp d with h|h
    · have := (Nat.prime_dvd_prime_iff_eq hr hp).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp h; omega))
  have dis : Disjoint (p*q).divisors ((p*q).divisors.image (r*·)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx'
    exact (hr.coprime_iff_not_dvd.mp cop) ((Nat.dvd_mul_right r u).trans (Nat.mem_divisors.mp hx).1)
  have I : Function.Injective (r*·) := fun _ _ => Nat.eq_of_mul_eq_mul_left hr.pos
  have pq (f : ℕ → ℕ) : ∑ d ∈ (p*q).divisors, f d = f 1+f p+f q+f (p*q) := by
    rw [Nat.mul_comm p q, split_divisors q p hq hp.pos,
      sum_union (split_disjoint q p hp.pos hpq),
      sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hq.pos he),
      hp.divisors, sum_pair (Ne.symm hp.one_lt.ne'), sum_pair (Ne.symm hp.one_lt.ne')]
    simp [Nat.mul_comm, Nat.add_assoc]
  unfold a
  rw [split_divisors r (p*q) hr pqpos, sum_union dis,
    sum_image (fun _ _ _ _ he => I he), pq, pq]
  have divpair (x y : ℕ) (hx : 0<x) (hxy : x*y = r*(p*q)) :
      r*(p*q)/x=y := by rw [← hxy, Nat.mul_div_cancel_left _ hx]
  have H := divpair
  have pr := Nat.mul_pos hp.pos hr.pos
  have qr := Nat.mul_pos hq.pos hr.pos
  have nr := Nat.mul_pos hr.pos pqpos
  simp only [Nat.mul_one, Nat.div_one, Nat.div_self nr]
  rw [H p (q*r) hp.pos (by ring), H q (p*r) hq.pos (by ring),
      H (p*q) r pqpos (by ring), H r (p*q) hr.pos (by ring),
      H (r*p) q (Nat.mul_pos hr.pos hp.pos) (by ring), H (r*q) p (Nat.mul_pos hr.pos hq.pos) (by ring)]
  have hpqr : p ≤ q*r := by nlinarith [hq.one_lt,hr.one_lt]
  have hqpr : q ≤ p*r := by nlinarith [hp.one_lt,hr.one_lt]
  rw [max_eq_right nr, max_eq_right hpqr, max_eq_right hqpr, max_eq_left hbal.le,
      max_eq_right hbal.le, max_eq_left (by simpa [Nat.mul_comm] using hqpr),
      max_eq_left (by simpa [Nat.mul_comm] using hpqr), max_eq_left nr]
  ring

/-- A small product of the two larger primes falls in one fifth-power gap. -/
theorem balanced_gap {p q r z : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hz : (p^5+1)*(q*r)^5+p^5*(q^5+r^5) = z^5) : 5*p^4 < 3*(q*r) := by
  have hpos : 0 < q*r := Nat.mul_pos (by omega) (by omega)
  have lo : (p*(q*r))^5 < z^5 := by
    rw [← hz, mul_pow, Nat.add_mul, Nat.one_mul]
    have := pow_pos hpos 5
    omega
  have hnext := Nat.pow_le_pow_left (show p*(q*r)+1 ≤ z by
    by_contra! h; exact lo.not_ge (Nat.pow_le_pow_left (by omega) 5)) 5
  have a : (p*q)^5 ≤ (q*r)^5 := Nat.pow_le_pow_left (by nlinarith) 5
  have b : (p*r)^5 ≤ (q*r)^5 := Nat.pow_le_pow_left (by nlinarith) 5
  by_contra! lim
  have upper := Nat.mul_le_mul_right ((q*r)^4) lim
  rw [← hz] at hnext
  rw [show (p*(q*r)+1)^5 = (p*(q*r))^5+5*(p^4)*(q*r)^4+10*(p*(q*r))^3+10*(p*(q*r))^2+5*(p*(q*r))+1 by ring,
      show (p^5+1)*(q*r)^5+p^5*(q^5+r^5)=(p*(q*r))^5+(p*q)^5+(p*r)^5+(q*r)^5 by ring] at hnext
  rw [show 3*(q*r)*(q*r)^4=3*(q*r)^5 by ring] at upper
  omega


/-- Every odd triple of units modulo 11 satisfying the balanced equation
forces the putative fifth root to be divisible by 22. -/
theorem balanced_divisibility {p q r z : ℕ}
    (op : p%2=1) (oq : q%2=1) (orr : r%2=1)
    (up : p%11≠0) (uq : q%11≠0) (ur : r%11≠0)
    (eq : (p^5+1)*(q*r)^5+p^5*(q^5+r^5)=z^5) : 22 ∣ z := by
  have h11 : (z : ZMod 11) = 0 := by
    have calc11 : ∀ a b c t : ZMod 11, a ≠ 0 → b ≠ 0 → c ≠ 0 →
        (a^5+1)*(b*c)^5+a^5*(b^5+c^5) = t^5 → t=0 := by decide +kernel
    apply calc11 p q r z
    · simpa [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] using up
    · simpa [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] using uq
    · simpa [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] using ur
    · simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_mul] using
        congrArg (fun n : ℕ => (n : ZMod 11)) eq
  have cast_one (s : ℕ) (h : s%2=1) : (s : ZMod 2) = 1 := by
    exact (ZMod.natCast_eq_natCast_iff s 1 2).mpr h
  have hcast := congrArg (fun n : ℕ => (n : ZMod 2)) eq
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_mul,
    cast_one p op, cast_one q oq, cast_one r orr] at hcast
  have table : ∀ t : ZMod 2, (1^5+1)*(1*1)^5+1^5*(1^5+1^5) = t^5 → t=0 := by decide
  exact (show Nat.Coprime 2 11 by decide).mul_dvd_of_dvd_of_dvd
    ((ZMod.natCast_eq_zero_iff z 2).mp (table _ hcast)) ((ZMod.natCast_eq_zero_iff z 11).mp h11)

/-- The reduced denominator in the balanced case is exactly q*r. -/
theorem root_coprime {p q r z : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r)
    (eq : (p^5+1)*(q*r)^5+p^5*(q^5+r^5)=z^5) : z.Coprime (q*r) := by
  have qr (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (pa : p ≠ a) (ab : a ≠ b)
      (E : (p^5+1)*(a*b)^5+p^5*(a^5+b^5)=z^5) : z.Coprime a := by
    apply (ha.coprime_iff_not_dvd.mpr ?_).symm
    intro d
    have dv : a ∣ z^5 := dvd_pow d (by decide)
    have left : a ∣ (p^5+1)*(a*b)^5 := dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_mul_right a b) (by decide)) _
    rw [← E] at dv
    have right := (Nat.dvd_add_iff_right left).mpr dv
    rcases ha.dvd_mul.mp right with h | h
    · exact pa ((Nat.prime_dvd_prime_iff_eq ha hp).mp (ha.dvd_of_dvd_pow h)).symm
    · have h' := (Nat.dvd_add_iff_right (dvd_pow_self a (by decide : 5≠0))).mpr h
      exact ab ((Nat.prime_dvd_prime_iff_eq ha hb).mp (ha.dvd_of_dvd_pow h'))
  exact Nat.Coprime.mul_right (qr q r hq hr hpq.ne hqr.ne eq)
    (qr r q hr hq (lt_trans hpq hqr).ne hqr.ne' (by simpa [Nat.mul_comm r q,Nat.add_comm (r^5) (q^5)] using eq))

/-- The analytic input for Legendre's criterion in the balanced search.
Here x = z/(q*r) and alpha^5 = p^5+1. -/
theorem approximation {p q r x alpha xi : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (pq : p^3 ≤ q) (qr : q ≤ r) (bal : r ≤ p*q)
    (ha : p ≤ alpha) (hxa : alpha ≤ x)
    (hpow : (x^5-alpha^5)*(q*r)^5 = p^5*(q^5+r^5))
    (hxi : xi ≤ alpha) (precision : (alpha-xi)*(q*r)^2 ≤ 1/20) :
    |x-xi| < 1/(2*(q*r)^2) := by
  have hp4 : 0 < p^4 := by positivity
  have hap : 0 ≤ alpha := le_trans hp.le ha
  have hd : 0 ≤ x-alpha := by linarith
  have tangent : 5*alpha^4*(x-alpha) ≤ x^5-alpha^5 := by
    have rest : 0 ≤ (x-alpha)^2*(10*alpha^3+10*alpha^2*(x-alpha)+5*alpha*(x-alpha)^2+(x-alpha)^3) := by positivity
    linarith only [show x^5-alpha^5=5*alpha^4*(x-alpha)+(x-alpha)^2*(10*alpha^3+10*alpha^2*(x-alpha)+5*alpha*(x-alpha)^2+(x-alpha)^3) by ring, rest]
  have first : 5*p^4*(x-alpha)*(q*r)^5 ≤ 2*p^5*r^5 := calc
    _ ≤ (x^5-alpha^5)*(q*r)^5 := by
      gcongr
      calc 5*p^4*(x-alpha) ≤ 5*alpha^4*(x-alpha) := by gcongr
           _ ≤ x^5-alpha^5 := tangent
    _ = p^5*(q^5+r^5) := hpow
    _ ≤ 2*p^5*r^5 := by nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le qr 5) (by positivity : 0 ≤ p^5)]
  have term : 5*(x-alpha)*q^5 ≤ 2*p := by
    apply le_of_mul_le_mul_right (a := p^4*r^5) _ (by positivity)
    convert first using 1 <;> first | ring | rfl
  have rr := pow_le_pow_left₀ hr.le bal 2
  have factor : 5*(x-alpha)*(q*r)^2 ≤ 2 := by
    apply le_of_mul_le_mul_right (a := q^3) _ (by positivity)
    calc
      _ = (5*(x-alpha)*q^5)*r^2 := by ring
      _ ≤ (2*p)*(p*q)^2 := by gcongr
      _ = 2*p^3*q^2 := by ring
      _ ≤ 2*q*q^2 := by gcongr
      _ = _ := by ring
  rw [abs_of_nonneg (by linarith), lt_div_iff₀ (by positivity)]
  nlinarith only [factor,precision,show (x-xi)*(2*(q*r)^2) =
    2*((x-alpha)*(q*r)^2)+2*((alpha-xi)*(q*r)^2) by ring]

end PrimeTriples
