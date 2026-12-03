import TripleCounts
/-! Quantitative local factors for the two primality constraints in OEIS sequence A230507. -/
namespace SunTriple
open Finset Polynomial
def forbidden {p : ℕ} (x : ZMod p) : Prop := (2*x+1)*(2*x^3+1)=0
instance {p : ℕ} (x : ZMod p) : Decidable (forbidden x) := inferInstanceAs (Decidable (_=0))
def bad (p : ℕ) [Fact p.Prime] := (univ : Finset (ZMod p)).filter forbidden
noncomputable def flag {p : ℕ} [Fact p.Prime] (x : ZMod p) : ℝ := if forbidden x then 1 else 0
noncomputable def total {p : ℕ} [Fact p.Prime] (n : ZMod p) := triple (1-flag) (1-flag) (1-flag) n
noncomputable def badTotal {p : ℕ} [Fact p.Prime] (n : ZMod p) := triple flag flag flag n
noncomputable def factor {p : ℕ} [Fact p.Prime] (n : ZMod p) := p*total n/((p:ℝ)-(bad p).card)^3

theorem bad_card (p : ℕ) [Fact p.Prime] : (bad p).card ≤ 4 := by
  let F : (ZMod p)[X] := (C 2*X+1)*(C 2*X^3+1)
  have hF : F ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp [F] at this
  have hd : F.natDegree ≤ 4 := by dsimp [F];compute_degree!
  have sub : bad p ⊆ F.roots.toFinset := by
    intro x hx
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hF).mpr
    simpa [F,Polynomial.IsRoot,forbidden,bad] using (Finset.mem_filter.mp hx).2
  exact (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' F).trans hd))

lemma sum_flag (p : ℕ) [Fact p.Prime] : ∑ x : ZMod p, flag x = (bad p).card := by
  simp [flag,bad,sum_boole]
lemma flag_bounds {p : ℕ} [Fact p.Prime] (x : ZMod p) : 0 ≤ flag x ∧ flag x ≤ 1 := by
  dsimp [flag]; split_ifs <;> norm_num
theorem exact_count {p : ℕ} [Fact p.Prime] (n : ZMod p) :
    total n + badTotal n = (p:ℝ)^2-3*p*(bad p).card+3*((bad p).card:ℝ)^2 := by
  simpa [total,badTotal,ZMod.card,sum_flag] using complement_count flag n

theorem bad_bounds {p : ℕ} [Fact p.Prime] (n : ZMod p) :
    0 ≤ badTotal n ∧ badTotal n ≤ ((bad p).card:ℝ)^2 := by
  constructor
  · apply sum_nonneg; intro x _; apply sum_nonneg; intro y _
    exact mul_nonneg (mul_nonneg (flag_bounds x).1 (flag_bounds y).1) (flag_bounds _).1
  · calc badTotal n ≤ triple flag flag 1 n := by
           apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
           exact mul_le_mul_of_nonneg_left (flag_bounds _).2 (mul_nonneg (flag_bounds x).1 (flag_bounds y).1)
         _ = _ := by rw [one_third,sum_flag,sq]

lemma rate_algebra {p b N T : ℝ} (hp : 8 ≤ p) (hb : 0 ≤ b) (h4 : b ≤ 4)
    (ht : 0 ≤ T) (htb : T ≤ b^2) (h : N+T=p^2-3*p*b+3*b^2) :
    |p*N/(p-b)^3-1| ≤ 128/p^2 := by
  have hp0 : 0 < p := by linarith
  have hd : 0 < p-b := by linarith
  have hb2 : b^2 ≤ 16 := by nlinarith [mul_nonneg (sub_nonneg.mpr h4) (show 0≤4+b by linarith)]
  have hb3 : b^3 ≤ 64 := by nlinarith [mul_le_mul_of_nonneg_right hb2 hb, mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ)≤16)]
  have hb3p : b^3 ≤ 16*p := by linarith
  have hT : p*T ≤ 16*p := by nlinarith [mul_le_mul_of_nonneg_left (htb.trans hb2) hp0.le]
  have hnum : |b^3-p*T| ≤ 16*p := by
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg hp0.le ht, pow_nonneg hb 3]
  have eq : p*N/(p-b)^3-1=(b^3-p*T)/(p-b)^3 := by
    field_simp; linear_combination p*h
  rw [eq,abs_div,abs_of_pos (pow_pos hd 3)]
  apply (div_le_div_iff₀ (pow_pos hd 3) (pow_pos hp0 2)).mpr
  have hc := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ p/2) (by linarith : p/2 ≤ p-b) 3
  nlinarith [mul_le_mul_of_nonneg_right hnum (sq_nonneg p)]

theorem factor_error {p : ℕ} [Fact p.Prime] (hp : 8 ≤ p) (n : ZMod p) :
    |factor n-1| ≤ 128/(p:ℝ)^2 :=
  rate_algebra (by exact_mod_cast hp) (by positivity) (by exact_mod_cast bad_card p)
    (bad_bounds n).1 (bad_bounds n).2 (exact_count n)
end SunTriple
#print axioms SunTriple.exact_count
#print axioms SunTriple.factor_error
