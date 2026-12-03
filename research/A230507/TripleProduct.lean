import TripleLocal
/-! Absolute convergence and a uniform positive lower bound for the sum-constraint correction. -/
namespace SunTriple
open Finset Filter
lemma small_pair {p : ℕ} (hp : p.Prime) (h : p ≤ 8) :
    ∀ n : ZMod p, ∃ y, ¬ forbidden y ∧ ¬ forbidden (n-y) := by
  interval_cases p <;> norm_num at hp <;> decide +kernel

lemma total_one {p : ℕ} [Fact p.Prime] (n : ZMod p) : 1 ≤ total n := by
  by_cases hs : p ≤ 8
  · obtain ⟨y,hy,hz⟩ := small_pair Fact.out hs n
    let g : ZMod p → ℝ := 1-flag
    have hg (i : ZMod p) : 0 ≤ g i := sub_nonneg.mpr (flag_bounds i).2
    have hit : g 0*g y*g (n-0-y)=1 := by
      have h0 : ¬ forbidden (0 : ZMod p) := by simp [forbidden]
      simp [g,flag,h0,hy,hz]
    calc 1 = g 0*g y*g (n-0-y) := hit.symm
         _ ≤ ∑ t, g 0*g t*g (n-0-t) := single_le_sum (f:=fun t : ZMod p => g 0*g t*g (n-0-t)) (fun t _ => mul_nonneg (mul_nonneg (hg _) (hg _)) (hg _)) (mem_univ y)
         _ ≤ ∑ x, ∑ t, g x*g t*g (n-x-t) := single_le_sum (f:=fun x : ZMod p => ∑ t, g x*g t*g (n-x-t)) (fun x _ => sum_nonneg fun t _ => mul_nonneg (mul_nonneg (hg _) (hg _)) (hg _)) (mem_univ (0 : ZMod p))
  · have hd : ((bad p).card : ℝ) ≤ 4 := by exact_mod_cast bad_card p
    have hp : 9 ≤ (p:ℝ) := by exact_mod_cast (by omega : 9 ≤ p)
    have h₁ : 1 ≤ (p:ℝ)-(bad p).card := by linarith
    have h₂ : 1 ≤ (p:ℝ)-2*(bad p).card := by linarith
    have hx := mul_le_mul h₁ h₂ (by norm_num) (by linarith)
    nlinarith [(bad_bounds n).2,exact_count n]

lemma bad_lt (p : ℕ) [Fact p.Prime] : (bad p).card < p := by
  have h : bad p ⊂ univ := ⟨subset_univ _,by
    intro he
    have hz := he (mem_univ (0 : ZMod p))
    simp [bad,forbidden] at hz⟩
  simpa [ZMod.card] using card_lt_card h

lemma factor_lower {p : ℕ} [Fact p.Prime] (n : ZMod p) :
    1/(p:ℝ)^2 ≤ factor n := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hd : 0 < (p:ℝ)-(bad p).card := sub_pos.mpr (by exact_mod_cast bad_lt p)
  have h₁ := pow_le_pow_left₀ hd.le (show (p:ℝ)-(bad p).card ≤ p by simp) 3
  have h₂ := mul_le_mul_of_nonneg_left (total_one n) (pow_nonneg hp.le 3)
  apply (div_le_div_iff₀ (pow_pos hp 2) (pow_pos hd 3)).mpr
  nlinarith

noncomputable def localFactor (N p : ℕ) : ℝ :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    factor (N : ZMod p)
  else 1

lemma local_pos (N p : ℕ) : 0 < localFactor N p := by
  unfold localFactor
  split
  · rename_i hp
    let _ : Fact p.Prime := ⟨hp⟩
    exact lt_of_lt_of_le (by have := hp.pos; positivity) (factor_lower _)
  · norm_num

lemma tail_error (N p : ℕ) (hp : 8 ≤ p) : |localFactor N p-1| ≤ 128/(p:ℝ)^2 := by
  unfold localFactor
  split
  · rename_i h
    let _ : Fact p.Prime := ⟨h⟩
    exact factor_error hp _
  · simp; positivity

theorem summable_error (N : ℕ) : Summable fun p => |localFactor N p-1| := by
  have H := (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left 128
  apply H.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop 8] with p hp
  simpa [Real.norm_eq_abs,div_eq_mul_inv] using tail_error N p hp

lemma positive_product {f : ℕ → ℝ} (hpos : ∀ p, 0 < f p) (herr : Summable fun p => |f p-1|) :
    ∃ S > 0, HasProd f S := by
  have h₁ : Summable fun p => f p-1 := summable_norm_iff.mp (by simpa [Real.norm_eq_abs] using herr)
  have h₂ : Summable fun p => Real.log (f p) := by
    simpa [add_sub_cancel] using Real.summable_log_one_add_of_summable h₁
  exact ⟨_,Real.exp_pos _,Real.hasProd_of_hasSum_log hpos h₂.hasSum⟩

theorem has_positive_product (N : ℕ) : ∃ S > 0, HasProd (localFactor N) S :=
  positive_product (local_pos N) (summable_error N)
end SunTriple
#print axioms SunTriple.has_positive_product
