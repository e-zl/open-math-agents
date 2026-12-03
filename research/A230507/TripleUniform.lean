import TripleProduct
/-! A convergent explicit lower product, independent of the integer being represented. -/
namespace SunTriple
open Finset Filter
noncomputable def lower (p : ℕ) : ℝ :=
  if p < 17 then 1/((p:ℝ)+1)^2 else 1-128/(p:ℝ)^2

lemma lower_pos (p : ℕ) : 0 < lower p := by
  unfold lower;split
  · positivity
  · rename_i h
    have hp : (17:ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_gt h
    have hs : (128:ℝ) < (p:ℝ)^2 := by nlinarith [sq_nonneg ((p:ℝ)-17)]
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hs)

lemma lower_le (N p : ℕ) : lower p ≤ localFactor N p := by
  unfold lower;split
  · unfold localFactor;split
    · rename_i h
      let _ : Fact p.Prime := ⟨h⟩
      have hp : 0 < (p:ℝ) := by exact_mod_cast h.pos
      exact (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hp)
        (by nlinarith : (p:ℝ)^2 ≤ ((p:ℝ)+1)^2)).trans (factor_lower _)
    · have h₁ : 1 ≤ ((p:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) p,sq_nonneg (p:ℝ)]
      exact (div_le_one (by positivity)).mpr h₁
  · rename_i h
    have he := (abs_le.mp (tail_error N p (by omega))).1
    linarith

theorem uniform_positive_product :
    ∃ C > 0, ∀ N, ∃ S ≥ C, HasProd (localFactor N) S := by
  have H := (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left 128
  have hsum : Summable fun p => |lower p-1| := by
    apply H.of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop 17] with p hp
    simp [lower,not_lt.mpr hp,div_eq_mul_inv,abs_of_nonneg]
  obtain ⟨C,hC,hprod⟩ := positive_product lower_pos hsum
  refine ⟨C,hC,fun N => ?_⟩
  obtain ⟨S,_,hS⟩ := has_positive_product N
  refine ⟨S,?_,hS⟩
  apply le_of_tendsto_of_tendsto' hprod hS
  intro t
  exact prod_le_prod (fun p _ => (lower_pos p).le) (fun p _ => lower_le N p)
end SunTriple
#print axioms SunTriple.uniform_positive_product
