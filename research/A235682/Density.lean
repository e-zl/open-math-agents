import SmallSummands

namespace A235682Research
open OMA.S_oeis_a235682 Filter
open scoped Pointwise Topology

open Classical in
noncomputable def shortInputs (K N : ℕ) : Finset ℕ := (Finset.range N).filter
  (fun n => ∃ k m, P n k m ∧ (k ≤ K ∨ m ≤ K))

def exceptions (D N : ℕ) : Finset ℕ := (Finset.range N).filter (fun t => ¬D ∣ t.totient)

theorem short_inputs_bound (K N : ℕ) :
    (shortInputs K N).card ≤ (K+1)*(exceptions (2*(K+1).factorial) N).card := by
  classical
  let D := 2*(K+1).factorial
  have included : shortInputs K N ⊆ Finset.range (K+1) + exceptions D N := by
    intro n hn
    obtain ⟨hi,k,m,hw,small⟩ := Finset.mem_filter.mp hn
    have hN := Finset.mem_range.mp hi
    have bad : ¬∀ j ≤ K, D ∣ (n-j).totient := by
      intro hh
      obtain ⟨a,b⟩ := excludes_of_divisibility hh hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1
      omega
    push Not at bad
    obtain ⟨j,hj,hm⟩ := bad
    have hjn : j ≤ n := by
      by_contra! h
      rw [Nat.sub_eq_zero_of_le h.le,Nat.totient_zero] at hm
      exact hm (dvd_zero _)
    exact Finset.mem_add.mpr ⟨j,Finset.mem_range.mpr (by omega),n-j,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hm⟩,by omega⟩
  have bound := (Finset.card_le_card included).trans Finset.card_add_le
  simpa [D] using bound

-- Dressler's divisibility theorem supplies the analytic premise. This lemma
-- checks its application to A235682 using the explicit finite bound above.
theorem bounded_summand_density (K : ℕ)
    (dressler : Tendsto (fun N : ℕ => ((exceptions (2*(K+1).factorial) N).card : ℝ)/N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ((shortInputs K N).card : ℝ)/N) atTop (𝓝 0) := by
  have lim := dressler.const_mul (K+1 : ℝ)
  rw [mul_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
  · intro N; positivity
  · intro N
    have bound := short_inputs_bound K N
    change ((shortInputs K N).card : ℝ)/N ≤ (K+1 : ℝ)*(((exceptions _ N).card : ℝ)/N)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast bound

end A235682Research
