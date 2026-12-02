import LateVisits

namespace A118201Late
open OMA.S_oeis_a118201

-- The lower alternative belongs to the prefix even when the actual step goes up.
theorem lower_alternative_in_prefix {a : ℕ → ℕ} (ha : IsA118201 a) (n : ℕ) :
    ∃ i ≤ n+1, a i = a n - jump a n := by
  by_cases z : a n - jump a n = 0
  · exact ⟨0, Nat.zero_le _, ha.1.trans z.symm⟩
  have hp : 0 < a n - jump a n := by omega
  have hj : 0 < jump a n := step_positive ha n
  have lt : a n - jump a n < a n := by omega
  have sub : a n - (a n - jump a n) = jump a n := by omega
  apply OMA.R_oeis_a118201_R1.lower_witness ha hp lt
  · rw [sub]
    exact (step_isLeast ha n).1.2.1
  · rw [sub]
    exact le_rfl

theorem late_arithmetic_criterion {a : ℕ → ℕ} (ha : IsA118201 a) {k : ℕ} (hk : 0 < k)
    (hf : Fresh a (2*k) k) :
    k ∈ Set.range a ↔ ∃ n ≥ 2*k, a n - jump a n = k := by
  constructor
  · rintro ⟨m, hv⟩
    have hlate : 2*k < m := by
      by_contra! he
      exact hf m he hv
    cases m with
    | zero => omega
    | succ n =>
      have hbound := strict_lower_bound ha (n := n) (by omega)
      have hd : jump a n = Nat.dist k (a n) := by
        change Nat.dist (a (n+1)) (a n) = _
        rw [hv]
      have hklt : k < a n := by
        rw [hd, Nat.dist] at hbound
        omega
      refine ⟨n, by omega, ?_⟩
      rw [hd, Nat.dist]
      omega
  · rintro ⟨n, _, he⟩
    obtain ⟨i, _, hi⟩ := lower_alternative_in_prefix ha n
    exact ⟨i, hi.trans he⟩

end A118201Late
