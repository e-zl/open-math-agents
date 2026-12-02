import Records
import OMAReductions.R_oeis_a118201_R1

namespace A118201Late
open OMA.S_oeis_a118201
open OMA.R_oeis_a118201_R1

-- The capture criterion is necessary as well as sufficient for a late visit.
theorem late_criterion {a : ℕ → ℕ} (ha : IsA118201 a) {k : ℕ} (hk : 0 < k)
    (hf : Fresh a (2*k) k) :
    k ∈ Set.range a ↔ ∃ n ≥ 2*k, k < a n ∧ ¬ UsedDiff a n (a n-k) ∧
      a n-k ≤ Nat.dist (a (n+1)) (a n) := by
  constructor
  · rintro ⟨m, hm⟩
    have hlate : 2*k < m := by
      by_contra! he
      exact hf m he hm
    cases m with
    | zero => omega
    | succ n =>
      have hbound := strict_lower_bound ha (n := n) (by omega)
      have hd : jump a n = Nat.dist k (a n) := by
        change Nat.dist (a (n+1)) (a n) = _
        rw [hm]
      have hklt : k < a n := by
        rw [hd, Nat.dist] at hbound
        omega
      have heq : Nat.dist (a (n+1)) (a n) = a n-k := by
        rw [hm, Nat.dist]
        omega
      have hfree := (step_isLeast ha n).1.2.1
      rw [heq] at hfree
      exact ⟨n, by omega, hklt, hfree, heq.ge⟩
  · rintro ⟨n, _, hhigh, hfree, hdist⟩
    obtain ⟨i, _, hi⟩ := lower_witness ha hk hhigh hfree hdist
    exact ⟨i, hi⟩

end A118201Late
