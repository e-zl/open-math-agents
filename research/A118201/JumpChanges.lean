import LowerCandidates

namespace A118201Late
open OMA.S_oeis_a118201

-- An upward move followed by a larger jump makes the corresponding
-- downward shift of the starting vertex appear in the prefix.
theorem shift_after_up {a : ℕ → ℕ} (ha : IsA118201 a) {n t : ℕ}
    (hu : a n < a (n+1)) (hj : jump a (n+1) = jump a n + t) :
    ∃ i ≤ n+2, a i = a n - t := by
  obtain ⟨i, hi, heq⟩ := lower_alternative_in_prefix ha (n+1)
  have hd : jump a n = a (n+1)-a n := by
    change Nat.dist (a (n+1)) (a n) = _
    unfold Nat.dist
    omega
  exact ⟨i,hi,by omega⟩

-- Starting immediately above a whole interval of missing values, a positive
-- jump-size increment cannot be any of the lengths that point into that gap.
theorem gap_forbids_increment {a : ℕ → ℕ} (ha : IsA118201 a) {n k : ℕ}
    (hk : k < a n) (hu : a n < a (n+1))
    (gap : ∀ x, k ≤ x → x < a n → Fresh a (n+2) x) :
    jump a (n+1) ≤ jump a n ∨ jump a n+(a n-k) < jump a (n+1) := by
  by_contra! h
  let t := jump a (n+1) - jump a n
  have ht : 0 < t := by dsimp [t]; omega
  have hj : jump a (n+1) = jump a n+t := by dsimp [t]; omega
  obtain ⟨i,hi,he⟩ := shift_after_up ha hu hj
  exact gap (a n-t) (by omega) (by omega) i hi he

end A118201Late
