import Records
import Certified515

namespace A118201Certificate
open OMA.S_oeis_a118201

theorem first_156 {a : Nat → Nat} (ha : IsA118201 a) (i : Nat) :
    a i = 156 ↔ i = 121128 := by
  have hx := (v121128 ha).atVertex
  change 156 = a 121128 at hx
  constructor
  · intro hi
    exact sequence_injective ha (hi.trans hx)
  · rintro rfl
    exact hx.symm

theorem first_cover_515 {a : Nat → Nat} (ha : IsA118201 a) (n : Nat) :
    (∀ k ≤ 515, ∃ i ≤ n, a i = k) ↔ 121128 ≤ n := by
  constructor
  · intro h
    obtain ⟨i, hi, hv⟩ := h 156 (by decide)
    exact (first_156 ha i).mp hv ▸ hi
  · intro hn k hk
    obtain ⟨i, hi, hv⟩ := covers_515 ha hk
    exact ⟨i, le_trans hi hn, hv⟩

end A118201Certificate
