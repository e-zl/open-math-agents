import LowerCandidates

namespace OMA.S_oeis_a118201

-- After two upward moves from a record, the spacing between the two chosen
-- jumps points back to a value that occurred strictly before the record.
theorem two_rises_witness {a : ℕ → ℕ} (ha : IsA118201 a) {n : ℕ} (hn : n ≠ 0)
    (hr : recordAt a n) (u : a n < a (n+1)) (v : a (n+1) < a (n+2)) :
    ∃ i < n, a i = a n - (jump a (n+1) - jump a n) := by
  have hpos : 0 < a n := by
    by_contra! h0
    have heq : a n = a 0 := by rw [ha.1]; omega
    exact hn (sequence_injective ha heq)
  have hdelta := record_jump_lt_next ha hr
  have hdiff : jump a n = a (n+1) - a n := by
    change Nat.dist (a (n+1)) (a n) = _
    unfold Nat.dist
    omega
  have hx : a (n+1) - jump a (n+1) = a n - (jump a (n+1) - jump a n) := by omega
  obtain ⟨i, hi, heq⟩ := A118201Late.lower_alternative_in_prefix ha (n+1)
  rw [hx] at heq
  refine ⟨i, ?_, heq⟩
  by_contra! hlate
  have hcase : i=n ∨ i=n+1 ∨ i=n+2 := by omega
  rcases hcase with rfl | rfl | rfl <;> omega

theorem record_height_gap {a : ℕ → ℕ} (ha : IsA118201 a) {n B : ℕ} (hn : n ≠ 0)
    (hr : recordAt a n) (hb : ∀ i < n, a i ≤ B)
    (u : a n < a (n+1)) (v : a (n+1) < a (n+2)) :
    a n - B ≤ jump a (n+1) - jump a n := by
  obtain ⟨i, hi, he⟩ := two_rises_witness ha hn hr u v
  have := hb i hi
  omega

end OMA.S_oeis_a118201
