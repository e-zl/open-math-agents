import Heights

namespace OMA.S_oeis_a118201

-- An injective walk on the nonnegative integers eventually stays above
-- every fixed level, regardless of whether it visited that whole interval.
theorem eventually_above {a : ℕ → ℕ} (ha : IsA118201 a) (B : ℕ) :
    ∃ m, ∀ i ≥ m, B ≤ a i := by
  induction B with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨m,hm⟩ := ih
    by_cases h : ∃ t, a t=B
    · obtain ⟨t,ht⟩ := h
      refine ⟨m+t+1,?_⟩
      intro i hi
      have hb := hm i (by omega)
      have ne : a i ≠ B := by
        intro eq
        have := sequence_injective ha (eq.trans ht.symm)
        omega
      omega
    · refine ⟨m,?_⟩
      intro i hi
      have hb := hm i hi
      have ne : a i ≠ B := fun eq => h ⟨i,eq⟩
      omega

theorem exists_large_jump {a : ℕ → ℕ} (ha : IsA118201 a) {n : ℕ} (hn : 0 < n) :
    ∃ i < n, n ≤ jump a i := by
  classical
  by_contra! h
  let vals := (Finset.range n).image (jump a)
  have sub : vals ⊆ Finset.Ico 1 n := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_Ico.mpr ⟨step_positive ha i,h i (Finset.mem_range.mp hi)⟩
  have num : vals.card=n := by
    have h : vals.card = (Finset.range n).card := Finset.card_image_of_injOn (fun _ _ _ _ e => differences_injective ha e)
    simpa using h
  have bound := Finset.card_le_card sub
  rw [Nat.card_Ico,num] at bound
  omega

theorem max_lower_after {a : ℕ → ℕ} (ha : IsA118201 a) {m n B : ℕ}
    (above : ∀ i ≥ m, B ≤ a i) (hn : 0 < n) (late : 2*m ≤ n) :
    ∃ i ≤ n, n+B ≤ a i := by
  obtain ⟨i,hi,hj⟩ := exists_large_jump ha hn
  have step := step_bound ha i
  change jump a i ≤ 2*i+1 at step
  have u := above i (by omega)
  have v := above (i+1) (by omega)
  change n ≤ Nat.dist (a (i+1)) (a i) at hj
  rw [Nat.dist] at hj
  by_cases h : a i ≤ a (i+1)
  · exact ⟨i+1,by omega,by omega⟩
  · exact ⟨i,hi.le,by omega⟩

def runningMax (a : ℕ → ℕ) (n : ℕ) := (Finset.range (n+1)).sup a

def vertexGaps (a : ℕ → ℕ) (n : ℕ) :=
  Finset.range (runningMax a n+1) \ (Finset.range (n+1)).image a

theorem vertex_gap_count {a : ℕ → ℕ} (ha : IsA118201 a) (n : ℕ) :
    (vertexGaps a n).card+n=runningMax a n := by
  classical
  have sub : (Finset.range (n+1)).image a ⊆ Finset.range (runningMax a n+1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hm : a i ≤ runningMax a n := Finset.le_sup hi
    exact Finset.mem_range.mpr (by omega)
  have h := Finset.card_sdiff_add_card_eq_card sub
  rw [Finset.card_image_of_injOn (fun _ _ _ _ eq => sequence_injective ha eq),Finset.card_range,Finset.card_range] at h
  change (vertexGaps a n).card+(n+1)=runningMax a n+1 at h
  omega

theorem vertex_gaps_diverge {a : ℕ → ℕ} (ha : IsA118201 a) (B : ℕ) :
    ∃ N, ∀ n ≥ N, B ≤ (vertexGaps a n).card := by
  obtain ⟨m,hm⟩ := eventually_above ha B
  refine ⟨2*m+1,?_⟩
  intro n hn
  obtain ⟨i,hi,h⟩ := max_lower_after ha hm (by omega : 0 < n) (by omega)
  have hu : a i ≤ runningMax a n := Finset.le_sup (Finset.mem_range.mpr (by omega : i<n+1))
  have := vertex_gap_count ha n
  omega

end OMA.S_oeis_a118201
