import Quantitative

namespace OMA.S_oeis_a118201

-- An unused distance among the next n+1 candidates above the previous
-- maximum supplies an admissible upward option.
theorem next_height_bound {a : ℕ → ℕ} (ha : IsA118201 a) {n B : ℕ}
    (hb : ∀ i ≤ n, a i ≤ B) : a (n+1) ≤ B+n+1 := by
  classical
  let lower := B - a n + 1
  let options := (Finset.range (n+1)).image (fun i => lower+i)
  let used := (Finset.range n).image (jump a)
  have hu : used.card ≤ n := by
    simpa only [used, Finset.card_range] using
      Finset.card_image_le (s := Finset.range n) (f := jump a)
  have ho : options.card = n+1 := by
    apply Eq.trans (Finset.card_image_of_injOn (fun i _ j _ h => Nat.add_left_cancel h))
    exact Finset.card_range _
  obtain ⟨d, hd, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := used) (t := options) (by omega)
  obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hd
  have hiN := Finset.mem_range.mp hi
  have hcur := hb n le_rfl
  change B-a n+1+i = d at heq
  have hfresh : Fresh a n (a n+d) := by
    intro j hj
    have := hb j hj
    omega
  have hfree : ¬ UsedDiff a n d := by
    rintro ⟨j,hj,rfl⟩
    exact hf (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
  have hselected := (step_isLeast ha n).2
    (show Admissible a n d from ⟨by omega, hfree, Or.inr hfresh⟩)
  have := Nat.dist_tri_right' (a (n+1)) (a n)
  omega

theorem triangular_height {a : ℕ → ℕ} (ha : IsA118201 a) (n : ℕ) :
    ∀ i ≤ n, 2*a i ≤ n*(n+1) := by
  induction n with
  | zero =>
    intro i hi
    have : i = 0 := Nat.eq_zero_of_le_zero hi
    simp [this, ha.1]
  | succ n ih =>
    intro i hi
    have hb : ∀ j ≤ n, a j ≤ (n*(n+1))/2 := by
      intro j hj
      have := ih _ hj
      omega
    have hs := next_height_bound ha hb
    have hh := Nat.mul_div_le (n*(n+1)) 2
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · have h0 := ih i (by omega)
      nlinarith
    · nlinarith

theorem sharper_jump_slack {a : ℕ → ℕ} (ha : IsA118201 a) {n k : ℕ}
    (hk : 5 ≤ k) (hn : k*(k-1) ≤ n) : n+k+2 ≤ 2*jump a n := by
  classical
  have h := unused_difference_count ha (step_positive ha n) (step_isLeast ha n).1.2.1
  let T := (Finset.range n).filter (fun i => jump a i < jump a n ∧ a i < jump a n)
  change n+2+T.card ≤ 2*jump a n at h
  have hsub : k-1+1=k := by omega
  have hfive : 4*k ≤ k*(k-1) := by nlinarith [Nat.mul_le_mul_left k (show 4 ≤ k-1 by omega)]
  have hs : Finset.range k ⊆ T := by
    intro i hi
    have hik := Finset.mem_range.mp hi
    have hv := triangular_height ha i i le_rfl
    have hd := step_bound ha i
    change jump a i ≤ 2*i+1 at hd
    have hm := Nat.mul_le_mul (show i ≤ k-1 by omega) (show i+1 ≤ k by omega)
    rw [Nat.mul_comm (k-1) k] at hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_range] at hc
  omega

end OMA.S_oeis_a118201
