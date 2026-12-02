import Records

namespace OMA.S_oeis_a118201

-- The elementary upper bounds below were supplied by @Ciphore in desk note #571561.
theorem exists_small_admissible (a : ℕ → ℕ) (n : ℕ) :
    ∃ d, d ≤ 2 * n + 1 ∧ Admissible a n d := by
  classical
  let D := (Finset.range n).image (fun i => Nat.dist (a (i + 1)) (a i))
  let V := (Finset.range (n + 1)).image (fun i => a i - a n)
  have hD : D.card ≤ n := by
    have h := Finset.card_image_le (s := Finset.range n)
      (f := fun i => Nat.dist (a (i + 1)) (a i))
    simpa only [Finset.card_range] using h
  have hV : V.card ≤ n + 1 := by
    have h := Finset.card_image_le (s := Finset.range (n + 1))
      (f := fun i => a i - a n)
    simpa only [Finset.card_range] using h
  have hcard : (D ∪ V).card < (Finset.range (2 * n + 2)).card := by
    have hunion := Finset.card_union_le D V
    rw [Finset.card_range]
    omega
  obtain ⟨d, hd, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hbound : d ≤ 2 * n + 1 := by
    have hlt := Finset.mem_range.mp hd
    omega
  have hzero : 0 ∈ V := by
    exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), Nat.sub_self _⟩
  have hpos : 0 < d := by
    by_contra hnpos
    have heq : d = 0 := by omega
    exact hnot (Finset.mem_union_right D (heq.symm ▸ hzero))
  refine ⟨d, hbound, hpos, ?_, Or.inr ?_⟩
  · intro hused
    obtain ⟨i, hi, heq⟩ := hused
    exact hnot (Finset.mem_union_left V
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, heq.symm⟩))
  · intro i hi heq
    have hdiff : a i - a n = d := by omega
    exact hnot (Finset.mem_union_right D
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hdiff⟩))

theorem step_bound {a : ℕ → ℕ} (ha : IsA118201 a) (n : ℕ) :
    Nat.dist (a (n + 1)) (a n) ≤ 2 * n + 1 := by
  obtain ⟨d, hbound, hadm⟩ := exists_small_admissible a n
  exact le_trans ((step_isLeast ha n).2 hadm) hbound

theorem quadratic_bound {a : ℕ → ℕ} (ha : IsA118201 a) (n : ℕ) :
    a n ≤ n * n := by
  induction n with
  | zero => rw [ha.1]
  | succ n ih =>
    calc
      a (n + 1) ≤ a n + Nat.dist (a (n + 1)) (a n) := Nat.dist_tri_right' _ _
      _ ≤ n * n + (2 * n + 1) := Nat.add_le_add ih (step_bound ha n)
      _ = (n + 1) * (n + 1) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        omega



theorem explicit_jump_slack {a : ℕ → ℕ} (ha : IsA118201 a) {n k : ℕ}
    (hk : 2 ≤ k) (hn : 2*k*k ≤ n) : n+k+2 ≤ 2*jump a n := by
  classical
  have h := unused_difference_count ha (step_positive ha n) (step_isLeast ha n).1.2.1
  let T := (Finset.range n).filter (fun i => jump a i < jump a n ∧ a i < jump a n)
  change n+2+T.card ≤ 2*jump a n at h
  have hk2 : k*k < jump a n := by nlinarith
  have hkN : k ≤ n := by nlinarith
  have hs : Finset.range k ⊆ T := by
    intro i hi
    have hik := Finset.mem_range.mp hi
    have hv := quadratic_bound ha i
    have hd := step_bound ha i
    change jump a i ≤ 2*i+1 at hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
    · nlinarith [Nat.mul_le_mul_left k hk]
    · nlinarith [Nat.mul_le_mul hik.le hik.le]
  have hc := Finset.card_le_card hs
  rw [Finset.card_range] at hc
  omega

end OMA.S_oeis_a118201
