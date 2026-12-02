import Records

namespace OMA.S_oeis_a118201

-- Unbounded record existence from @Ciphore, desk note #571367.
theorem injective_nat_unbounded {a : ℕ → ℕ} (hinj : Function.Injective a) (B : ℕ) :
    ∃ n, B < a n := by
  classical
  by_cases hex : ∃ n, B < a n
  · exact hex
  · exfalso
    have hb : ∀ n, a n ≤ B := fun n => Nat.le_of_not_gt (fun h => hex ⟨n, h⟩)
    have hc : B + 2 ≤ (Finset.range (B + 1)).card :=
      Finset.le_card_of_inj_on_range a
        (fun i _ => Finset.mem_range.mpr (by have := hb i; omega))
        (fun i _ j _ hij => hinj hij)
    rw [Finset.card_range] at hc
    omega

theorem exists_record_after {a : ℕ → ℕ} (ha : IsA118201 a) (N : ℕ) :
    ∃ n, N ≤ n ∧ ∀ i ≤ n, a i ≤ a n := by
  classical
  let M := (Finset.range (N + 1)).sup a
  have hex : ∃ n, M < a n := injective_nat_unbounded (sequence_injective ha) M
  refine ⟨Nat.find hex, ?_, ?_⟩
  · by_contra hN
    have hi : Nat.find hex ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hbound : a (Nat.find hex) ≤ M := Finset.le_sup hi
    have hlarge := Nat.find_spec hex
    omega
  · intro i hi
    by_cases heq : i = Nat.find hex
    · rw [heq]
    · have hlt : i < Nat.find hex := by omega
      have hsmall : a i ≤ M := Nat.le_of_not_gt (Nat.find_min hex hlt)
      exact le_trans hsmall (Nat.le_of_lt (Nat.find_spec hex))

theorem descending_record_after {a : ℕ → ℕ} (ha : IsA118201 a) (N : ℕ) :
    ∃ n ≥ N, recordAt a n ∧ a (n+1) < a n ∧
      ∀ e, 0 < e → e < jump a n → UsedDiff a n e := by
  obtain ⟨m, hm, hr⟩ := exists_record_after ha (N+1)
  have alt (i : ℕ) : a (i+1) < a i ∨ a i < a (i+1) := by
    have hne : a (i+1) ≠ a i := fun h => by have := sequence_injective ha h; omega
    exact lt_or_gt_of_ne hne
  have findPeak : ∃ n ≥ N, recordAt a n ∧ a (n+1) < a n := by
    rcases alt m with hd | hu
    · exact ⟨m, by omega, hr, hd⟩
    have hr1 := record_succ hr hu
    rcases alt (m+1) with hd | hv
    · exact ⟨m+1, by omega, hr1, hd⟩
    exact ⟨m+2, by omega, record_succ hr1 hv, no_three_record_ascents ha (by omega) hr hu hv⟩
  obtain ⟨n, hn, hrn, hd⟩ := findPeak
  refine ⟨n, hn, hrn, hd, ?_⟩
  intro e he hlt
  by_contra hf
  have := record_min ha hrn he hf
  omega

end OMA.S_oeis_a118201
