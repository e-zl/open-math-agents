import OMAStatements.S_oeis_a118201

/-!
Finite coverage and a criterion for the remaining late visits in OEIS A118201.
A positive unused distance from the current vertex to a lower value forces that
value into the prefix as soon as the selected jump is at least that large.
The second hypothesis only concerns values still missing at their own cutoff.
-/

namespace OMA.R_oeis_a118201_R1
open OMA.S_oeis_a118201

def H1 : Prop := ∀ a : ℕ → ℕ, IsA118201 a → ∀ k ≤ 155, ∃ i ≤ 28969, a i = k

def H2 : Prop := ∀ a : ℕ → ℕ, IsA118201 a → ∀ k > 155, Fresh a (2*k) k →
  ∃ n ≥ 2*k, k < a n ∧ ¬ UsedDiff a n (a n-k) ∧
    a n-k ≤ Nat.dist (a (n+1)) (a n)

theorem lower_witness {a : ℕ → ℕ} (ha : IsA118201 a) {n k : ℕ}
    (hk : 0 < k) (hlt : k < a n) (hu : ¬ UsedDiff a n (a n-k))
    (hle : a n-k ≤ Nat.dist (a (n+1)) (a n)) : ∃ i ≤ n+1, a i = k := by
  by_cases hf : Fresh a n k
  · obtain ⟨d, hleast, hmove⟩ := ha.2 n
    have hdown : DownOK a n (a n-k) := by
      refine ⟨by omega, ?_⟩
      have heq : a n-(a n-k) = k := by omega
      simpa only [heq] using hf
    have hmin := hleast.2 (show Admissible a n (a n-k) from
      ⟨by omega, hu, Or.inl hdown⟩)
    have hdist : Nat.dist (a (n+1)) (a n) = d := by
      rcases hmove with ⟨hd, he⟩ | ⟨hd, he⟩
      · have := hd.1
        rw [he, Nat.dist]
        omega
      · simp [he, Nat.dist]
    have heq : d = a n-k := by omega
    rw [heq] at hmove
    rcases hmove with ⟨_, he⟩ | ⟨hn, _⟩
    · exact ⟨n+1, le_rfl, by omega⟩
    · exact False.elim (hn hdown)
  · unfold Fresh at hf
    push Not at hf
    obtain ⟨i, hi, he⟩ := hf
    exact ⟨i, by omega, he⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a118201.main := by
  intro hfinite hlate a ha k
  by_cases hsmall : k ≤ 155
  · obtain ⟨i, _, hi⟩ := hfinite a ha k hsmall
    exact ⟨i, hi⟩
  · by_cases hf : Fresh a (2*k) k
    · obtain ⟨n, _, hlt, hu, hle⟩ := hlate a ha k (by omega) hf
      obtain ⟨i, _, hi⟩ := lower_witness ha (by omega) hlt hu hle
      exact ⟨i, hi⟩
    · unfold Fresh at hf
      push Not at hf
      obtain ⟨i, _, hi⟩ := hf
      exact ⟨i, hi⟩

end OMA.R_oeis_a118201_R1
