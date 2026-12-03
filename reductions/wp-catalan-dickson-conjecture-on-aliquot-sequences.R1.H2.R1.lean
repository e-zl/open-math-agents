import OMAReductions.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1
import Mathlib

/-!
The five representatives below are the classical Lehmer five (see Paul Zimmermann's
aliquot sequence records and OEIS A131884). The finite obligation is independent
of the five unknown tails. Seven exact mergers transfer boundedness to the other
exceptional starts. Above 1000 it suffices to find a repeated term on each abundant
orbit disjoint from every orbit with a smaller start.
-/
namespace OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R1
open Function OMA.S_wp_catalan_dickson_conjecture_on_aliquot_sequences

private lemma back (f : ℕ → ℕ) (x u : ℕ)
    (h : ∃ B, ∀ t : ℕ, f^[t] (f^[u] x) ≤ B) : ∃ B, ∀ t : ℕ, f^[t] x ≤ B := by
  induction u generalizing x with
  | zero => simpa using h
  | succ u ih =>
    rw [iterate_succ_apply] at h
    obtain ⟨b,hb⟩ := ih (f x) h
    refine ⟨max x b, ?_⟩
    intro t
    cases t with
    | zero => exact le_max_left _ _
    | succ t => rw [iterate_succ_apply]; exact le_trans (hb t) (le_max_right _ _)

private lemma shared (f : ℕ → ℕ) (x y i j : ℕ) (he : f^[i] x = f^[j] y)
    (h : ∃ B, ∀ t : ℕ, f^[t] y ≤ B) : ∃ B, ∀ t : ℕ, f^[t] x ≤ B := by
  apply back f x i
  obtain ⟨b,hb⟩ := h
  exact ⟨b, fun t => by rw [he, ← iterate_add_apply]; exact hb _⟩

private lemma repeat_bounded (f : ℕ → ℕ) (x i j : ℕ) (hlt : i < j)
    (he : f^[i] x = f^[j] x) : ∃ B, ∀ t : ℕ, f^[t] x ≤ B := by
  apply back f x i
  have hp : IsPeriodicPt f (j-i) (f^[i] x) := by
    change f^[j-i] (f^[i] x) = f^[i] x
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, ← he]
  refine ⟨∑ k ∈ Finset.range (j-i), f^[k] (f^[i] x), fun t => ?_⟩
  rw [← hp.iterate_mod_apply t]
  exact Finset.single_le_sum (f := fun k => f^[k] (f^[i] x)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.mod_lt t (Nat.sub_pos_of_lt hlt)))

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1000 → n ∉ [276,306,396,552,564,660,696,780,828,888,966,996] →
    ∀ t : ℕ, aliquot^[t] n < 10^49

def H2 : Prop :=
  ∀ n : ℕ, n ∈ [276,552,564,660,966] → ∃ B : ℕ, ∀ t : ℕ, aliquot^[t] n ≤ B

def H3 : Prop :=
  ∀ n : ℕ, 1000 < n → n < aliquot n →
    (∀ y < n, ∀ i j : ℕ, aliquot^[i] n ≠ aliquot^[j] y) →
    ∃ i j : ℕ, i < j ∧ aliquot^[i] n = aliquot^[j] n

theorem main : H1 → H2 → H3 →
    OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1.H2 := by
  intro finite five large
  suffices all : ∀ n : ℕ, ∃ B : ℕ, ∀ t : ℕ, aliquot^[t] n ≤ B from fun n _ => all n
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 1000
    · by_cases bad : n ∈ [276,306,396,552,564,660,696,780,828,888,966,996]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
        rcases bad with h|h|h|h|h|h|h|h|h|h|h|h <;> subst n
        · exact five _ (by decide)
        · exact shared aliquot 306 276 1 1 (by decide +kernel) (five _ (by decide))
        · exact shared aliquot 396 276 0 1 (by decide +kernel) (five _ (by decide))
        · exact five _ (by decide)
        · exact five _ (by decide)
        · exact five _ (by decide)
        · exact shared aliquot 696 276 0 2 (by decide +kernel) (five _ (by decide))
        · exact shared aliquot 780 564 0 1 (by decide +kernel) (five _ (by decide))
        · exact shared aliquot 828 660 1 1 (by decide +kernel) (five _ (by decide))
        · exact shared aliquot 888 552 0 1 (by decide +kernel) (five _ (by decide))
        · exact five _ (by decide)
        · exact shared aliquot 996 660 1 1 (by decide +kernel) (five _ (by decide))
      · exact ⟨10^49,fun t => (finite n small bad t).le⟩
    · by_cases meet : ∃ y < n, ∃ i j : ℕ, aliquot^[i] n = aliquot^[j] y
      · obtain ⟨y,hy,i,j,he⟩ := meet
        exact shared aliquot n y i j he (ih y hy)
      · push Not at meet
        have hn : n ≤ aliquot n := by
          by_contra! h
          exact meet _ h 1 0 rfl
        rcases hn.eq_or_lt with he | hab
        · exact repeat_bounded aliquot n 0 1 (by decide) he
        · obtain ⟨i,j,hl,he⟩ := large n (by omega) hab meet
          exact repeat_bounded aliquot n i j hl he
end OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R1
