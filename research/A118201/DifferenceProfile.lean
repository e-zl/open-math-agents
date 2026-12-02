import Heights
import Mathlib.Combinatorics.Additive.CauchyDavenport

namespace OMA.S_oeis_a118201
open scoped Pointwise

open Classical in
noncomputable def missingThrough (a : ℕ → ℕ) (n r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 r).filter (fun d => ¬ UsedDiff a n d)

theorem count_short_jumps {a : ℕ → ℕ} (ha : IsA118201 a) (n r : ℕ) :
    ((Finset.range n).filter (fun i => jump a i ≤ r)).card + (missingThrough a n r).card = r := by
  classical
  let pool := Finset.Icc 1 r
  let gaps := missingThrough a n r
  let small := (Finset.range n).filter (fun i => jump a i ≤ r)
  have props {e} (he : e ∈ gaps) : 0 < e ∧ e ≤ r ∧ ¬ UsedDiff a n e := by
    obtain ⟨hin,hu⟩ := Finset.mem_filter.mp he
    exact ⟨(Finset.mem_Icc.mp hin).1,(Finset.mem_Icc.mp hin).2,hu⟩
  have smallImage : small.image (jump a) = pool \ gaps := by
    ext d
    constructor
    · rintro hd
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hin,hle⟩ := Finset.mem_filter.mp hi
      have used : UsedDiff a n (jump a i) := ⟨i,Finset.mem_range.mp hin,rfl⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨step_positive ha i,hle⟩,
        fun h => (props h).2.2 used⟩
    · intro hd
      obtain ⟨hin,hnot⟩ := Finset.mem_sdiff.mp hd
      have hu : UsedDiff a n d := by
        by_contra h
        exact hnot (Finset.mem_filter.mpr ⟨hin,h⟩)
      obtain ⟨i,hi,he⟩ := hu
      change d = jump a i at he
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,
        he ▸ (Finset.mem_Icc.mp hin).2⟩,he.symm⟩
  have countSmall : small.card + gaps.card = r := by
    have h := Finset.card_sdiff_add_card_eq_card (show gaps ⊆ pool from Finset.filter_subset _ _)
    have cardImg : (small.image (jump a)).card = small.card :=
      Finset.card_image_of_injOn (fun _ _ _ _ eq => differences_injective ha eq)
    rw [← smallImage, cardImg] at h
    simpa [pool,Nat.card_Icc] using h
  exact countSmall

-- Multiple gaps must compete for the same supply of earlier small-jump
-- vertices. Adding the whole gap set to the large-jump vertices retains
-- at least |large| + |gaps| - 1 distinct earlier witnesses.
theorem profile_with_prefix {a : ℕ → ℕ} (ha : IsA118201 a) {n r k : ℕ}
    (hr : r ≤ n) (hg : (missingThrough a n r).Nonempty)
    (early : ∀ i < k, i < n ∧ jump a i ≤ r ∧ ∀ e ∈ missingThrough a n r, a i < e) :
    n + 3*(missingThrough a n r).card + k ≤ 2*r + 1 := by
  classical
  let pool := Finset.Icc 1 r
  let gaps := missingThrough a n r
  let small := (Finset.range n).filter (fun i => jump a i ≤ r)
  let big := (Finset.range n) \ small
  let A := big.image a
  have props {e} (he : e ∈ gaps) : 0 < e ∧ e ≤ r ∧ ¬ UsedDiff a n e := by
    obtain ⟨hin,hu⟩ := Finset.mem_filter.mp he
    exact ⟨(Finset.mem_Icc.mp hin).1,(Finset.mem_Icc.mp hin).2,hu⟩
  obtain ⟨g,hg0⟩ := hg
  have hgp := props hg0
  have hn : 0 < n := by omega
  have countSmall : small.card + gaps.card = r := count_short_jumps ha n r
  have counts := Finset.card_sdiff_add_card_eq_card (show small ⊆ Finset.range n from Finset.filter_subset _ _)
  change big.card + small.card = (Finset.range n).card at counts
  rw [Finset.card_range] at counts
  have gapPos : 0 < gaps.card := Finset.card_pos.mpr ⟨g,hg0⟩
  have bigPos : 0 < big.card := by omega
  have hbigNE : A.Nonempty := Finset.image_nonempty.mpr (Finset.card_pos.mp bigPos)
  have contain : A + gaps ⊆ (small \ Finset.range k).image a := by
    intro x hx
    obtain ⟨v,hv,e,he,rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hin,hns⟩ := Finset.mem_sdiff.mp hi
    have hiN := Finset.mem_range.mp hin
    have hj : r < jump a i := by
      by_contra! h
      exact hns (Finset.mem_filter.mpr ⟨hin,h⟩)
    obtain ⟨hp,hle,hu⟩ := props he
    have hf : ¬ UsedDiff a i e := fun h => hu (usedDiff_mono hiN.le h)
    obtain ⟨j,hji,hsmall,heq⟩ := skipped_difference_earlier_small ha hp hf (lt_of_le_of_lt hle hj)
    have hout : j ∉ Finset.range k := by
      intro h
      have hlt := (early j (Finset.mem_range.mp h)).2.2 e he
      omega
    exact Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hji hiN), le_trans hsmall.le hle⟩,hout⟩, heq⟩
  have addBound := cauchy_davenport_add_of_linearOrder_isCancelAdd hbigNE (show gaps.Nonempty from ⟨g,hg0⟩)
  have aSize : A.card = big.card := Finset.card_image_of_injOn (fun _ _ _ _ h => sequence_injective ha h)
  have bound := Finset.card_le_card contain
  have hsmallImg : ((small \ Finset.range k).image a).card ≤ (small \ Finset.range k).card :=
    Finset.card_image_le
  have hearly : Finset.range k ⊆ small := by
    intro i hi
    have prop := early i (Finset.mem_range.mp hi)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr prop.1,prop.2.1⟩
  have hc := Finset.card_sdiff_add_card_eq_card hearly
  rw [Finset.card_range] at hc
  change n+3*gaps.card+k ≤ 2*r+1
  omega

theorem missing_profile {a : ℕ → ℕ} (ha : IsA118201 a) {n r : ℕ}
    (hr : r ≤ n) (hg : (missingThrough a n r).Nonempty) :
    n + 3*(missingThrough a n r).card ≤ 2*r := by
  classical
  obtain ⟨g,hin⟩ := (show (missingThrough a n r).Nonempty from hg)
  have hp := Finset.mem_Icc.mp (Finset.mem_filter.mp hin).1
  have h := profile_with_prefix ha hr hg (k:=1) (by
    intro i hi
    have : i=0 := by omega
    subst i
    refine ⟨by omega, by rw [first_jump_one ha]; omega, ?_⟩
    intro e he
    rw [ha.1]
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1)
  omega

-- With at least k early vertices accounted for, the one-third bound has a
-- growing additive saving. A positive unused e always satisfies n+2 ≤ 2e.
theorem sharp_profile {a : ℕ → ℕ} (ha : IsA118201 a) {n r k : ℕ}
    (hr : r ≤ n) (hg : (missingThrough a n r).Nonempty)
    (hk : 5 ≤ k) (hn : k*(k-1) ≤ n) :
    n + 3*(missingThrough a n r).card + k ≤ 2*r+1 := by
  classical
  have bound {e} (he : e ∈ missingThrough a n r) : n+2 ≤ 2*e := by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp he
    have h := unused_difference_count ha (Finset.mem_Icc.mp h1).1 h2
    omega
  obtain ⟨g,hg'⟩ := (show (missingThrough a n r).Nonempty from hg)
  have hgr := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg').1).2
  have hglo := bound hg'
  have hfour : 4*k ≤ k*(k-1) := by nlinarith [Nat.mul_le_mul_left k (show 4 ≤ k-1 by omega)]
  apply profile_with_prefix ha hr hg
  intro i hi
  have hd := step_bound ha i
  change jump a i ≤ 2*i+1 at hd
  refine ⟨by omega,by omega, ?_⟩
  intro e he
  have hb := bound he
  have ht := triangular_height ha i i le_rfl
  have hm := Nat.mul_le_mul (show i ≤ k-1 by omega) (show i+1 ≤ k by omega)
  rw [Nat.mul_comm (k-1) k] at hm
  omega

theorem one_third_missing {a : ℕ → ℕ} (ha : IsA118201 a) (n : ℕ) :
    3*(missingThrough a n n).card ≤ n := by
  by_cases h : (missingThrough a n n).Nonempty
  · have := missing_profile ha (n:=n) (r:=n) le_rfl h
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

theorem one_third_with_saving {a : ℕ → ℕ} (ha : IsA118201 a) {n k : ℕ}
    (hk : 5 ≤ k) (hn : k*(k-1) ≤ n) :
    3*(missingThrough a n n).card + k ≤ n+1 := by
  by_cases h : (missingThrough a n n).Nonempty
  · have := sharp_profile ha (n:=n) (r:=n) le_rfl h hk hn
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp only [Finset.card_empty, Nat.mul_zero, Nat.zero_add]
    have := Nat.mul_le_mul_left k (show 1 ≤ k-1 by omega)
    omega

end OMA.S_oeis_a118201
