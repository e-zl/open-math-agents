import DifferenceProfile
import SkippedDistances

namespace OMA.S_oeis_a118201
open scoped Pointwise

-- For a starting vertex above r, both directions of every still-unused
-- distance through r point to earlier vertices with small outgoing jumps.
-- Translate the two signed copies by r to work inside the natural numbers.
theorem two_sided_profile {a : ℕ → ℕ} (ha : IsA118201 a) {n r : ℕ}
    (hr : r ≤ n) (hg : (missingThrough a n r).Nonempty) :
    3*(missingThrough a n r).card +
      ((Finset.range n).filter (fun i => r < jump a i ∧ r < a i)).card ≤ r := by
  classical
  let gaps := missingThrough a n r
  let high := (Finset.range n).filter (fun i => r < jump a i ∧ r < a i)
  let small := (Finset.range n).filter (fun i => jump a i ≤ r)
  let lows := gaps.image (fun d => r-d)
  let ups := gaps.image (fun d => r+d)
  let shifts := lows ∪ ups
  change 3*gaps.card+high.card ≤ r
  have prop {d} (h : d ∈ gaps) : 0<d ∧ d≤r ∧ ¬ UsedDiff a n d := by
    obtain ⟨hin,hu⟩ := Finset.mem_filter.mp h
    obtain ⟨hp,hle⟩ := Finset.mem_Icc.mp hin
    exact ⟨hp,hle,hu⟩
  by_cases haNE : high.Nonempty
  · obtain ⟨g,hm⟩ := hg
    have hgp := prop hm
    have hz : 0 ∈ small := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by rw [first_jump_one ha]; omega⟩
    have target : (high.image a) + shifts ⊆ (small.erase 0).image (fun i => a i+r) := by
      intro x h
      obtain ⟨v,hv,t,ht,rfl⟩ := Finset.mem_add.mp h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hiN,hj,hx⟩ := Finset.mem_filter.mp hi
      have hin := Finset.mem_range.mp hiN
      have block {d} (hd : d ∈ gaps) :
          a i + (r-d) ∈ (small.erase 0).image (fun y => a y+r) ∧
          a i + (r+d) ∈ (small.erase 0).image (fun y => a y+r) := by
        obtain ⟨hp,hle,hfree⟩ := prop hd
        have hf : ¬UsedDiff a i d := fun u => hfree (usedDiff_mono hin.le u)
        have room := lt_of_le_of_lt hle hx
        obtain ⟨⟨j,jpos,jlt,jval⟩,⟨k,kpos,klt,kval⟩⟩ := two_blockers ha hp (lt_of_le_of_lt hle hj) room hf
        have jl := blocker_jump_lt ha jlt hp room hf (Or.inl jval)
        have kl := blocker_jump_lt ha klt hp room hf (Or.inr kval)
        have mem {b : ℕ} (hpos : 0 < b) (hlt : b < i) (hs : jump a b < d) : b ∈ small.erase 0 :=
          Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩⟩
        exact ⟨Finset.mem_image.mpr ⟨j,mem jpos jlt jl,by omega⟩,
          Finset.mem_image.mpr ⟨k,mem kpos klt kl,by omega⟩⟩
      rcases Finset.mem_union.mp ht with ht | ht
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ht
        exact (block hd).1
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ht
        exact (block hd).2
    have dis : Disjoint lows ups := by
      apply Finset.disjoint_left.mpr
      rintro t hl hu
      obtain ⟨d,_,hd⟩ := Finset.mem_image.mp hl
      obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hu
      have := (prop he).1
      change r-d=t at hd
      change r+e=t at heq
      omega
    have lc : lows.card=gaps.card := by
      apply Finset.card_image_of_injOn
      intro d hd e he eq
      have hd' := (prop hd).2.1
      have he' := (prop he).2.1
      change r-d=r-e at eq
      omega
    have uc : ups.card=gaps.card := Finset.card_image_of_injOn (fun _ _ _ _ eq => Nat.add_left_cancel eq)
    have shiftsC : shifts.card=gaps.card+gaps.card := by
      rw [Finset.card_union_of_disjoint dis,lc,uc]
    have shiftsNE : shifts.Nonempty := by
      exact ⟨r+g,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g,hm,rfl⟩)⟩
    have sumBound := cauchy_davenport_add_of_linearOrder_isCancelAdd
      (show (high.image a).Nonempty from Finset.image_nonempty.mpr haNE) shiftsNE
    have highC : (high.image a).card=high.card :=
      Finset.card_image_of_injOn (fun _ _ _ _ eq => sequence_injective ha eq)
    have cap := Finset.card_le_card target
    have imC : ((small.erase 0).image (fun i => a i+r)).card ≤ (small.erase 0).card := Finset.card_image_le
    have erC := Finset.card_erase_add_one hz
    have smallC : small.card+gaps.card=r := count_short_jumps ha n r
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp haNE]
    have bound := missing_profile ha hr hg
    change n+3*gaps.card ≤ 2*r at bound
    simp only [Finset.card_empty,Nat.add_zero]
    omega

end OMA.S_oeis_a118201
