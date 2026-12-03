import GoldRows
/-! Goldbach partitions count the distinct semiprime entries in each triangular row. -/

namespace GoldbachRows
open OeisA105020 OMA.R_OeisA105020_conjecture_R1 Finset

/-- A Goldbach partition is identified by its smaller prime, including the diagonal. -/
def partitions (c : ℕ) := (Icc 2 (c+1)).filter (fun p => p.Prime ∧ (2*c+2-p).Prime)

theorem witness_iff_partition (c t : ℕ) : t ∈ witnesses c ↔ t+1 ∈ partitions c := by
  constructor
  · intro h
    obtain ⟨hr,hs⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Icc.mp hr
    rw [entry_factors _ _ hu] at hs
    obtain ⟨hp,hq⟩ := prime_factors_of_semiprime (by omega) (by omega) hs
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,hp,by simpa only [show 2*c+2-(t+1)=2*c+1-t by omega] using hq⟩
  · intro h
    obtain ⟨hr,hp,hq⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Icc.mp hr
    simpa using pair_witness (c:=c) hp hq (by omega) (by omega)

theorem count_eq_partitions (c : ℕ) : (witnesses c).card = (partitions c).card := by
  have h : (witnesses c).image (fun t => t+1) = partitions c := by
    ext p
    constructor
    · intro hp
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
      exact (witness_iff_partition c t).mp ht
    · intro hp
      have hlo := (mem_Icc.mp (mem_filter.mp hp).1).1
      have he : p-1+1=p := by omega
      exact mem_image.mpr ⟨p-1,(witness_iff_partition c _).mpr (he ▸ hp),he⟩
  rw [← h,card_image_of_injective _ (by intro a b h; exact Nat.add_right_cancel h)]

theorem entry_strictly_increases {c t u : ℕ} (hlt : t < u) (hu : u ≤ c) :
    a (triangularNumber c+t) < a (triangularNumber c+u) := by
  rw [entry_factors _ _ (by omega), entry_factors _ _ hu]
  let d := u-t-1
  let z := c-u
  have eu : u = t+d+1 := by dsimp [d];omega
  have ec : c = u+z := by dsimp [z];omega
  have e₁ : 2*c+1-t=t+2*d+2*z+3 := by omega
  have e₂ : 2*c+1-u=t+d+2*z+2 := by omega
  rw [e₁,e₂,eu]
  nlinarith [Nat.zero_le (d*d),Nat.zero_le (d*z)]

theorem unbounded_distinct_values (K B : ℕ) :
    ∃ c > B, K < ((witnesses c).image (fun t => a (triangularNumber c+t))).card := by
  obtain ⟨c,hc,hw⟩ := unbounded_witnesses K B
  refine ⟨c,hc,?_⟩
  rw [card_image_of_injOn]
  · exact hw
  · intro t ht u hu he
    have ht' := (mem_Icc.mp (mem_filter.mp ht).1).2
    have hu' := (mem_Icc.mp (mem_filter.mp hu).1).2
    rcases lt_trichotomy t u with hh|hh|hh
    · exact False.elim ((entry_strictly_increases hh hu').ne he)
    · exact hh
    · exact False.elim ((entry_strictly_increases hh ht').ne he.symm)
end GoldbachRows
#print axioms GoldbachRows.count_eq_partitions
#print axioms GoldbachRows.unbounded_distinct_values
