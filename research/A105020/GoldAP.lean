import GoldCount
import PrimeClassCounts
/-! Arbitrarily many distinct semiprime values on rows with c+1 in a prescribed reduced class. -/
namespace GoldbachRows
open Finset OeisA105020

lemma odd_representative {r M : ℕ} (h : r.Coprime M) :
    ∃ a : ℕ, a.Coprime (2*M) ∧ a ≡ r [MOD M] := by
  by_cases ho : Odd r
  · exact ⟨r,Nat.coprime_mul_iff_right.mpr ⟨ho.coprime_two_right,h⟩,Nat.ModEq.refl _⟩
  have he : 2 ∣ r := by rw [Nat.dvd_iff_mod_eq_zero]; rw [Nat.odd_iff] at ho; omega
  have hM : Odd M := Nat.coprime_two_left.mp (Nat.Coprime.coprime_dvd_left he h)
  have hsum : Odd (r+M) := by rw [Nat.odd_iff] at *; omega
  exact ⟨r+M,Nat.coprime_mul_iff_right.mpr ⟨hsum.coprime_two_right,Nat.coprime_add_self_left.mpr h⟩,
    by change (r+M)%M=r%M; simp⟩

theorem unbounded_distinct_values_in_class (M r K B : ℕ) (hm : 0 < M) (hr : r.Coprime M) :
    ∃ c > B, c+1 ≡ r [MOD M] ∧
      K < ((witnesses c).image (fun t => a (triangularNumber c+t))).card := by
  obtain ⟨v,hv,he⟩ := odd_representative hr
  let : NeZero (2*M) := ⟨by omega⟩
  have unit : IsUnit (v : ZMod (2*M)) := (ZMod.isUnit_iff_coprime ..).mpr hv
  obtain ⟨N,hN⟩ := many_primes_in_class unit (K+B+1)
  let s := oddClassBelow (v : ZMod (2*M)) N
  have data (p : ℕ) (hp : p ∈ s) : p.Prime ∧ Odd p ∧ p ≤ N ∧ p ≡ v [MOD 2*M] := by
    obtain ⟨hn,hs⟩ := mem_erase.mp hp
    obtain ⟨hh,hp',hc⟩ := mem_filter.mp hs
    exact ⟨hp',hp'.odd_of_ne_two hn,(mem_range.mp hh).le,(ZMod.natCast_eq_natCast_iff ..).mp hc⟩
  obtain ⟨c,_,⟨p,hp,q,hq,hs⟩,hc⟩ := many_from_finite_with_sum (s:=s)
    (fun p hp => ⟨(data p hp).1,(data p hp).2.1,(data p hp).2.2.1⟩) hN
  have hsum := ((data p hp).2.2.2).add (data q hq).2.2.2
  rw [hs,show 2*c+2=2*(c+1) by omega,←two_mul v] at hsum
  have hmod := (Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) hsum).trans he
  have hsize : (witnesses c).card ≤ c := by
    calc (witnesses c).card ≤ (Icc 1 c).card := card_le_card (filter_subset _ _)
         _ = c := by simp
  refine ⟨c,by omega,hmod,?_⟩
  rw [card_image_of_injOn]
  · omega
  · intro t ht u hu eqv
    have ht' := (mem_Icc.mp (mem_filter.mp ht).1).2
    have hu' := (mem_Icc.mp (mem_filter.mp hu).1).2
    rcases lt_trichotomy t u with hh|hh|hh
    · exact False.elim ((entry_strictly_increases hh hu').ne eqv)
    · exact hh
    · exact False.elim ((entry_strictly_increases hh ht').ne eqv.symm)
end GoldbachRows
#print axioms GoldbachRows.unbounded_distinct_values_in_class
