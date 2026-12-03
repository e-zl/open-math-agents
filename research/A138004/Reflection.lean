import OMAReductions.R_oeis_a138004_R1
import Mathlib.Tactic
import Mathlib.Data.Fin.Rev

namespace DucciCertificate
open Function OMA.S_oeis_a138004 OMA.R_oeis_a138004_R1

lemma turn_reflect_turn {k : ℕ} (hk : 0 < k) (i : Fin k) :
    finRotate k (finRotate k i).rev = i.rev := by
  apply Fin.ext
  simp only [finRotate_val hk, Fin.val_rev]
  have hi := i.isLt
  by_cases h : i.val+1=k
  · rw [h, Nat.mod_self]
    simp [show k-1+1=k by omega]
  · have hh : i.val+1<k := by omega
    rw [Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt (by omega)]
    omega

lemma iterate_reflection {k : ℕ} (hk : 0 < k) (x : Fin k → ZMod 2) (n : ℕ) (i : Fin k) :
    ducci^[n] (fun j => x j.rev) i = ducci^[n] x (((finRotate k)^[n] i).rev) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [iterate_succ_apply' ducci, ducci, ih]
    rw [iterate_succ_apply (f:=⇑(finRotate k))]
    have h : (finRotate k)^[n] (finRotate k i) = finRotate k ((finRotate k)^[n] i) :=
      (Function.iterate_succ_apply (⇑(finRotate k)) n i).symm.trans
        (Function.iterate_succ_apply' (⇑(finRotate k)) n i)
    rw [h, turn_reflect_turn hk, add_comm]

/-- Every uniform nonzero period at an odd width is divisible by the width. -/
theorem width_dvd_period {k m : ℕ} (ho : Odd k) (hu : nontrivialCycleLengths k = {m}) :
    k ∣ m := by
  have hk3 := three_le_of_uniform ho hu
  have hk : 0 < k := by omega
  let i : Fin k := ⟨0,hk⟩
  let x : Fin k → ZMod 2 := fun j => (if j = i.rev then 1 else 0) + 1
  have hsum : ∑ j, x j = 0 := by
    simp only [x, Finset.sum_add_distrib]
    simp [zmod2_odd_cast ho, zmod2_add_self]
  have hx := mem_periodicPts_of_sum_eq_zero ho hsum
  have hs : ∑ j : Fin k, x j.rev = 0 :=
    (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin k)) x).trans hsum
  have hy := mem_periodicPts_of_sum_eq_zero ho hs
  have hr := iterate_reflection hk x m i
  rw [ducci_iterate_uniform_eq hu hy, ducci_iterate_uniform_eq hu hx] at hr
  have ht : (finRotate k)^[m] i = i := by
    by_contra hn
    have hn' : ((finRotate k)^[m] i).rev ≠ i.rev := fun hh => hn (Fin.rev_inj.mp hh)
    simpa [x, hn', zmod2_add_self] using hr
  have hval := congrArg Fin.val ht
  rw [finRotate_iterate_val hk] at hval
  exact Nat.dvd_of_mod_eq_zero (by simpa [i] using hval)

#print axioms width_dvd_period
end DucciCertificate
