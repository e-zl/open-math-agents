import OMAReductions.R_oeis_a138004_R1
import Mathlib.Tactic

/-!
This reduction treats finite prime squares separately. For larger primes, it asks
for an explicit divisor of the Fermat period at which one cyclic orbit has both
a nonzero orbit sum and a moved starting point. Every test in H2 uses the same
two adjacent bits at time zero.
-/
namespace OMA.R_oeis_a138004_R1_H1_R1
open Function Finset OMA.S_oeis_a138004 OMA.R_oeis_a138004_R1

def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → Odd p → p < 1048576 →
    ∀ m : ℕ, nontrivialCycleLengths (p^2) ≠ {m}

def H2 : Prop :=
  ∀ p r : ℕ, Nat.Prime p → Odd p → 1048576 ≤ p → Odd r → 0 < r →
    p^2 ∣ 2^r-1 → p^2 ∣ 2^(p-1)-1 →
    (∀ t, 0 < t → t < r → ¬ p ∣ 2^t-1) →
    let b := ducci (fun i : Fin (p^2) => if i.val = 1 then (1 : ZMod 2) else 0)
    ∃ t q : ℕ, 0 < t ∧ q*t = 2^r-1 ∧ ducci^[t] b ≠ b ∧
      (∑ j ∈ Finset.range q, ducci^[j*t] b) ≠ 0

lemma iter_sum_add {k} (t : ℕ) (a b : Fin k → ZMod 2) :
    ducci^[t] (a+b) = ducci^[t] a + ducci^[t] b := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply', iterate_succ_apply']
    funext i
    simp only [ducci, Pi.add_apply]
    abel

lemma orbit_sum_identity {k} (t q : ℕ) (b : Fin k → ZMod 2) :
    ducci^[t] (∑ j ∈ range q, ducci^[j*t] b) + b =
      (∑ j ∈ range q, ducci^[j*t] b) + ducci^[q*t] b := by
  induction q with
  | zero => simp [ducci_iterate_zero]
  | succ q ih =>
    rw [sum_range_succ, iter_sum_add, ← iterate_add_apply, Nat.succ_mul, Nat.add_comm (q*t) t]
    linear_combination (norm := abel) ih

lemma period_of_image {k r : ℕ} (hk : 0 < k) (hr : k ∣ 2^r-1) (a : Fin k → ZMod 2) :
    IsPeriodicPt ducci (2^r-1) (ducci a) := by
  have hmod := pow_two_sub_one_dvd_iff_modEq.mp hr
  have hrot (i : Fin k) : (finRotate k)^[2^r] i = finRotate k i := by
    simpa only [iterate_one] using finRotate_iterate_eq_of_modEq hk hmod i
  change ducci^[2^r-1] (ducci a) = ducci a
  rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel Nat.one_le_two_pow]
  funext i
  rw [ducci_iterate_pow_two, hrot]
  rfl

theorem main : H1 → H2 → OMA.R_oeis_a138004_R1.H1 := by
  intro hs hl p r m hp ho hr hpos hdiv hw hminimal _
  by_cases hsmall : p < 1048576
  · exact hs p hp ho hsmall m
  · let a : Fin (p^2) → ZMod 2 := fun i => if i.val = 1 then 1 else 0
    let b := ducci a
    obtain ⟨t,q,ht,hqt,hmoved,hnon⟩ := hl p r hp ho (by omega) hr hpos hdiv hw hminimal
    change ducci^[t] b ≠ b at hmoved
    change (∑ j ∈ range q, ducci^[j*t] b) ≠ 0 at hnon
    have hpositive := hp.pos
    have hper := period_of_image (by positivity : 0 < p^2) hdiv a
    have hM : 0 < 2^r-1 := by have := Nat.one_lt_two_pow (by omega : r ≠ 0); omega
    have hb : b ∈ periodicPts ducci := mk_mem_periodicPts hM hper
    have hf : ducci^[q*t] b = b := hqt ▸ hper.eq
    have hs' := orbit_sum_identity t q b
    rw [hf] at hs'
    have hfix : IsPeriodicPt ducci t (∑ j ∈ range q, ducci^[j*t] b) := add_right_cancel hs'
    intro hu
    have hmin := minimalPeriod_eq_of_uniform hu hnon (mk_mem_periodicPts ht hfix)
    exact hmoved ((show IsPeriodicPt ducci m b from ducci_iterate_uniform_eq hu hb).trans_dvd
      (hmin ▸ hfix.minimalPeriod_dvd))
end OMA.R_oeis_a138004_R1_H1_R1
