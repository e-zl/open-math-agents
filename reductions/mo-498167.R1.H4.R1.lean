import OMAReductions.R_mo_498167_R1
import Mathlib

/-!
Reflect the shift across one half. The symmetric part has a cotangent formula.
The antisymmetric part is a convergent series of differences with cubic decay.
Integer and half-integer shifts are separated into two explicit constants. See
MathOverflow answer 516262, which supplies the transcendence of those cases
using Corollary 6 of Nesterenko, Modular functions and transcendence questions.
The arithmetic of the asymmetric difference for other shifts remains open.
-/

namespace OMA.R_mo_498167_R1_H4_R1

def H1 : Prop :=
  let F := fun (r d : ℝ) => ∑' n : ℕ, (((n:ℝ)+r)^2+d)⁻¹
  let C := fun (r d : ℝ) => -((Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*⟨r,Real.sqrt d⟩)).im / Real.sqrt d
  let D := fun (r d : ℝ) => ∑' n : ℕ, ((1-2*r)*(2*(n:ℝ)+1))/((((n:ℝ)+r)^2+d)*(((n:ℝ)+(1-r))^2+d))
  ∀ r d : ℝ, 0 ≤ r → r ≤ 1 → 0 < d →
    F r d + F (1-r) d = C r d ∧ F r d - F (1-r) d = D r d

def H2 : Prop :=
  let C := fun (r d : ℝ) => -((Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*⟨r,Real.sqrt d⟩)).im / Real.sqrt d
  ∀ d : ℚ, 0 < d → ∀ q : ℚ, C 0 d ≠ (q:ℝ) ∧ C (1/2) d ≠ (q:ℝ)

def H3 : Prop :=
  let C := fun (r d : ℝ) => -((Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*⟨r,Real.sqrt d⟩)).im / Real.sqrt d
  let D := fun (r d : ℝ) => ∑' n : ℕ, ((1-2*r)*(2*(n:ℝ)+1))/((((n:ℝ)+r)^2+d)*(((n:ℝ)+(1-r))^2+d))
  ∀ r d : ℚ, 0 < r → r < 1/2 → 0 < d → ∀ q : ℚ,
    (D r d)^2 ≠ (C r d - 2*(q:ℝ))^2

theorem main : H1 → H2 → H3 → OMA.R_mo_498167_R1.H4 := by
  intro pair endpoints interior r d hr hr' hd q hsum
  let F := fun (r d : ℝ) => ∑' n : ℕ, (((n:ℝ)+r)^2+d)⁻¹
  let C := fun (r d : ℝ) => -((Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*⟨r,Real.sqrt d⟩)).im / Real.sqrt d
  let D := fun (r d : ℝ) => ∑' n : ℕ, ((1-2*r)*(2*(n:ℝ)+1))/((((n:ℝ)+r)^2+d)*(((n:ℝ)+(1-r))^2+d))
  change ∀ r d : ℝ, 0 ≤ r → r ≤ 1 → 0 < d →
    F r d + F (1-r) d = C r d ∧ F r d - F (1-r) d = D r d at pair
  change ∀ d : ℚ, 0 < d → ∀ q : ℚ, C 0 d ≠ (q:ℝ) ∧ C (1/2) d ≠ (q:ℝ) at endpoints
  change ∀ r d : ℚ, 0 < r → r < 1/2 → 0 < d → ∀ q : ℚ,
    (D r d)^2 ≠ (C r d - 2*(q:ℝ))^2 at interior
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hf : F r d = q := hsum.tsum_eq
  by_cases h1 : r = 1
  · subst r
    simp only [Rat.cast_one] at hf hsum
    have hzero : HasSum (fun n : ℕ => (((n:ℝ)+0)^2+(d:ℝ))⁻¹) ((q:ℝ)+(d:ℝ)⁻¹) := by
      have hh : HasSum (fun n : ℕ => ((((n+1:ℕ):ℝ)+0)^2+(d:ℝ))⁻¹) (q:ℝ) := by simpa using hsum
      simpa using (hasSum_nat_add_iff (f:=fun n : ℕ => (((n:ℝ)+0)^2+(d:ℝ))⁻¹) 1).mp hh
    have hz : F 0 d = (q:ℝ)+(d:ℝ)⁻¹ := hzero.tsum_eq
    have h := (pair 0 d (by norm_num) (by norm_num) hd').1
    simp only [sub_zero] at h
    apply (endpoints d hd (2*q+d⁻¹)).1
    push_cast
    linarith
  by_cases hhalf : r = 1/2
  · subst r
    norm_num at hf
    have h := (pair (1/2) d (by norm_num) (by norm_num) hd').1
    norm_num at h
    apply (endpoints d hd (2*q)).2
    push_cast
    linarith
  have both (u : ℚ) (hu : 0 < u) (hu' : u < 1/2) :
      F u d ≠ q ∧ F (1-(u:ℝ)) d ≠ q := by
    have hu₀ : (0:ℝ) ≤ u := by exact_mod_cast hu.le
    have hu₁ : (u:ℝ) ≤ 1 := by exact_mod_cast (show u ≤ 1 by linarith)
    obtain ⟨hs,hdiff⟩ := pair u d hu₀ hu₁ hd'
    have hneq := interior u d hu hu' hd q
    rw [← hs, ← hdiff] at hneq
    constructor <;> intro he <;> apply hneq <;> rw [he] <;> ring
  rcases lt_or_gt_of_ne hhalf with hl|hl
  · exact (both r hr hl).1 hf
  · have hn := (both (1-r) (sub_pos.mpr (lt_of_le_of_ne hr' h1)) (by linarith)).2
    apply hn
    simpa using hf
end OMA.R_mo_498167_R1_H4_R1
