import SumFields
/-! Specialize the field identities to rational shifts of the actual one-sided sums. -/
namespace QuadraticReciprocals
noncomputable abbrev Alg := algebraicClosure ℚ ℝ
noncomputable def reflected (r : ℚ) (d : ℝ) := total r d + total (1-(r:ℝ)) d
lemma shift_mem (r : ℚ) : shift r ∈ Alg := by
  have h : IsAlgebraic ℚ (Real.cos (((2*r:ℚ):ℝ)*Real.pi)) :=
    (Real.isAlgebraic_cos_rat_mul_pi (2*r)).extendScalars (Int.cast_injective (α:=ℚ))
  apply mem_algebraicClosure_iff.mpr
  have eqv : shift r = Real.cos (((2*r:ℚ):ℝ)*Real.pi) := by
    unfold shift
    push_cast
    congr 1
    ring
  rw [eqv]
  exact h
noncomputable def algShift (r : ℚ) : Alg := ⟨shift r,shift_mem r⟩
lemma value_parameters {d : ℝ} (hd : 0 < d) (r : ℚ) :
    V d ≠ 0 ∧ U d - shift r ≠ 0 := by
  have hs := Real.sqrt_pos.mpr hd
  have hh : 0 < 2*(Real.pi*Real.sqrt d) := by positivity
  have hu := Real.one_lt_cosh.mpr hh.ne'
  have hv := Real.sinh_pos_iff.mpr hh
  exact ⟨(div_pos (mul_pos Real.pi_pos hv) hs).ne',sub_ne_zero.mpr (by
    exact ne_of_gt (lt_of_le_of_lt (Real.cos_le_one _) hu))⟩

theorem field_of_reflected_values {d : ℝ} (hd : 0 < d) (r t : ℚ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) (he : shift r ≠ shift t) :
    IntermediateField.adjoin Alg ({reflected r d,reflected t d} : Set ℝ) =
      IntermediateField.adjoin Alg ({U d,V d} : Set ℝ) := by
  have h := same_generated_field (u:=U d) (v:=V d) (algShift r) (algShift t)
    (value_parameters hd r).1 (value_parameters hd r).2 (value_parameters hd t).2
    (by intro eqv;exact he (congrArg Subtype.val eqv))
  unfold reflected
  rw [reflected_value (r:=(r:ℝ)) (by exact_mod_cast hr) (by exact_mod_cast hr') hd,
    reflected_value (r:=(t:ℝ)) (by exact_mod_cast ht) (by exact_mod_cast ht') hd]
  exact h

end QuadraticReciprocals
#print axioms QuadraticReciprocals.field_of_reflected_values
