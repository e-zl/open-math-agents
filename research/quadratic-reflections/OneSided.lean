import RationalShifts
/-! Arithmetic consequences assuming the precise field nonmembership supplied by Nesterenko. -/
namespace QuadraticReciprocals
noncomputable def exponential (d : ℝ) := Real.exp (2*(Real.pi*Real.sqrt d))

theorem reflected_transcendental_of_pi {d r : ℚ} (hd : 0 < d)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hpi : Real.pi ∉ IntermediateField.adjoin Alg ({exponential d} : Set ℝ)) :
    Transcendental ℚ (reflected r d) := by
  let L := IntermediateField.adjoin Alg ({exponential d} : Set ℝ)
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hs := Real.sqrt_pos.mpr hd'
  have sAlg : Real.sqrt (d:ℝ) ∈ Alg := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [Real.sq_sqrt hd'.le]
    exact isAlgebraic_algebraMap d
  have hsm : Real.sqrt (d:ℝ) ∈ L := L.algebraMap_mem (⟨_,sAlg⟩:Alg)
  have he : exponential d ∈ L := IntermediateField.subset_adjoin Alg _ (by simp)
  have hu : U d ∈ L := by
    rw [U,Real.cosh_eq,Real.exp_neg]
    exact L.div_mem (L.add_mem he (L.inv_mem he)) (L.natCast_mem 2)
  let t := Real.sinh (2*(Real.pi*Real.sqrt (d:ℝ)))
  have ht : t ∈ L := by
    dsimp [t];rw [Real.sinh_eq,Real.exp_neg]
    exact L.div_mem (L.sub_mem he (L.inv_mem he)) (L.natCast_mem 2)
  have htp : 0 < t := Real.sinh_pos_iff.mpr (by positivity)
  intro ha
  have hA : reflected r d ∈ L := L.algebraMap_mem (⟨_,mem_algebraicClosure_iff.mpr ha⟩:Alg)
  have hc : shift r ∈ L := L.algebraMap_mem (algShift r)
  have hAeq : reflected r d = V d/(U d-shift r) :=
    reflected_value (r:=(r:ℝ)) (by exact_mod_cast hr) (by exact_mod_cast hr') hd'
  have hV : V d ∈ L := by
    have H := (eq_div_iff (value_parameters hd' r).2).mp hAeq
    exact Eq.subst (motive:=fun w => w ∈ L) H (L.mul_mem hA (L.sub_mem hu hc))
  have H : V d*Real.sqrt (d:ℝ)/t=Real.pi := by dsimp [V,t] at *; field_simp [hs.ne',htp.ne']
  exact hpi (Eq.subst (motive:=fun w => w ∈ L) H (L.div_mem (L.mul_mem hV hsm) ht))

theorem one_sided_alternative {d r : ℚ} (hd : 0 < d) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hpi : Real.pi ∉ IntermediateField.adjoin Alg ({exponential d} : Set ℝ)) :
    Transcendental ℚ (total r d) ∨ Transcendental ℚ (total (1-(r:ℝ)) d) := by
  by_cases h : IsAlgebraic ℚ (total r d)
  · exact Or.inr fun h' => reflected_transcendental_of_pi hd hr hr' hpi (h.add h')
  · exact Or.inl h
end QuadraticReciprocals
#print axioms QuadraticReciprocals.reflected_transcendental_of_pi
#print axioms QuadraticReciprocals.one_sided_alternative
