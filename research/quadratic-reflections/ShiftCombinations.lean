import NesterenkoReduction
/-! Nonzero algebraic linear combinations of distinct reflected values are transcendental. -/
namespace QuadraticReciprocals

lemma exponential_transcendental (H : NesterenkoCorollary) {d : ℚ} (hd : 0 < d) :
    Transcendental Alg (exponential d) := by
  obtain ⟨D,b,_,_,he⟩ := rational_power hd
  rename_i hD _
  let _ : Algebra.IsAlgebraic ℚ Alg := algebraicClosure.isAlgebraic ℚ ℝ
  have hi := (H D hD).extendScalars Alg
  have ht : Transcendental Alg (Real.exp (Real.pi*Real.sqrt D)) := hi.transcendental 1
  intro halg
  apply ht
  apply IsAlgebraic.of_pow (n:=2) (by decide)
  rw [←he];exact halg.pow b

lemma U_transcendental (H : NesterenkoCorollary) {d : ℚ} (hd : 0 < d) :
    Transcendental Alg (U d) := by
  let E := exponential d
  have hn : E ≠ 0 := (Real.exp_pos _).ne'
  have h : U d=(E+E⁻¹)/2 := by rw [U,Real.cosh_eq,Real.exp_neg];rfl
  have eqv : (E-U d)^2=(U d)^2-1 := by rw [h];field_simp [hn];ring
  intro alg
  have hsub : IsAlgebraic Alg (E-U d) := IsAlgebraic.of_pow (n:=2) (by decide)
    (eqv ▸ (alg.pow 2).sub isAlgebraic_one)
  exact exponential_transcendental H hd (by simpa [E] using hsub.add alg)

lemma V_not_in_U (H : NesterenkoCorollary) {d : ℚ} (hd : 0 < d) :
    V d ∉ IntermediateField.adjoin Alg ({U d} : Set ℝ) := by
  let L := IntermediateField.adjoin Alg ({exponential d} : Set ℝ)
  have he : exponential d ∈ L := IntermediateField.subset_adjoin Alg _ (by simp)
  have hu : U d ∈ L := by
    rw [U,Real.cosh_eq,Real.exp_neg]
    exact L.div_mem (L.add_mem he (L.inv_mem he)) (L.natCast_mem 2)
  have hle : IntermediateField.adjoin Alg ({U d} : Set ℝ) ≤ L :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hu)
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hs := Real.sqrt_pos.mpr hd'
  have sAlg : Real.sqrt (d:ℝ) ∈ Alg := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [Real.sq_sqrt hd'.le]; exact isAlgebraic_algebraMap d
  have hsm : Real.sqrt (d:ℝ) ∈ L := L.algebraMap_mem (⟨_,sAlg⟩:Alg)
  let t := Real.sinh (2*(Real.pi*Real.sqrt (d:ℝ)))
  have ht : t ∈ L := by
    dsimp [t];rw [Real.sinh_eq,Real.exp_neg]
    exact L.div_mem (L.sub_mem he (L.inv_mem he)) (L.natCast_mem 2)
  have htp : 0 < t := Real.sinh_pos_iff.mpr (by positivity)
  have eqv : V d*Real.sqrt (d:ℝ)/t=Real.pi := by dsimp [V,t] at *;field_simp [hs.ne',htp.ne']
  intro hV
  exact pi_outside_of_nesterenko H hd (Eq.subst (motive:=fun w => w ∈ L) eqv
    (L.div_mem (L.mul_mem (hle hV) hsm) ht))

theorem combination_from_nesterenko {ι : Type*} (H : NesterenkoCorollary) {d : ℚ} (hd : 0<d)
    (r : ι → ℚ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hc : Function.Injective (fun i => algShift (r i)))
    (s : Finset ι) (a : ι → Alg) (hn : ∃ i ∈ s, a i ≠ 0) :
    Transcendental ℚ (∑ i ∈ s, a i • reflected (r i) d) := by
  intro halg
  have hmem := mem_algebraicClosure_iff.mpr halg
  let L := IntermediateField.adjoin Alg ({U d} : Set ℝ)
  have hL : (∑ i ∈ s, a i • reflected (r i) d) ∈ L := L.algebraMap_mem (⟨_,hmem⟩:Alg)
  apply combination_outside (U_transcendental H hd) (V_not_in_U H hd) hc s a hn
  have eqv (i : ι) : reflected (r i) d = V d/(U d-shift (r i)) :=
    reflected_value (r:=((r i):ℝ)) (by exact_mod_cast (hr i).1) (by exact_mod_cast (hr i).2) (by exact_mod_cast hd)
  simp_rw [eqv] at hL
  exact hL
end QuadraticReciprocals
#print axioms QuadraticReciprocals.combination_from_nesterenko
