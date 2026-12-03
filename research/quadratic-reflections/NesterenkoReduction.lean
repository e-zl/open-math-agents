import OneSided
/-! A reduction of the reflected one-sided alternative to Nesterenko's published Corollary 6. -/
namespace QuadraticReciprocals
def NesterenkoCorollary : Prop := ∀ D : ℕ, 0 < D →
  AlgebraicIndependent ℚ ![Real.pi,Real.exp (Real.pi*Real.sqrt D)]

lemma rational_power {d : ℚ} (hd : 0 < d) :
    ∃ D b : ℕ, 0 < D ∧ 0 < b ∧
      (exponential d)^b = (Real.exp (Real.pi*Real.sqrt D))^2 := by
  let a := d.num.natAbs
  let b := d.den
  have hi := Rat.num_pos.mpr hd
  have haZ : (a:ℤ)=d.num := Int.natAbs_of_nonneg hi.le
  have ha : 0<a := by omega
  have hb : 0<b := d.den_pos
  have haR : (a:ℝ)=d.num := by exact_mod_cast haZ
  have hbR : (0:ℝ)<b := by exact_mod_cast hb
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have he : (d:ℝ)*b=a := by rw [Rat.cast_def,haR]; change (d.num:ℝ)/b*b=d.num;field_simp
  have hs : (b:ℝ)*Real.sqrt (d:ℝ) = Real.sqrt ((a*b:ℕ):ℝ) := by
    rw [←Real.sqrt_sq (by positivity : 0≤(b:ℝ)*Real.sqrt (d:ℝ))]
    congr 1
    rw [mul_pow,Real.sq_sqrt hdR.le,Nat.cast_mul]
    linear_combination (b:ℝ)*he
  refine ⟨a*b,b,Nat.mul_pos ha hb,hb,?_⟩
  unfold exponential
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul]
  congr 1
  push_cast
  push_cast at hs
  linear_combination 2*Real.pi*hs

theorem pi_outside_of_nesterenko (H : NesterenkoCorollary) {d : ℚ} (hd : 0 < d) :
    Real.pi ∉ IntermediateField.adjoin Alg ({exponential d} : Set ℝ) := by
  obtain ⟨D,b,hD,hb,he⟩ := rational_power hd
  let P := Real.exp (Real.pi*Real.sqrt D)
  let L := IntermediateField.adjoin Alg ({P} : Set ℝ)
  let _ : Algebra.IsAlgebraic ℚ Alg := algebraicClosure.isAlgebraic ℚ ℝ
  have hind : AlgebraicIndependent Alg ![Real.pi,P] := (H D hD).extendScalars Alg
  have hπ : Transcendental L Real.pi := by
    apply IntermediateField.transcendental_adjoin_iff.mpr
    have ht := hind.transcendental_adjoin (s:=({1} : Set (Fin 2))) (i:=0) (by decide)
    have hset : ![Real.pi,P] '' ({1} : Set (Fin 2)) = {P} := by rw [Set.image_singleton]; rfl
    rw [hset] at ht
    exact ht
  have hP : P ∈ L := IntermediateField.subset_adjoin Alg _ (by simp)
  have algP : IsAlgebraic L P := isAlgebraic_algebraMap (⟨_,hP⟩:L)
  have algE : IsAlgebraic L (exponential d) := by
    apply IsAlgebraic.of_pow hb
    rw [he];exact algP.pow 2
  have sub : IntermediateField.adjoin Alg ({exponential d} : Set ℝ) ≤
      (algebraicClosure L ℝ).restrictScalars Alg := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    have ez : z=exponential d := hz
    subst z
    exact mem_algebraicClosure_iff.mpr algE
  exact fun hm => hπ (mem_algebraicClosure_iff.mp (sub hm))

theorem reflected_from_nesterenko (H : NesterenkoCorollary) {d r : ℚ}
    (hd : 0 < d) (hr : 0 ≤ r) (hr' : r ≤ 1) : Transcendental ℚ (reflected r d) :=
  reflected_transcendental_of_pi hd hr hr' (pi_outside_of_nesterenko H hd)

theorem either_from_nesterenko (H : NesterenkoCorollary) {d r : ℚ}
    (hd : 0 < d) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Transcendental ℚ (total r d) ∨ Transcendental ℚ (total (1-(r:ℝ)) d) :=
  one_sided_alternative hd hr hr' (pi_outside_of_nesterenko H hd)
end QuadraticReciprocals
#print axioms QuadraticReciprocals.reflected_from_nesterenko
#print axioms QuadraticReciprocals.either_from_nesterenko
