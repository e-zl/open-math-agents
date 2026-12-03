import CotSum
/-! The reflected reciprocal sum as a rational function of cos(2πr). -/
namespace QuadraticReciprocals
lemma cot_imaginary (x y : ℝ) (hy : 0 < y) :
    -(Complex.cot ⟨x,y⟩).im = Real.sinh (2*y)/(Real.cosh (2*y)-Real.cos (2*x)) := by
  have hs : Complex.sin ⟨x,y⟩ = ⟨Real.sin x*Real.cosh y, Real.cos x*Real.sinh y⟩ := by
    rw [Complex.sin_eq]; apply Complex.ext <;>
      simp [←Complex.ofReal_sin,←Complex.ofReal_cos,←Complex.ofReal_sinh,←Complex.ofReal_cosh]
  have hc : Complex.cos ⟨x,y⟩ = ⟨Real.cos x*Real.cosh y, -(Real.sin x*Real.sinh y)⟩ := by
    rw [Complex.cos_eq]; apply Complex.ext <;>
      simp [←Complex.ofReal_sin,←Complex.ofReal_cos,←Complex.ofReal_sinh,←Complex.ofReal_cosh]
  let D := (Real.sin x*Real.cosh y)^2+(Real.cos x*Real.sinh y)^2
  have ht := Real.sin_sq_add_cos_sq x
  have hh := Real.cosh_sq_sub_sinh_sq y
  have he : 2*D = Real.cosh (2*y) - Real.cos (2*x) := by
    rw [Real.cosh_two_mul,Real.cos_two_mul_eq_one_sub]
    dsimp [D]
    linear_combination 2*(Real.sin x)^2*hh + 2*(Real.sinh y)^2*ht - hh
  have hpos : 0 < D := by
    have := Real.one_lt_cosh.mpr (by linarith : 2*y ≠ 0)
    have := Real.cos_le_one (2*x);linarith
  rw [Complex.cot,hc,hs,Complex.div_im,Complex.normSq_apply]
  change -(-(Real.sin x*Real.sinh y)*(Real.sin x*Real.cosh y)/
    ((Real.sin x*Real.cosh y)*(Real.sin x*Real.cosh y)+(Real.cos x*Real.sinh y)*(Real.cos x*Real.sinh y))-
    (Real.cos x*Real.cosh y)*(Real.cos x*Real.sinh y)/
    ((Real.sin x*Real.cosh y)*(Real.sin x*Real.cosh y)+(Real.cos x*Real.sinh y)*(Real.cos x*Real.sinh y)))=_
  rw [show (Real.sin x*Real.cosh y)*(Real.sin x*Real.cosh y)+(Real.cos x*Real.sinh y)*(Real.cos x*Real.sinh y)=D by simp [D,sq]]
  rw [←he,Real.sinh_two_mul]
  field_simp [hpos.ne']
  linear_combination ht

noncomputable def U (d : ℝ) := Real.cosh (2*(Real.pi*Real.sqrt d))
noncomputable def V (d : ℝ) := Real.pi*Real.sinh (2*(Real.pi*Real.sqrt d))/Real.sqrt d
noncomputable def shift (r : ℝ) := Real.cos (2*(Real.pi*r))

theorem reflected_value {r d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hd : 0 < d) :
    total r d + total (1-r) d = V d/(U d-shift r) := by
  rw [reflection hr hr' hd]
  have hy : 0 < Real.pi*Real.sqrt d := mul_pos Real.pi_pos (Real.sqrt_pos.mpr hd)
  have he : (Real.pi:ℂ)*⟨r,Real.sqrt d⟩ = ⟨Real.pi*r,Real.pi*Real.sqrt d⟩ := by
    apply Complex.ext <;> simp
  unfold bilateral V U shift
  rw [he,Complex.mul_im];simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  rw [←mul_neg, cot_imaginary _ _ hy]
  ring

theorem recover_parameters {K : Type*} [Field K] {u v c e : K}
    (hv : v ≠ 0) (hc : u-c ≠ 0) (he : u-e ≠ 0) (hd : c ≠ e) :
    let A := v/(u-c)
    let B := v/(u-e)
    A ≠ B ∧ u = (A*c-B*e)/(A-B) ∧ v=A*(u-c) := by
  dsimp
  have h : v/(u-c) ≠ v/(u-e) := by
    intro eqv
    have heq := (div_eq_div_iff hc he).mp eqv
    apply hd
    have := mul_left_cancel₀ hv heq
    linear_combination this
  refine ⟨h,(eq_div_iff (sub_ne_zero.mpr h)).mpr ?_,?_⟩
  · field_simp;ring
  · field_simp
end QuadraticReciprocals
#print axioms QuadraticReciprocals.reflected_value
#print axioms QuadraticReciprocals.recover_parameters
