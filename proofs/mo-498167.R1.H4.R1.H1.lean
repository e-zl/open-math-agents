import OMAReductions.R_mo_498167_R1_H4_R1
import Mathlib
noncomputable section
namespace QuadraticReciprocals
def term (r d : ℝ) (n : ℕ) := (((n:ℝ)+r)^2+d)⁻¹
def total (r d : ℝ) := ∑' n : ℕ, term r d n
def bilateral (r d : ℝ) := -((Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*⟨r,Real.sqrt d⟩)).im / Real.sqrt d

set_option maxHeartbeats 1200000 in
lemma summable_term {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) : Summable (term r d) := by
  apply (summable_nat_add_iff (f:=term r d) 1).mp
  have hp : Summable (fun n : ℕ => ((n:ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
  have H := (summable_nat_add_iff (f:=fun n : ℕ => ((n:ℝ)^2)⁻¹) 1).mpr hp
  refine Summable.of_nonneg_of_le (g:=fun n => term r d (n+1)) ?_ ?_ H
  · intro n; unfold term; positivity
  · intro n; unfold term; push_cast
    apply inv_anti₀ (by positivity)
    calc ((n:ℝ)+1)^2 ≤ ((n:ℝ)+1+r)^2 := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hr) 2
         _ ≤ _ := le_add_of_nonneg_right hd.le

lemma imag_inv (x y : ℝ) (hy : y ≠ 0) :
    (-y⁻¹)*(1/(⟨x,y⟩:ℂ)).im = (x^2+y^2)⁻¹ := by
  rw [one_div,Complex.inv_im,Complex.normSq_apply]
  change -y⁻¹*(-y/(x*x+y*y))=_
  rw [← sq x,← sq y]
  field_simp

lemma imag_one {r y : ℝ} (hy : 0 < y) (n : ℕ) :
    (-y⁻¹)*(cotTerm ⟨r,y⟩ n).im = term (1-r) (y^2) n + term r (y^2) (n+1) := by
  rw [cotTerm,Complex.add_im,mul_add]
  have H (x : ℝ) : (⟨r,y⟩:ℂ) - (x:ℂ) = ⟨r-x,y⟩ := by apply Complex.ext <;> simp
  have K (x : ℝ) : (⟨r,y⟩:ℂ) + (x:ℂ) = ⟨r+x,y⟩ := by apply Complex.ext <;> simp
  rw [show (n:ℂ)+1=(((n:ℝ)+1):ℝ) by push_cast; rfl,H,K,imag_inv _ _ hy.ne',imag_inv _ _ hy.ne']
  unfold term
  push_cast
  ring_nf

theorem reflection {r d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hd : 0 < d) :
    total r d + total (1-r) d = bilateral r d := by
  let y := Real.sqrt d
  let z : ℂ := ⟨r,y⟩
  have hy : 0 < y := Real.sqrt_pos.mpr hd
  have hyd : y^2=d := Real.sq_sqrt hd.le
  have hz : z ∈ Complex.integerComplement := UpperHalfPlane.coe_mem_integerComplement ⟨z,hy⟩
  have hc : HasSum (cotTerm z) ((Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*z) - 1/z) := by
    rw [cot_series_rep' hz]; exact (summable_cotTerm hz).hasSum
  have hh := (Complex.hasSum_im hc).mul_left (-y⁻¹)
  have hs : HasSum (fun n => term (1-r) d n + term r d (n+1))
      ((-y⁻¹)*(((Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*z)-1/z).im)) :=
    hh.congr_fun (fun n => by simpa [z,hyd] using (imag_one (r:=r) hy n).symm)
  have h1 := (summable_term hr hd).hasSum
  have h2 := (summable_term (sub_nonneg.mpr hr') hd).hasSum
  have htail : HasSum (fun n => term r d (n+1)) (total r d-term r d 0) := by
    simpa [total] using (hasSum_nat_add_iff' 1).mpr h1
  have eql := (h2.add htail).unique hs
  change total (1-r) d + (total r d-term r d 0) = _ at eql
  rw [Complex.sub_im,mul_sub] at eql
  have hz0 : (-y⁻¹)*(1/z).im = term r d 0 := by simpa [term,z,hyd] using imag_inv r y hy.ne'
  rw [hz0] at eql
  change total r d + total (1-r) d = -_ / y
  rw [div_eq_mul_inv]
  linarith
def delta (r d : ℝ) (n : ℕ) :=
  ((1-2*r)*(2*(n:ℝ)+1))/((((n:ℝ)+r)^2+d)*(((n:ℝ)+(1-r))^2+d))

lemma term_diff (r d : ℝ) (hd : 0 < d) (n : ℕ) :
    term r d n - term (1-r) d n = delta r d n := by
  unfold term delta
  have h : 0 < ((n:ℝ)+r)^2+d := by positivity
  have h' : 0 < ((n:ℝ)+(1-r))^2+d := by positivity
  field_simp [h.ne',h'.ne']
  ring

theorem difference {r d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hd : 0 < d) :
    total r d - total (1-r) d = ∑' n : ℕ, delta r d n := by
  unfold total
  rw [← Summable.tsum_sub (summable_term hr hd) (summable_term (sub_nonneg.mpr hr') hd)]
  exact tsum_congr (term_diff _ _ hd)

end QuadraticReciprocals

theorem OMA.solution : OMA.R_mo_498167_R1_H4_R1.H1 :=
  fun _ _ hr hr₁ hd => ⟨QuadraticReciprocals.reflection hr hr₁ hd, QuadraticReciprocals.difference hr hr₁ hd⟩
