import TripleUniform
/-! A sharper tail bound for explicit numerical enclosures. -/
namespace SunTriple
theorem sharp_error {p : ℕ} [Fact p.Prime] (hp : 256 ≤ p) (n : ZMod p) :
    |factor n-1| ≤ 17/(p:ℝ)^2 := by
  let b : ℝ := (bad p).card
  let T := badTotal n
  let x : ℝ := p
  have hx : 256 ≤ x := by dsimp [x]; exact_mod_cast hp
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have h4 : b ≤ 4 := by dsimp [b]; exact_mod_cast bad_card p
  have ht : 0 ≤ T := (bad_bounds n).1
  have htb : T ≤ b^2 := (bad_bounds n).2
  have h := exact_count n
  change total n + T = x^2 - 3*x*b + 3*b^2 at h
  have hpos : 0 < x := by linarith
  have hd : 0 < x-b := by linarith
  have hb2 : b^2 ≤ 16 := by nlinarith [mul_nonneg (sub_nonneg.mpr h4) (show 0≤4+b by linarith)]
  have hb3 : b^3 ≤ 64 := by nlinarith [mul_le_mul_of_nonneg_right hb2 hb]
  have hnum : |b^3-x*T| ≤ 16*x := by
    rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_left (htb.trans hb2) hpos.le,mul_nonneg hpos.le ht,pow_nonneg hb 3]
  change |x*total n/(x-b)^3-1| ≤ 17/x^2
  have eq : x*total n/(x-b)^3-1=(b^3-x*T)/(x-b)^3 := by field_simp;linear_combination x*h
  rw [eq,abs_div,abs_of_pos (pow_pos hd 3)]
  apply (div_le_div_iff₀ (pow_pos hd 3) (pow_pos hpos 2)).mpr
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ 63*x/64) (by linarith : 63*x/64 ≤ x-b) 3
  nlinarith [mul_le_mul_of_nonneg_right hnum (sq_nonneg x),pow_nonneg hpos.le 3]
end SunTriple
#print axioms SunTriple.sharp_error
