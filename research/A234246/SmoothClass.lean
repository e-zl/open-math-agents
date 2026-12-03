import Smooth210
/-! Passing from powers of 210 to all moduli with prime divisors in {2,3,5,7}. -/
namespace TotientProgressions.Smooth210
theorem every_smooth_class (a b c d r B : ℕ) :
    ∃ n, B < n ∧ n ≡ r [MOD 2^a*3^b*5^c*7^d] ∧ represented n := by
  obtain ⟨n,hB,h,hr⟩ := every_class (a+b+c+d) r B
  refine ⟨n,hB,h.of_dvd ?_,hr⟩
  simp only [pow_add]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (pow_dvd_pow_of_dvd (by decide : 2 ∣ 210) a)
    (pow_dvd_pow_of_dvd (by decide : 3 ∣ 210) b))
    (pow_dvd_pow_of_dvd (by decide : 5 ∣ 210) c))
    (pow_dvd_pow_of_dvd (by decide : 7 ∣ 210) d)
end TotientProgressions.Smooth210
#print axioms TotientProgressions.Smooth210.every_smooth_class
