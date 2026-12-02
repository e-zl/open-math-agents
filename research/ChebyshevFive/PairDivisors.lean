import Completion

namespace ChebyshevFive

/-- Both signed offsets in a completion divide a constant depending only on the
prefix product, its signed cofactor sum, and the product of the final signs. -/
theorem pair_divisors {N A u v d e : ℤ}
    (sum : A*u*v+N*(d*v+e*u)=1)
    (left : u-d ∣ N*u*v-1) (right : v-e ∣ N*u*v-1) :
    u-d ∣ A+d*e*N^2 ∧ v-e ∣ A+d*e*N^2 := by
  have identity : A+d*e*N^2 = -(A+N)*(N*u*v-1)+N^2*(v-e)*(u-d) := by
    linear_combination N * sum
  rw [identity]
  constructor
  · apply dvd_add
    · exact dvd_mul_of_dvd_right left _
    · exact dvd_mul_left _ _
  · apply dvd_add
    · exact dvd_mul_of_dvd_right right _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

end ChebyshevFive
