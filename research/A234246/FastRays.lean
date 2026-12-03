import FastTable
import Rays
/-! Check repeated prime factors with a table of certified primes. -/
namespace TotientProgressions.Fast
def fastFactors : List ℕ → ℕ × ℕ × Bool
  | [] => (1,1,true)
  | p::xs =>
    let (n,z,b) := fastFactors xs
    (p*n, (if p ∣ n then p else p-1)*z, b && certified p)

lemma fastFactors_sound (xs : List ℕ) (h : (fastFactors xs).2.2 = true) :
    factors xs = fastFactors xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    generalize he : fastFactors xs = v at *
    rcases v with ⟨n,z,b⟩
    simp only [fastFactors,he,Bool.and_eq_true] at h
    have hp := certified_prime h.2
    simp [factors,fastFactors,ih h.1,he,h.2,hp]

def fastRayOK (P C : ℕ) (s : Ray) : Bool :=
  let M := 2*P*C
  let u := (s.q^s.L-1)/M
  fastFactors s.fa == (s.a,s.m,true) && fastFactors s.fb == (s.b,s.m^2,true) &&
    decide (certified s.q = true ∧ s.q.Coprime P ∧ s.q ∣ s.a ∧ s.q ∣ s.b ∧
      0<s.a ∧ 0<s.b ∧ 0<s.L ∧ u.Coprime P ∧ s.q^s.L=1+M*u)

lemma fastRay_sound {P C : ℕ} {s : Ray} (h : fastRayOK P C s = true) : rayOK P C s = true := by
  simp only [fastRayOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb⟩,hq,rest⟩ := h
  simp only [rayOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨(fastFactors_sound _ (by simp [ha])).trans ha,(fastFactors_sound _ (by simp [hb])).trans hb⟩,
    certified_prime hq,rest⟩
end TotientProgressions.Fast
