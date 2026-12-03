import Radix
namespace TotientProgressions

def factors : List ℕ → ℕ × ℕ × Bool
  | [] => (1,1,true)
  | p::xs =>
    let (n,z,b) := factors xs
    (p*n, (if p ∣ n then p else p-1)*z, b && decide p.Prime)

lemma factor_sound (xs : List ℕ) (h : (factors xs).2.2 = true) :
    (factors xs).1.totient = (factors xs).2.1 := by
  induction xs with
  | nil => simp [factors]
  | cons p xs ih =>
    generalize he : factors xs = v at *
    rcases v with ⟨n,z,b⟩
    simp only [factors,he,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    by_cases hd : p ∣ n
    · rw [if_pos hd,Nat.totient_mul_of_prime_of_dvd h.2 hd,ih h.1]
    · rw [if_neg hd,Nat.totient_mul_of_prime_of_not_dvd h.2 hd,ih h.1]

structure Ray where
  a : ℕ
  b : ℕ
  q : ℕ
  m : ℕ
  L : ℕ
  fa : List ℕ
  fb : List ℕ
deriving Inhabited

def rayOK (P C : ℕ) (s : Ray) : Bool :=
  let M := 2*P*C
  let u := (s.q^s.L-1)/M
  factors s.fa == (s.a,s.m,true) && factors s.fb == (s.b,s.m^2,true) &&
    decide (s.q.Prime ∧ s.q.Coprime P ∧ s.q ∣ s.a ∧ s.q ∣ s.b ∧
      0<s.a ∧ 0<s.b ∧ 0<s.L ∧ u.Coprime P ∧ s.q^s.L=1+M*u)

theorem ray_lifts {P C r t₀ B j : ℕ} {s : Ray} (hp : 0 < P)
    (hok : rayOK P C s = true)
    (hh : (s.a+2*s.b*s.q^t₀).Coprime P)
    (hr : poly s.a s.b (s.q^t₀) ≡ r [MOD 2*P*C]) :
    ∃ n, B < n ∧ n ≡ r [MOD P^j] ∧ represented n := by
  simp only [rayOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hok
  obtain ⟨⟨hfa,hfb⟩,hq,hqp,da,db,pa,pb,hL,hu,hpow⟩ := hok
  have h₁ := factor_sound s.fa (by simp [hfa])
  have h₂ := factor_sound s.fb (by simp [hfb])
  simp only [hfa] at h₁; simp only [hfb] at h₂
  have hg : s.q^s.L ≡ 1 [MOD 2*P*C] := by rw [hpow,add_comm]; exact Nat.ModEq.modulus_mul_add
  have ht : s.q^(t₀+s.L*B) ≡ s.q^t₀ [MOD 2*P*C] := by
    rw [pow_add,pow_mul]; simpa using (hg.pow B).mul_left (s.q^t₀)
  have hdp : P ∣ 2*P*C := ⟨2*C,by ring⟩
  have hc := unit_congr (((ht.of_dvd hdp).mul_left (2*s.b)).add_left s.a) hh
  obtain ⟨t,hle,hm,_⟩ := lift_radix hp hqp ⟨_,hu,hpow⟩ hc ((poly_congr ht).trans hr) j
  refine ⟨_,?_,hm.of_dvd (dvd_mul_left _ _), represented_poly hq da db pa pb h₁ h₂ t⟩
  calc B ≤ s.L*B := Nat.le_mul_of_pos_left _ hL
       _ ≤ t := by omega
       _ < s.q^t := Nat.lt_pow_self hq.one_lt
       _ ≤ s.a*s.q^t := Nat.le_mul_of_pos_left _ pa
       _ ≤ _ := Nat.le_add_right _ _
end TotientProgressions
