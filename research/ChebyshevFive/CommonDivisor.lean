import Original

namespace ChebyshevFive

private theorem product_square {m : ℤ} (l : List (ℤ×ℤ))
    (all : ∀ a∈l, m∣a.1^2-1) : m ∣ (P l)^2-1 := by
  induction l with
  | nil => simp [P]
  | cons a tail ih =>
    have h := all a (by simp)
    have rest := ih (fun b hb => all b (by simp [hb]))
    have sum := dvd_add (dvd_mul_of_dvd_left h ((P tail)^2)) rest
    change m ∣ (a.1*P tail)^2-1
    rw [show (a.1*P tail)^2-1=(a.1^2-1)*(P tail)^2+((P tail)^2-1) by ring]
    exact sum

private theorem sum_offsets {m n : ℤ} (l : List (ℤ×ℤ))
    (all : ∀ a∈l, (a.2=1 ∨ a.2= -1) ∧ (a.1-a.2)∣n-1 ∧ m∣a.1^2-1) :
    m∣(n-1)*(S l+(l.length:ℤ)*P l) := by
  induction l with
  | nil => simp [S,P]
  | cons a tail ih =>
    obtain ⟨sgn,⟨k,hk⟩,common⟩ := all a (by simp)
    have e2 : a.2^2=1 := by rcases sgn with h|h <;> rw [h] <;> norm_num
    have offset : m ∣ (n-1)*(a.1+a.2) := by
      rw [hk,show (a.1-a.2)*k*(a.1+a.2)=(a.1^2-1)*k by rw [←e2]; ring]
      exact dvd_mul_of_dvd_left common k
    have rest := ih (fun b hb => all b (by simp [hb]))
    have sum := dvd_add (dvd_mul_of_dvd_left offset (P tail)) (dvd_mul_of_dvd_right rest a.1)
    simp only [S,P,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [show (n-1)*(a.2*P tail+a.1*S tail+((tail.length:ℤ)+1)*(a.1*P tail))=
      (n-1)*(a.1+a.2)*P tail+a.1*((n-1)*(S tail+(tail.length:ℤ)*P tail)) by ring]
    exact sum

/-- Any common divisor of all factor squares minus one divides the length
minus one times the product minus one, whenever the signed cofactor sum is one. -/
theorem common_divisor {m : ℤ} (l : List (ℤ×ℤ)) (signed : S l=1)
    (all : ∀ a∈l, (a.2=1 ∨ a.2= -1) ∧ (a.1-a.2)∣P l-1 ∧ m∣a.1^2-1) :
    m ∣ ((l.length:ℤ)-1)*(P l-1) := by
  have sq := product_square l fun a h => (all a h).2.2
  have line := sum_offsets l all
  rw [signed] at line
  rw [show ((l.length:ℤ)-1)*(P l-1)=(l.length:ℤ)*((P l)^2-1)-(P l-1)*(1+(l.length:ℤ)*P l) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right sq (l.length:ℤ)) line

/-- For five prime factors, the odd part of their common square-offset
divisor must divide n-1. This statement also keeps its power-of-two constraint. -/
theorem five_common_divisor {p s t u v : ℕ} {m : ℤ} (hp : p.Prime) (hs : s.Prime)
    (ht : t.Prime) (hu : u.Prime) (hv : v.Prime) (hmin : 5≤p)
    (hps : p<s) (hst : s<t) (htu : t<u) (huv : u<v) (test : Pass (p*s*t*u*v))
    (cp : m∣(p:ℤ)^2-1) (cs : m∣(s:ℤ)^2-1) (ct : m∣(t:ℤ)^2-1)
    (cu : m∣(u:ℤ)^2-1) (cv : m∣(v:ℤ)^2-1) : m∣4*((p:ℤ)*s*t*u*v-1) := by
  obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he⟩ := signs_of_pass hp hs ht hu hv hmin hps hst htu huv test
  have exactSum := signed_exact hp hs ht hu hv hmin hps hst htu huv ha hb hc hd he
  let l : List (ℤ×ℤ) := [(p,a),(s,b),(t,c),(u,d),(v,e)]
  have normalized {x C f : ℤ} (loc : Local x C f) (fac : x*C=P l) (div : m∣x^2-1) :
      (f=1 ∨ f= -1) ∧ (x-f)∣P l-1 ∧ m∣x^2-1 :=
    ⟨loc.1,fac ▸ loc.2.1,div⟩
  have result := common_divisor (m:=m) l exactSum (by
    intro z hz
    simp only [l,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact normalized ha (by simp only [l,P,mul_one]; ring) cp
    · exact normalized hb (by simp only [l,P,mul_one]; ring) cs
    · exact normalized hc (by simp only [l,P,mul_one]; ring) ct
    · exact normalized hd (by simp only [l,P,mul_one]; ring) cu
    · exact normalized he (by simp only [l,P,mul_one]; ring) cv)
  have peq : P l=(p:ℤ)*s*t*u*v := by simp only [l,P,mul_one]; ring
  have len : (l.length:ℤ)=5 := rfl
  rw [peq,len] at result
  exact result

end ChebyshevFive
