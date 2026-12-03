import Dyadic
namespace TotientProgressions

lemma binomial_two_terms (z k : ℕ) :
    ∃ d, (1+z)^k = 1+k*z+z^2*d := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨k+d+z*d,by rw [pow_succ,hd]; ring⟩

lemma unit_congr {x y P : ℕ} (h : x ≡ y [MOD P]) (hy : y.Coprime P) : x.Coprime P := by
  change x.gcd P = 1
  rw [Nat.gcd_comm,Nat.gcd_rec,show x%P=y%P from h,← Nat.gcd_rec,Nat.gcd_comm]; exact hy

lemma digit {v r D P s : ℕ} (hp : 0 < P) (hc : s.Coprime P) (h : v ≡ r [MOD D]) :
    ∃ k : ℕ, (v+D*(k*s)) ≡ r [MOD D*P] := by
  let _ : NeZero P := ⟨hp.ne'⟩
  obtain ⟨w,hw⟩ := h.dvd
  let z : ZMod P := (w : ZMod P) * (s : ZMod P)⁻¹
  have hz : ((z.val*s : ℕ) : ZMod P) = (w : ZMod P) := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val]
    dsimp [z]; rw [mul_assoc,mul_comm _ (s : ZMod P),ZMod.coe_mul_inv_eq_one _ hc,mul_one]
  obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((z.val*s : ℕ):ℤ) w P).mp (by simpa using hz)
  refine ⟨z.val,Nat.modEq_of_dvd ⟨j,?_⟩⟩
  push_cast at hj ⊢
  linear_combination hw + (D : ℤ) * hj

lemma binomial_three_terms (z k : ℕ) :
    ∃ d, (1+z)^k = 1+k*z+k.choose 2*z^2+z^3*d := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨k.choose 2+d+z*d,?_⟩
    rw [pow_succ,hd,Nat.choose_succ_succ,Nat.choose_one_right]; ring

lemma jump {P C q L : ℕ} (h : ∃ u, u.Coprime P ∧ q^L=1+(2*P*C)*u) (j : ℕ) :
    ∃ u, u.Coprime P ∧ q^(L*P^j)=1+(2*P*C*P^j)*u := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    obtain ⟨u,hu,hh⟩ := ih
    obtain ⟨d,hd⟩ := binomial_three_terms ((2*P*C*P^j)*u) P
    let v := (P-1)*C*P^j*u^2 + 4*C^2*(P^j)^2*u^3*d
    refine ⟨u+P*v,(Nat.coprime_add_mul_left_left ..).mpr hu,?_⟩
    have hc : P.choose 2 * 2 = P*(P-1) := by simpa using Nat.choose_succ_right_eq P 1
    rw [pow_succ,← mul_assoc,pow_mul,hh,hd]
    dsimp [v]
    linear_combination (2*P^2*C^2*(P^j)^2*u^2) * hc

lemma perturbed {a b x D P u k : ℕ} (hD : P ∣ D) :
    poly a b (x*(1+D*u)^k) ≡ poly a b x+D*(k*(x*u*(a+2*b*x))) [MOD D*P] := by
  obtain ⟨d,hd⟩ := binomial_two_terms (D*u) k
  let v := k*u+D*u^2*d
  have he : (1+D*u)^k = 1+D*v := by rw [hd]; dsimp [v]; ring
  rw [he]
  obtain ⟨c,hc⟩ := hD
  have ident : poly a b (x*(1+D*v)) =
      D*P*(c*(u^2*d*x*(a+2*b*x)+b*x^2*v^2)) +
      (poly a b x+D*(k*(x*u*(a+2*b*x)))) := by dsimp [poly,v]; rw [hc]; ring
  rw [ident]
  exact Nat.ModEq.modulus_mul_add

lemma lift_radix {a b q t₀ L P C r : ℕ} (hp : 0 < P) (hq : q.Coprime P)
    (hl : ∃ u, u.Coprime P ∧ q^L = 1+(2*P*C)*u)
    (hd : (a+2*b*(q^t₀)).Coprime P)
    (h₀ : poly a b (q^t₀) ≡ r [MOD 2*P*C]) (j : ℕ) :
    ∃ t ≥ t₀, poly a b (q^t) ≡ r [MOD 2*P*C*P^j] ∧ q^t ≡ q^t₀ [MOD P] := by
  induction j with
  | zero => exact ⟨t₀,le_rfl,by simpa using h₀,Nat.ModEq.rfl⟩
  | succ j ih =>
    obtain ⟨t,ht,hr,hx⟩ := ih
    obtain ⟨u,hu,he⟩ := jump hl j
    let D := 2*P*C*P^j
    have hPD : P ∣ D := ⟨2*C*P^j,by dsimp [D]; ring⟩
    have hc : (a+2*b*(q^t)).Coprime P := unit_congr ((hx.mul_left (2*b)).add_left a) hd
    obtain ⟨k,hk⟩ := digit hp (((hq.pow_left t).mul_left hu).mul_left hc) hr
    have hstep := (perturbed (a:=a) (b:=b) (x:=q^t) (u:=u) (k:=k) hPD).trans hk
    have hperiod : q^(L*P^j) ≡ 1 [MOD P] := by
      rw [he,add_comm]
      exact (show D*u+1 ≡ 1 [MOD D] from Nat.ModEq.modulus_mul_add).of_dvd hPD
    refine ⟨t+(L*P^j)*k,by omega,?_,?_⟩
    · rw [pow_add q t, pow_mul q (L*P^j) k,he,pow_succ P j,← mul_assoc]
      exact hstep
    · rw [pow_add q t,pow_mul q (L*P^j) k]
      apply Nat.ModEq.trans _ hx
      simpa only [one_pow,mul_one] using (hperiod.pow k).mul_left (q^t)
end TotientProgressions
