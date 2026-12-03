import Mathlib
namespace TotientProgressions

def represented (n : ℕ) : Prop :=
  ∃ k, 0 < k ∧ k < n ∧ ∃ m : ℕ, k.totient + (n-k).totient = m*(m+1)

def poly (a b x : ℕ) := a*x+b*x^2

lemma fixed_support (p a : ℕ) (hp : p.Prime) (ha : p ∣ a) (t : ℕ) :
    (p^t*a).totient = p^t*a.totient := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ',mul_assoc,Nat.totient_mul_of_prime_of_dvd hp (ha.trans (dvd_mul_left a _)),ih,mul_assoc]

lemma represented_poly {q a b m : ℕ} (hq : q.Prime) (ha : q ∣ a) (hb : q ∣ b)
    (ha' : 0 < a) (hb' : 0 < b) (h₁ : a.totient = m) (h₂ : b.totient = m^2) (t : ℕ) :
    represented (poly a b (q^t)) := by
  have hx : 0 < q^t := pow_pos hq.pos _
  have hpos : 0 < b*(q^t)^2 := by positivity
  refine ⟨a*q^t,by positivity,by unfold poly; omega,q^t*m,?_⟩
  unfold poly
  rw [Nat.add_sub_cancel_left, mul_comm a, mul_comm b, ← pow_mul,
    fixed_support q a hq ha, fixed_support q b hq hb,h₁,h₂,pow_mul]
  ring

lemma lift_choice {M v r e : ℕ} (h : v ≡ r [MOD M]) (he : Odd e) :
    v ≡ r [MOD 2*M] ∨ (v+M*e) ≡ r [MOD 2*M] := by
  obtain ⟨s,hs⟩ := h.dvd
  obtain ⟨c,hc⟩ := he
  rcases Int.even_or_odd s with ⟨k,hk⟩|⟨k,hk⟩
  · left; apply Nat.modEq_of_dvd; refine ⟨k,?_⟩
    push_cast; rw [hs,hk]; ring
  · right; apply Nat.modEq_of_dvd; refine ⟨k-(c:ℤ),?_⟩
    rw [hk] at hs
    rw [hc]; push_cast
    linear_combination hs

lemma shift_power {q : ℕ} (h : ∃ u, Odd u ∧ q^2 = 1+8*u) (j : ℕ) :
    ∃ u, Odd u ∧ q^(2*2^j) = 1+(8*2^j)*u := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨u+2*(2*2^j*u^2),hu.add_even (even_two_mul _),?_⟩
    rw [pow_succ,← mul_assoc,pow_mul,he]
    ring

lemma lift {a b q r t₀ : ℕ} (ha : Odd a) (hq : Odd q)
    (hs : ∃ u, Odd u ∧ q^2 = 1+8*u) (h₀ : poly a b (q^t₀) ≡ r [MOD 8]) (j : ℕ) :
    ∃ t ≥ t₀, poly a b (q^t) ≡ r [MOD 8*2^j] := by
  induction j with
  | zero => exact ⟨t₀,le_rfl,by simpa using h₀⟩
  | succ j ih =>
    obtain ⟨t,ht,hr⟩ := ih
    obtain ⟨u,hu,he⟩ := shift_power hs j
    let M := 8*2^j
    let x := q^t
    let e := x*u*(a+b*x*(2+M*u))
    have heven : Even (2+M*u) := even_two.add (show Even (8*2^j*u) from (by decide : Even 8).mul_right _ |>.mul_right _)
    have heodd : Odd e := ((show Odd (q^t) from hq.pow).mul hu).mul (ha.add_even (heven.mul_left _))
    have ident : poly a b (q^(t+2*2^j)) = poly a b x + M*e := by
      rw [pow_add,he]; dsimp [poly,M,e,x]; ring
    have choose := lift_choice hr heodd
    rcases choose with hc | hc
    · exact ⟨t,ht,by convert hc using 1 <;> ring⟩
    · exact ⟨t+2*2^j,by omega,by rw [ident]; convert hc using 1 <;> ring⟩

structure Seed where
  a : ℕ
  b : ℕ
  q : ℕ
  m : ℕ
  t : ℕ
  u : ℕ

def seedFor (r : Fin 8) : Seed :=
  ![⟨9,63,3,6,0,0⟩,⟨5,40,5,4,1,1⟩,⟨9,57,3,6,0,0⟩,⟨9,114,3,6,0,0⟩,
    ⟨9,57,3,6,1,0⟩,⟨3,12,3,2,1,0⟩,⟨13,273,13,12,0,10⟩,⟨3,12,3,2,0,0⟩] r

lemma seed_specs : ∀ r : Fin 8, let s := seedFor r
    s.q.Prime ∧ Odd s.q ∧ Odd s.a ∧ s.q ∣ s.a ∧ s.q ∣ s.b ∧ 0 < s.a ∧ 0 < s.b ∧
    s.a.totient = s.m ∧ s.b.totient = s.m^2 ∧ s.q^2=1+8*(2*s.u+1) ∧
    poly s.a s.b (s.q^s.t) ≡ r.val [MOD 8] := by decide +kernel

lemma poly_congr {a b x y M : ℕ} (h : x ≡ y [MOD M]) :
    poly a b x ≡ poly a b y [MOD M] := (h.mul_left a).add ((h.pow 2).mul_left b)

theorem every_dyadic_class (h r B : ℕ) :
    ∃ n, B < n ∧ n ≡ r [MOD 2^h] ∧ represented n := by
  let j : Fin 8 := ⟨r%8,Nat.mod_lt _ (by decide)⟩
  let s := seedFor j
  obtain ⟨hprime,hq,ha,da,db,pa,pb,h₁,h₂,hbase,hs⟩ := seed_specs j
  change poly s.a s.b (s.q^s.t) ≡ r%8 [MOD 8] at hs
  have hr := hs.trans (Nat.mod_modEq r 8)
  have hg : s.q^2 ≡ 1 [MOD 8] := by
    change (seedFor j).q^2 ≡ 1 [MOD 8]
    rw [hbase,add_comm]; exact Nat.ModEq.modulus_mul_add
  have hstart : s.q^(s.t+2*B) ≡ s.q^s.t [MOD 8] := by
    rw [pow_add,pow_mul]
    simpa only [one_pow,mul_one] using (hg.pow B).mul_left (s.q^s.t)
  obtain ⟨t,ht,hm⟩ := lift ha hq ⟨_,⟨s.u,rfl⟩,hbase⟩ ((poly_congr hstart).trans hr) h
  refine ⟨poly s.a s.b (s.q^t),?_,hm.of_dvd (dvd_mul_left _ _),
    represented_poly hprime da db pa pb h₁ h₂ t⟩
  calc B ≤ t := by omega
       _ < s.q^t := Nat.lt_pow_self hprime.one_lt
       _ ≤ s.a*s.q^t := Nat.le_mul_of_pos_left _ pa
       _ ≤ _ := Nat.le_add_right _ _
end TotientProgressions

#print axioms TotientProgressions.every_dyadic_class
