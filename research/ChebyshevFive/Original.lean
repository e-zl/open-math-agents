import LocalFive
import FieldTrace

namespace ChebyshevFive

/-- The congruence tested in MSE 2615963. -/
def Pass (n : ℕ) : Prop :=
  Int.ModEq (n : ℤ)
    (∑ k ∈ Finset.range n, (Polynomial.Chebyshev.C ℤ ((n : ℤ)-1)).eval (k : ℤ)) (-1)

private lemma factor_local {n x C : ℕ} (hn : 1<n) (hodd : Odd n) (test : Pass n)
    (hx : x.Prime) (fac : n=x*C) : ∃ e : ℤ, Local x C e := by
  have mem : x ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hx, ⟨C,fac⟩,by omega⟩
  have quot : n / x = C := by rw [fac, Nat.mul_div_cancel_left _ hx.pos]
  have cn : ((n-1:ℕ):ℤ)=(x:ℤ)*C-1 := by rw [Nat.cast_sub (by omega),fac,Nat.cast_mul,Nat.cast_one]
  have xp := hx.one_lt
  have cm : ((x-1:ℕ):ℤ)=(x:ℤ)-1 := by omega
  have plus : (x:ℤ)+1 ∣ (x:ℤ)*C-1 ↔ x+1 ∣ n-1 := by
    rw [←cn, ←Nat.cast_one (R := ℤ), ←Nat.cast_add, Int.natCast_dvd_natCast]
  have minus : (x:ℤ)-1 ∣ (x:ℤ)*C-1 ↔ x-1 ∣ n-1 := by
    rw [←cn, ←cm, Int.natCast_dvd_natCast]
  rcases OMA.R_mse_2615963_R3.signed_giuga_at_prime OMA.solution hn hodd test mem with h|h
  · rw [quot] at h
    exact ⟨1,Or.inl rfl,minus.mpr h.1,fun v => h.2.1 (plus.mp v),Int.modEq_iff_dvd.mp h.2.2.symm⟩
  · rw [quot] at h
    refine ⟨-1,Or.inr rfl,?_,?_,Int.modEq_iff_dvd.mp h.2.2.symm⟩
    · simpa using plus.mpr h.1
    · simpa [sub_eq_add_neg] using fun v => h.2.1 (minus.mp v)

/-- The prime-field evaluation gives a consistent local sign at each of
the five distinct factors of any passing product. -/
theorem signs_of_pass {p s t u v : ℕ}
    (hp : p.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime) (hv : v.Prime) (hmin : 5≤p)
    (hps : p<s) (hst : s<t) (htu : t<u) (huv : u<v) (test : Pass (p*s*t*u*v)) :
    ∃ a b c d e : ℤ, Local p ((s:ℤ)*t*u*v) a ∧ Local s ((p:ℤ)*t*u*v) b ∧
      Local t ((p:ℤ)*s*u*v) c ∧ Local u ((p:ℤ)*s*t*v) d ∧ Local v ((p:ℤ)*s*t*u) e := by
  let n := p*s*t*u*v
  have nn : 1<n := by
    dsimp [n]
    exact Nat.one_lt_mul_iff.mpr ⟨by positivity [hp.pos, hs.pos, ht.pos, hu.pos], hv.pos, Or.inr hv.one_lt⟩
  have odd : Odd n := ((((hp.odd_of_ne_two (by omega)).mul (hs.odd_of_ne_two (by omega))).mul
    (ht.odd_of_ne_two (by omega))).mul (hu.odd_of_ne_two (by omega))).mul (hv.odd_of_ne_two (by omega))
  obtain ⟨a,ha⟩ := factor_local nn odd test hp (C := s*t*u*v) (by dsimp [n]; ring)
  obtain ⟨b,hb⟩ := factor_local nn odd test hs (C := p*t*u*v) (by dsimp [n]; ring)
  obtain ⟨c,hc⟩ := factor_local nn odd test ht (C := p*s*u*v) (by dsimp [n]; ring)
  obtain ⟨d,hd⟩ := factor_local nn odd test hu (C := p*s*t*v) (by dsimp [n]; ring)
  obtain ⟨e,he⟩ := factor_local nn odd test hv (C := p*s*t*u) (by dsimp [n]; ring)
  push_cast at ha hb hc hd he
  exact ⟨a,b,c,d,e,ha,hb,hc,hd,he⟩

theorem no_five {p s t u v : ℕ} (checked : checkFive p)
    (hp : p.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime) (hv : v.Prime) (hmin : 5≤p)
    (hps : p<s) (hst : s<t) (htu : t<u) (huv : u<v) : ¬ Pass (p*s*t*u*v) := by
  intro test
  obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he⟩ := signs_of_pass hp hs ht hu hv hmin hps hst htu huv test
  exact no_local_five checked hp hs ht hu hv hmin hps hst htu huv ha hb hc hd he

end ChebyshevFive
