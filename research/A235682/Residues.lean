import PrimeParameters

namespace A235682Research
open OMA.S_oeis_a235682

theorem totient_residues {n k m : ℕ} (hw : P n k m) :
    (2 < k → m.totient % 4 = 0) ∧ (k ≤ 2 → m.totient % 4 = 2) := by
  obtain ⟨_,hk,hm,hp,_⟩ := hw
  have hkp := Nat.totient_pos.mpr hk
  have hmp := Nat.totient_pos.mpr (show 0 < m by omega)
  obtain ⟨v,hv⟩ := Nat.totient_even hm
  have eq : p k m=k.totient+v+1 := by unfold p; omega
  obtain ⟨w,hw⟩ := hp.odd_of_ne_two (by omega)
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Nat.totient_even h
    omega
  · intro h
    have hu : k.totient=1 := Nat.totient_eq_one_iff.mpr (by omega)
    omega

theorem prime_sum {q : ℕ} (hp : q.Prime) (ht : (q*(q+1)-pr q).Prime) :
    (pr q-q+1)+(q*(q+1)-pr q) = q^2+1 := by
  have hn := Nat.add_two_le_nth_prime (q-1)
  change q-1+2 ≤ pr q at hn
  have := hp.two_le
  have pos := ht.pos
  have h1 : pr q-q+q=pr q := by omega
  have h2 : q*(q+1)-pr q+pr q=q*(q+1) := by omega
  nlinarith

-- For p distinct from 3, both derived primes must be 1 modulo 3
-- unless one of them is the exceptional prime 3.
theorem mod_three_filter {q : ℕ} (hp : q.Prime) (h3 : q ≠ 3)
    (hs : (pr q-q+1).Prime) (ht : (q*(q+1)-pr q).Prime) :
    pr q-q+1=3 ∨ q*(q+1)-pr q=3 ∨
      ((pr q-q+1)%3=1 ∧ (q*(q+1)-pr q)%3=1 ∧ pr q%3=q%3) := by
  have nz {p : ℕ} (h : p.Prime) (hne : p ≠ 3) : p%3 ≠ 0 := by
    intro hz
    exact hne ((h.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_of_mod_eq_zero hz))
  by_cases s3 : pr q-q+1=3
  · exact Or.inl s3
  by_cases t3 : q*(q+1)-pr q=3
  · exact Or.inr (Or.inl t3)
  have hrq := nz hp h3
  have hrs := nz hs s3
  have hrt := nz ht t3
  have sum := prime_sum hp ht
  have hsq : q^2%3=1 := by
    rw [pow_two,Nat.mul_mod]
    rcases (show q%3=1 ∨ q%3=2 by omega) with h | h <;> rw [h]
  have nh := Nat.add_two_le_nth_prime (q-1)
  change q-1+2 ≤ pr q at nh
  have := hp.two_le
  right; right
  omega

end A235682Research
