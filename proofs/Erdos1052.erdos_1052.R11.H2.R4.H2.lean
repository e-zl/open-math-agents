import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R4

/-!
# Mod-10 prime-power classification and exponent rigidity for `5 ∤ n` (`Erdos1052.erdos_1052.R11.H2.R4.H2`)

When `5 ∤ n` and no odd prime power `p ^ e ∥ n` satisfies `p ^ e ≡ 4 (mod 5)`, every odd prime
power `p ^ e` must be congruent to `1, 3, 7 (mod 10)`, ruling out `e ≡ 2 (mod 4)` for `p % 5 ∈ {2, 3}`
and forcing `Even e` for `p % 5 = 4`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H2 := by
  intro n _ h5n hne4 p hp_mem
  obtain ⟨hp2, hp_pf⟩ := Finset.mem_erase.mp hp_mem
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_pf
  have hp5 : p ≠ 5 := by
    rintro rfl
    exact h5n hp_dvd
  let e := n.factorization p
  have hpe_ne4 : p ^ e % 5 ≠ 4 := hne4 p hp_pf hp2
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp_prime.odd_of_ne_two hp2)
  have hpe_odd : p ^ e % 2 = 1 := by
    rw [Nat.pow_mod, hp_odd]
    simp
  have h5p : Nat.Prime 5 := by decide
  have hp_n5 : p % 5 ≠ 0 := by
    intro hmod
    have hd5 : 5 ∣ p := Nat.dvd_of_mod_eq_zero hmod
    exact hp5 ((Nat.prime_dvd_prime_iff_eq h5p hp_prime).mp hd5).symm
  have hpe_n5 : p ^ e % 5 ≠ 0 := by
    intro hmod
    have hd5 : 5 ∣ p := h5p.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hmod)
    exact hp_n5 (Nat.mod_eq_zero_of_dvd hd5)
  refine ⟨by change p ^ e % 10 = 1 ∨ p ^ e % 10 = 3 ∨ p ^ e % 10 = 7; omega, ?_, ?_⟩
  · intro h23 he2
    apply hpe_ne4
    obtain ⟨q, hq⟩ : ∃ q, e = 4 * q + 2 :=
      ⟨e / 4, by have := Nat.div_add_mod e 4; omega⟩
    rw [show p ^ e = (p ^ 4) ^ q * p ^ 2 by rw [hq, pow_add, pow_mul]]
    rw [Nat.mul_mod, Nat.pow_mod (p ^ 4), Nat.pow_mod p 4, Nat.pow_mod p 2]
    rcases h23 with h | h <;> rw [h] <;> norm_num
  · intro h4
    by_contra he_neven
    apply hpe_ne4
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he_neven
    rw [show p ^ e = (p ^ 2) ^ k * p by dsimp only [e]; rw [hk, pow_add, pow_one, pow_mul]]
    rw [Nat.mul_mod, Nat.pow_mod (p ^ 2), Nat.pow_mod p 2, h4]
    norm_num
