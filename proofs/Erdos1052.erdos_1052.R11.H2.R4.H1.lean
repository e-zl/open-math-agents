import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R4

/-!
# Mod-5 prime-count cap and 2-adic exponent congruence (`Erdos1052.erdos_1052.R11.H2.R4.H1`)

For a unitary perfect number `n` divisible by `5`, `5 ∣ 2 ^ a + 1 ↔ a % 4 = 2`, and each odd
prime `p ∉ {2, 5}` with `p ^ v_p(n) % 5 = 4` (as well as `2 ^ a` when `a % 4 = 2`) contributes
at least `1` to the `5`-adic valuation balance, bounding their total count by `n.factorization 5`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H1 := by
  intro n hn h5n hbal
  have h5p : Nat.Prime 5 := by decide
  have hn_ne : n ≠ 0 := hn.2.ne'
  have hfac5 : 1 ≤ n.factorization 5 := Nat.Prime.factorization_pos_of_dvd h5p hn_ne h5n
  let a := padicValNat 2 n
  have ha_mod5 : 5 ∣ 2 ^ a + 1 ↔ a % 4 = 2 := by
    have ht : (2 : ℕ) ^ a = 16 ^ (a / 4) * 2 ^ (a % 4) := by
      have h4 : 4 * (a / 4) + a % 4 = a := Nat.div_add_mod a 4
      conv_lhs => rw [← h4, pow_add, pow_mul]
      rfl
    have h16 : 16 ^ (a / 4) % 5 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    have h2a : (2 : ℕ) ^ a % 5 = 2 ^ (a % 4) % 5 := by
      rw [ht, Nat.mul_mod, h16, one_mul, Nat.mod_mod]
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h2a]
    have hlt : a % 4 < 4 := Nat.mod_lt a (by decide)
    interval_cases a % 4 <;> norm_num
  refine ⟨hfac5, ha_mod5.symm, ?_⟩
  let S := (n.primeFactors.erase 2).erase 5
  let F := S.filter (fun p => p ^ n.factorization p % 5 = 4)
  have hF_le : F.card ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 5 := by
    calc
      F.card = ∑ _p ∈ F, 1 := by simp
      _ ≤ ∑ p ∈ F, (1 + p ^ n.factorization p).factorization 5 := by
        apply Finset.sum_le_sum
        intro p hp
        have hmod : p ^ n.factorization p % 5 = 4 := (Finset.mem_filter.mp hp).2
        have hdvd : 5 ∣ 1 + p ^ n.factorization p := by
          rw [Nat.dvd_iff_mod_eq_zero]
          omega
        exact Nat.Prime.factorization_pos_of_dvd h5p (by positivity) hdvd
      _ ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 5 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have ha_le : (if a % 4 = 2 then 1 else 0) ≤ (1 + 2 ^ a).factorization 5 := by
    split_ifs with ha2
    · have hdvd : 5 ∣ 1 + 2 ^ a := by
        rw [add_comm]
        exact ha_mod5.mpr ha2
      exact Nat.Prime.factorization_pos_of_dvd h5p (by positivity) hdvd
    · exact Nat.zero_le _
  change F.card + (if a % 4 = 2 then 1 else 0) ≤ n.factorization 5
  change n.factorization 5 = (1 + 2 ^ a).factorization 5 +
    ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 5 at hbal
  omega
