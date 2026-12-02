import OMAReductions.R_oeis_a235682_R1

namespace A235682Research
open OMA.S_oeis_a235682

theorem totient_square_bounds (n : ℕ) :
    n ≤ 2*n.totient^2 ∧ (Odd n → n ≤ n.totient^2) := by
  induction n using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    obtain ⟨general,oddBound⟩ := ih
    by_cases two : p=2
    · subst p
      constructor
      · rcases Nat.even_or_odd a with h | h
        · rw [Nat.totient_two_mul_of_even h]
          nlinarith
        · rw [Nat.totient_two_mul_of_odd h]
          have := oddBound h
          omega
      · intro h
        obtain ⟨t,ht⟩ := h
        omega
    · have hp2 := hp.two_le
      have hsub : p-1+1=p := by omega
      have base : p ≤ (p-1)^2 := by nlinarith [Nat.mul_le_mul (show 2 ≤ p-1 by omega) (show 2 ≤ p-1 by omega), Nat.zero_le ((p-1-2)^2)]
      have mult := Nat.totient_super_multiplicative p a
      rw [Nat.totient_prime hp] at mult
      have hsq := Nat.mul_le_mul mult mult
      have hbase := Nat.mul_le_mul_right (a.totient^2) base
      have scale : p*a.totient^2 ≤ (p*a).totient^2 := by nlinarith
      constructor
      · have h := Nat.mul_le_mul_left p general
        nlinarith
      · intro hodd
        have hao : Odd a := (Nat.odd_mul.mp hodd).2
        exact le_trans (Nat.mul_le_mul_left p (oddBound hao)) scale

-- A witness for n forces the prime parameter to grow. The positive
-- summands give the sharper bound 2 + 8*(p-2)^2.
theorem witness_size {n k m : ℕ} (hw : P n k m) : n ≤ 2+8*(p k m-2)^2 := by
  obtain ⟨hs,hk,hm,_⟩ := hw
  have U := (totient_square_bounds k).1
  have V := (totient_square_bounds m).1
  have up := Nat.totient_pos.mpr hk
  have vp := Nat.totient_pos.mpr (show 0 < m by omega)
  obtain ⟨v,hv⟩ := Nat.totient_even hm
  have hp : p k m = k.totient + v + 1 := by unfold p; omega
  have vv : 0<v := by omega
  obtain ⟨u,hu⟩ : ∃ u, k.totient=u+1 := ⟨k.totient-1,by omega⟩
  have hskip : p k m-2=u+v := by omega
  rw [hskip]
  rw [hu] at U
  rw [hv] at V
  nlinarith [Nat.mul_le_mul_left u (show 1 ≤ v by omega)]

theorem positive_iff_witness (n : ℕ) : 0 < a n ↔ ∃ k m, P n k m := by
  have fin : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
    intro t ht
    have hsum : t.1+t.2=n := ht.1
    exact ⟨by change t.1 ≤ n; omega, by change t.2 ≤ n; omega⟩
  rw [a,Set.ncard_pos fin]
  constructor
  · rintro ⟨⟨k,m⟩,h⟩
    exact ⟨k,m,h⟩
  · rintro ⟨k,m,h⟩
    exact ⟨(k,m),h⟩

theorem tail_forces_unbounded_parameters (h : OMA.R_oeis_a235682_R1.H2) (B : ℕ) :
    ∃ q > B, q.Prime ∧ (pr q-q+1).Prime ∧ (q*(q+1)-pr q).Prime := by
  let n := 1001+8*B^2
  obtain ⟨k,m,hw⟩ := (positive_iff_witness n).mp (h n (by dsimp [n]; omega))
  have size := witness_size hw
  refine ⟨p k m, ?_,hw.2.2.2⟩
  by_contra! hle
  have bound := Nat.mul_le_mul (show p k m-2 ≤ B by omega) (show p k m-2 ≤ B by omega)
  dsimp [n] at size
  nlinarith

end A235682Research
