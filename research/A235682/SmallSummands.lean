import PrimeParameters

namespace A235682Research
open OMA.S_oeis_a235682

-- Give each offset a distinct prime divisor whose totient is a multiple of L.
-- The Chinese remainder theorem combines these conditions in one progression.
theorem consecutive_totients (L K : ℕ) (hL : 0 < L) :
    ∃ M > 0, ∃ b, ∀ n, n ≡ b [MOD M] → ∀ j < K, L ∣ (n-j).totient := by
  induction K with
  | zero => exact ⟨1,by decide,0,fun _ _ j hj => by omega⟩
  | succ K ih =>
    obtain ⟨M,hM,b,hb⟩ := ih
    obtain ⟨s,hs,hsM,hsL⟩ := Nat.exists_prime_gt_modEq_one M hL.ne'
    have cop : M.Coprime s := (hs.coprime_iff_not_dvd.mpr (fun dv => by
      have := Nat.le_of_dvd hM dv
      omega)).symm
    let c := Nat.chineseRemainder cop b K
    refine ⟨M*s,Nat.mul_pos hM hs.pos,c.val,?_⟩
    intro n hn j hj
    rcases Nat.lt_or_eq_of_le (show j ≤ K by omega) with h | he
    · exact hb n ((hn.of_dvd (dvd_mul_right M s)).trans c.property.1) j h
    · subst j
      have congr : n ≡ K [MOD s] := (hn.of_dvd (dvd_mul_left s M)).trans c.property.2
      have div := Nat.totient_dvd_of_dvd congr.symm.dvd'
      rw [Nat.totient_prime hs] at div
      exact dvd_trans hsL.symm.dvd' div

theorem excludes_of_divisibility {K n k m : ℕ}
    (multiples : ∀ j ≤ K, 2*(K+1).factorial ∣ (n-j).totient)
    (he : k+m=n) (hk : 0 < k) (hm : 2 < m) (hp : (p k m).Prime) : K < k ∧ K < m := by
  let f := (K+1).factorial
  have hkp := Nat.totient_pos.mpr hk
  have hmp := Nat.totient_pos.mpr (show 0 < m by omega)
  obtain ⟨v,hv⟩ := Nat.totient_even hm
  have pp : p k m=k.totient+v+1 := by unfold p; omega
  constructor
  · by_contra! hsmall
    have div := multiples k (by omega)
    have sub : n-k=m := by omega
    rw [sub] at div
    obtain ⟨z,hz⟩ := div
    have evenPart : v=f*z := by nlinarith
    have dF : k.totient+1 ∣ f := Nat.dvd_factorial (by omega) (by have := Nat.totient_le k; omega)
    have dV : k.totient+1 ∣ v := evenPart ▸ dvd_mul_of_dvd_left dF z
    have dP : k.totient+1 ∣ p k m := by
      rw [show p k m=(k.totient+1)+v by omega]
      exact dvd_add dvd_rfl dV
    have eq := (hp.dvd_iff_eq (show k.totient+1 ≠ 1 by omega)).mp dP
    omega
  · by_contra! hsmall
    have div := multiples m (by omega)
    have sub : n-m=k := by omega
    rw [sub] at div
    have dF : v+1 ∣ f := Nat.dvd_factorial (by omega) (by have := Nat.totient_le m; omega)
    have dK : v+1 ∣ k.totient := dvd_trans (dvd_mul_of_dvd_right dF 2) div
    have dP : v+1 ∣ p k m := by
      rw [show p k m=k.totient+(v+1) by omega]
      exact dvd_add dK dvd_rfl
    have eq := (hp.dvd_iff_eq (show v+1 ≠ 1 by omega)).mp dP
    omega

-- Even requiring primality of just the first parameter is enough to
-- rule out every split with one small summand along this progression.
theorem progression_excludes_small (K : ℕ) :
    ∃ M > 0, ∃ b, ∀ n, n ≡ b [MOD M] → ∀ k m, k+m=n → 0 < k → 2 < m →
      (p k m).Prime → K < k ∧ K < m := by
  let f := (K+1).factorial
  obtain ⟨M,hM,b,crt⟩ := consecutive_totients (2*f) (K+1) (by
    have := Nat.factorial_pos (K+1)
    dsimp [f]; omega)
  refine ⟨M,hM,b,?_⟩
  intro n hn k m he hk hm hp
  exact excludes_of_divisibility (fun j hj => crt n hn j (by omega)) he hk hm hp

theorem unbounded_inputs_require_large_summands (K B : ℕ) :
    ∃ n > B, ∀ k m, P n k m → K < k ∧ K < m := by
  obtain ⟨M,hM,b,hb⟩ := progression_excludes_small K
  let n := M*(B+1)+b
  have hn : n ≡ b [MOD M] := Nat.ModEq.modulus_mul_add
  have large : B<n := by dsimp [n]; nlinarith [Nat.mul_le_mul_right (B+1) (show 1 ≤ M by omega)]
  exact ⟨n,large,fun k m hw => hb n hn k m hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1⟩

-- Entire consecutive intervals can be forced. The starts of the intervals
-- themselves run through an infinite arithmetic progression.
theorem intervals_exclude_small (K W : ℕ) :
    ∃ M > 0, ∃ b, ∀ t i, i ≤ W → ∀ k m, P (b+M*t+i) k m → K < k ∧ K < m := by
  let D := 2*(K+1).factorial
  have hd : 0 < D := by dsimp [D]; have := Nat.factorial_pos (K+1); omega
  obtain ⟨M,hM,c,hc⟩ := consecutive_totients D (K+W+1) hd
  let b := M*(W+1)+c-W
  have top : b+W=M*(W+1)+c := by
    have h := Nat.mul_le_mul_right (W+1) (show 1 ≤ M by omega)
    dsimp [b]; omega
  refine ⟨M,hM,b,?_⟩
  intro t i hi k m hw
  apply excludes_of_divisibility _ hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1
  intro j hj
  have cong : b+M*t+W ≡ c [MOD M] := by
    have heq : b+M*t+W=M*(W+1+t)+c := by rw [Nat.mul_add]; omega
    rw [heq]
    exact Nat.ModEq.modulus_mul_add
  have h := hc _ cong (W-i+j) (by omega)
  simpa only [show b+M*t+W-(W-i+j)=b+M*t+i-j by omega] using h

end A235682Research
