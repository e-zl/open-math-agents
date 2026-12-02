import LinearWitness

namespace A261625Research

theorem value_congr {p x y M : ℕ} (h : x ≡ y [MOD M]) : value p x ≡ value p y [MOD M] :=
  (h.mul_left (p-1)).add_right 1

private theorem avoid_before {p a M : ℕ} (hp : p.Prime) (hM : 0 < M)
    (hc : (value p a).Coprime M) (K : ℕ) (hK : K ≤ p) :
    ∃ L > 0, ∃ b T, M ∣ L ∧ b ≡ a [MOD M] ∧ (value p b).Coprime L ∧
      ∀ n > T, n ≡ b [MOD L] → ∀ r < K, r.Prime → ¬(value r n).Prime := by
  induction K with
  | zero => exact ⟨M,hM,a,0,dvd_rfl,Nat.ModEq.refl _,hc,fun _ _ _ r hr => by omega⟩
  | succ K ih =>
    obtain ⟨L,hL,b,T,hML,hba,hpb,old⟩ := ih (by omega)
    by_cases small : K < 2
    · refine ⟨L,hL,b,T,hML,hba,hpb,?_⟩
      intro n hn cn r hr hrp
      have := hrp.two_le
      omega
    let d := K-1
    have hd : 0 < d := by dsimp [d]; omega
    obtain ⟨s,hs,hslarge,conOne⟩ := Nat.exists_prime_gt_modEq_one (L+p+1) hd.ne'
    let u := (s-1)/d
    have hdu : d*u=s-1 := Nat.mul_div_cancel' conOne.symm.dvd'
    have hupos : 0 < u := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz,Nat.mul_zero] at hdu
      have := hs.two_le
      omega
    have hu : u<s := by
      have h := Nat.div_le_self (s-1) d
      change (s-1)/d < s
      omega
    have hrval : value K u=s := by change d*u+1=s; omega
    have diff : value p u=s+(p-K)*u := by
      have hdif : p-1=d+(p-K) := by dsimp [d]; omega
      unfold value
      rw [hdif,Nat.add_mul,hdu]
      omega
    have hps : ¬s ∣ value p u := by
      rw [diff,Nat.dvd_add_self_left]
      intro dv
      rcases hs.dvd_mul.mp dv with dv | dv
      · have := Nat.le_of_dvd (show 0 < p-K by omega) dv
        omega
      · have := Nat.le_of_dvd hupos dv
        omega
    have cop : L.Coprime s := (hs.coprime_iff_not_dvd.mpr (fun dv => by
      have := Nat.le_of_dvd hL dv; omega)).symm
    let c := Nat.chineseRemainder cop b u
    have cL := c.property.1
    have cs := c.property.2
    have goodL : (value p c.val).Coprime L := by
      change Nat.gcd _ L = 1
      rw [(value_congr (p:=p) cL).gcd_eq]
      exact hpb
    have goodS : (value p c.val).Coprime s := by
      apply Nat.Coprime.symm
      apply hs.coprime_iff_not_dvd.mpr
      exact fun hv => hps (((value_congr (p:=p) cs).dvd_iff dvd_rfl).mp hv)
    refine ⟨L*s,Nat.mul_pos hL hs.pos,c.val,T+s,
      dvd_trans hML (dvd_mul_right L s),(cL.of_dvd hML).trans hba,goodL.mul_right goodS,?_⟩
    intro n hn cn r hr hrp
    rcases Nat.lt_or_eq_of_le (show r ≤ K by omega) with hlt | heq
    · exact old n (by omega) ((cn.of_dvd (dvd_mul_right L s)).trans cL) r hlt hrp
    · subst r
      have cu : n ≡ u [MOD s] := (cn.of_dvd (dvd_mul_left s L)).trans cs
      have cc := value_congr (p:=K) cu
      rw [hrval] at cc
      have dv : s ∣ value K n := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using cc)
      intro prime
      have eq := (prime.dvd_iff_eq hs.ne_one).mp dv
      have hg := Nat.mul_le_mul_right n (show 1 ≤ K-1 by omega)
      unfold value at eq
      omega

-- This characterizes exactly which primes can occur arbitrarily far out
-- as the least witness in any prescribed arithmetic progression.
theorem least_in_progression_iff {p a M : ℕ} (hp : p.Prime) (hM : 0 < M) :
    (∀ B, ∃ n > B, n ≡ a [MOD M] ∧ witness p n ∧ ∀ r < p, ¬witness r n) ↔
      (value p a).Coprime M := by
  constructor
  · intro existsN
    obtain ⟨n,hn,con,wit,_⟩ := existsN M
    have hsize := Nat.mul_le_mul_right n (show 1 ≤ p-1 by have := hp.two_le; omega)
    have hh : M < value p n := by unfold value; omega
    have cop : (value p n).Coprime M := wit.2.2.coprime_iff_not_dvd.mpr (fun dv => by
      have := Nat.le_of_dvd hM dv
      omega)
    change Nat.gcd _ M = 1
    rw [← (value_congr (p:=p) con).gcd_eq]
    exact cop
  · intro hc B
    obtain ⟨L,hL,b,T,div,ca,g,avoid⟩ := avoid_before hp hM hc p le_rfl
    obtain ⟨n,hn,con,wit⟩ := fixed_prime_progression hp hL g (B+T)
    exact ⟨n,by omega,(con.of_dvd div).trans ca,wit,fun r hr h =>
      avoid n (by omega) con r hr h.1 h.2.2⟩

end A261625Research
