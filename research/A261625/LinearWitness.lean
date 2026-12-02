import OMAReductions.R_oeis_a261625_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.PrimesCongruentOne

namespace A261625Research

def value (p n : ℕ) := (p-1)*n+1
def witness (p n : ℕ) : Prop := p.Prime ∧ p ≤ n ∧ (value p n).Prime

-- A fixed prime works arbitrarily far along this progression if its
-- linear polynomial has no common divisor with the modulus.
theorem fixed_prime_progression {p a M : ℕ} (hp : p.Prime) (hM : 0 < M)
    (hcop : (value p a).Coprime M) (B : ℕ) :
    ∃ n > B, n ≡ a [MOD M] ∧ witness p n := by
  let d := p-1
  have htwo := hp.two_le
  have hd : 0<d := by dsimp [d]; omega
  have hcopD : (value p a).Coprime d := by
    change (d*a+1).Coprime d
    simp [Nat.coprime_mul_left_add_left]
  have hmod : 0 < d*M := Nat.mul_pos hd hM
  let b := value p a
  obtain ⟨q,hq,hprime,hcong⟩ := Nat.forall_exists_prime_gt_and_modEq
    (b+d*(B+p+1)) hmod.ne' (hcopD.mul_right hcop)
  have hbq : b ≤ q := by omega
  obtain ⟨t,ht⟩ := hcong.symm.dvd'
  have he : q=b+(d*M)*t := by omega
  let n := a+M*t
  have eq : value p n=q := by
    change d*(a+M*t)+1=q
    change q=d*a+1+(d*M)*t at he
    nlinarith
  have upper : B+p+1 < n := by
    by_contra! hs
    have hl := Nat.mul_le_mul_left d hs
    change d*n+1=q at eq
    have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
    omega
  exact ⟨n,by omega,(by dsimp [n]; simp),hp,by omega,eq ▸ hprime⟩

theorem small_prime_blocked {r n : ℕ} (hr : r.Prime) (hn : 1 < n) (h : n ≡ 1 [MOD r]) :
    ¬(value r n).Prime := by
  have hr2 := hr.two_le
  have hcon : value r n ≡ r [MOD r] := by
    have t := (h.mul_left (r-1)).add_right 1
    simpa only [value,Nat.mul_one,show r-1+1=r by omega] using t
  have dv : r ∣ value r n := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hcon)
  intro prime
  have eq := (prime.dvd_iff_eq (by omega : r ≠ 1)).mp dv
  have grow := Nat.mul_lt_mul_of_pos_left hn (show 0 < r-1 by omega)
  unfold value at eq
  omega

-- Every prime occurs infinitely often as the least prime witness.
-- Take n congruent to 1 modulo (p-1)!. This simultaneously excludes all
-- smaller primes and makes the fixed-p linear form a Dirichlet progression.
theorem every_prime_is_least {p : ℕ} (hp : p.Prime) (B : ℕ) :
    ∃ n > B, witness p n ∧ ∀ r < p, ¬ witness r n := by
  let M := (p-1).factorial
  have h2 := hp.two_le
  have hcop : (value p 1).Coprime M := by
    have e : value p 1=p := by unfold value; simp; omega
    rw [e]
    apply hp.coprime_iff_not_dvd.mpr
    intro dv
    have h := hp.dvd_factorial.mp dv
    omega
  obtain ⟨n,hn,con,wit⟩ := fixed_prime_progression hp (Nat.factorial_pos (p-1)) hcop (B+1)
  refine ⟨n,by omega,wit,?_⟩
  rintro r hr ⟨prime,_,works⟩
  have div : r ∣ M := Nat.dvd_factorial prime.pos (by omega)
  exact small_prime_blocked prime (by omega) (con.of_dvd div) works

end A261625Research
