import Mathlib
/-! Divergence over primes in a reduced class forces occasional counts larger than any fixed multiple of a square root. -/
namespace GoldbachRows
open Finset ArithmeticFunction ArithmeticFunction.vonMangoldt

lemma log_ratio_bound {x y C : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hC : 0 < C) (hxy : x^2 ≤ C*y) :
    Real.log y / y ≤ (4*C^(3/4:ℝ)) / x^(3/2:ℝ) := by
  have hyq : 0 < y^(3/4:ℝ) := Real.rpow_pos_of_pos hy _
  have hxq : 0 < x^(3/2:ℝ) := Real.rpow_pos_of_pos hx _
  have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ x^2) hxy (by norm_num : (0:ℝ) ≤ 3/4)
  rw [Real.mul_rpow hC.le hy.le,← Real.rpow_natCast x 2,← Real.rpow_mul hx.le] at h
  norm_num at h
  have hlog := Real.log_le_rpow_div hy.le (by norm_num : (0:ℝ)<1/4)
  have hy1 : y^(1/4:ℝ)*y^(3/4:ℝ) = y := by rw [← Real.rpow_add hy]; norm_num
  have h₁ : Real.log y / y ≤ 4 / y^(3/4:ℝ) := by
    apply (div_le_div_iff₀ hy hyq).mpr
    have hm := mul_le_mul_of_nonneg_right hlog hyq.le
    calc Real.log y * y^(3/4:ℝ) ≤ (y^(1/4:ℝ)/(1/4))*y^(3/4:ℝ) := hm
         _ = 4*(y^(1/4:ℝ)*y^(3/4:ℝ)) := by ring
         _ = 4*y := by rw [hy1]
  apply h₁.trans
  apply (div_le_div_iff₀ hyq hxq).mpr
  linarith

def oddClassBelow {q : ℕ} (a : ZMod q) (N : ℕ) : Finset ℕ :=
  ((range N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q)=a)).erase 2

theorem many_primes_in_class {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (K : ℕ) :
    ∃ N, (2*N+1)*2*K < (oddClassBelow a N).card*(oddClassBelow a N).card := by
  classical
  by_contra! small
  let P := fun p : ℕ => p.Prime ∧ (p : ZMod q)=a
  have hP : (Set.ofPred P).Infinite := Nat.infinite_setOfPred_prime_and_eq_mod ha
  let p := Nat.nth P
  let C : ℕ := 24*(K+1)
  have hC : 0 < C := by dsimp [C]; omega
  have sq (i : ℕ) (hi : 2 ≤ i) : i^2 ≤ C*p i := by
    let N := p i
    let s := (range N).filter P
    let b := (s.erase 2).card
    have hc : s.card = i := by
      rw [←Nat.count_nth_of_infinite hP i, Nat.count_eq_card_filter_range]
    have hib : i ≤ 2*b := by
      by_cases hm : 2 ∈ s
      · dsimp [b]; rw [card_erase_of_mem hm,hc]; omega
      · dsimp [b]; rw [erase_eq_of_notMem hm,hc]; omega
    have hp2 : 2 ≤ N := (Nat.nth_mem_of_infinite hP i).1.two_le
    have hb : b*b ≤ (2*N+1)*2*K := small N
    have hbn := Nat.mul_le_mul hib hib
    have he := Nat.mul_le_mul_right (2*K) (show 2*N+1 ≤ 3*N by omega)
    dsimp [C]; change i^2 ≤ 24*(K+1)*N
    nlinarith
  let f := fun n : ℕ => (if n.Prime then residueClass a n else 0) / n
  apply not_summable_residueClass_prime_div ha
  apply (Nat.nth_injective hP).summable_iff (f:=f) (by
    intro x hx
    rw [Nat.range_nth_of_infinite hP] at hx
    by_contra h
    exact hx ((support_residueClass_prime_div a) ▸ (show x ∈ Function.support f from h))) |>.mp
  change Summable (fun i => f (p i))
  rw [←summable_nat_add_iff 2]
  have hsum := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).mul_left (4*(C:ℝ)^(3/4:ℝ))
  have hsum' := (summable_nat_add_iff 2).mpr hsum
  apply hsum'.of_nonneg_of_le
  · intro i
    dsimp [f]; split_ifs
    · exact div_nonneg (residueClass_nonneg ..) (Nat.cast_nonneg _)
    · simp
  · intro i
    have pp := Nat.nth_mem_of_infinite hP (i+2)
    have hp : (p (i+2)).Prime := pp.1
    have he : (p (i+2) : ZMod q) = a := pp.2
    have hφ : residueClass a (p (i+2)) = Real.log (p (i+2) : ℝ) := by
      simp [residueClass,he,vonMangoldt_apply_prime hp]
    dsimp [f]; rw [if_pos hp,hφ]
    have h := log_ratio_bound (x:=(i+2:ℕ)) (y:=p (i+2)) (C:=C) (by positivity)
      (by exact_mod_cast hp.pos) (by exact_mod_cast hC) (by exact_mod_cast sq (i+2) (by omega))
    simpa [div_eq_mul_inv, mul_assoc] using h
end GoldbachRows
#print axioms GoldbachRows.many_primes_in_class
