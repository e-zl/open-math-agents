import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-! The odd-binomial specialization suggested in the MathOverflow 146359 comments.
Aaron Meyerowitz predicted the degree-28 obstruction there. -/

namespace OddBinomials
open Finset PowerSeries

private def eps (b : Bool) : ℤ := if b then 1 else -1

/-- The first K odd binomials, with s i choosing the sign of x^(2i+1). -/
noncomputable def product (s : ℕ → Bool) (K : ℕ) : PowerSeries ℤ :=
  ∏ i ∈ range K, (1 + C (eps (s i)) * X^(2*i+1))

private abbrev Row := Vector ℤ 29
private def base : Row := Vector.ofFn fun i => if i.val=0 then 1 else 0
private def update (a : Row) (k : ℕ) (b : Bool) : Row := Vector.ofFn fun i =>
  a[i.val]'i.isLt + if 2*k+1 ≤ i.val then
    a[i.val-(2*k+1)]'(lt_of_le_of_lt (Nat.sub_le _ _) i.isLt) * eps b else 0
private def row (s : ℕ → Bool) : ℕ → Row
  | 0 => base
  | k+1 => update (row s k) k (s k)

private theorem row_correct (s : ℕ → Bool) (k : ℕ) (i : Fin 29) :
    (row s k)[i.val]'i.isLt = (product s k).coeff i.val := by
  induction k generalizing i with
  | zero => simp [row,base,product,coeff_one]
  | succ k ih =>
    unfold product
    rw [prod_range_succ, mul_add, mul_one, ← mul_assoc, map_add, coeff_mul_X_pow', coeff_mul_C]
    simp only [row, update, Vector.getElem_ofFn]
    rw [ih i]
    congr 1
    split
    · exact congrArg (· * eps (s k)) (ih ⟨i.val-(2*k+1),lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
    · rfl

private theorem stable (s : ℕ → Bool) {k K : ℕ} (hk : k ≤ K) (i : Fin 29) (hi : i.val < 2*k+1) :
    (row s K)[i.val]'i.isLt = (row s k)[i.val]'i.isLt := by
  induction K, hk using Nat.le_induction with
  | base => rfl
  | succ K h ih =>
    simp only [row,update,Vector.getElem_ofFn, if_neg (show ¬ 2*K+1 ≤ i.val by omega),add_zero]
    exact ih

private def acceptable (z : ℤ) : Bool := decide (-1 ≤ z ∧ z ≤ 1)
private def test (a : Row) (n : ℕ) : Bool :=
  decide (28 ≤ n) || acceptable (a.toArray[n]?.getD 0)

private def survivors : ℕ → List Row
  | 0 => [base]
  | k+1 => (survivors k).flatMap fun a =>
      ([false,true].map (update a k)).filter fun r => test r (2*k+1) && test r (2*k+2)

private theorem complete (s : ℕ → Bool)
    (hyp : ∀ n < 28, -1 ≤ (product s 14).coeff n ∧ (product s 14).coeff n ≤ 1) :
    ∀ k ≤ 14, row s k ∈ survivors k := by
  intro k
  induction k with
  | zero => simp [row,survivors]
  | succ k ih =>
    intro hk
    apply List.mem_flatMap.mpr
    refine ⟨row s k,ih (by omega),List.mem_filter.mpr ⟨List.mem_map.mpr ⟨s k,by cases s k <;> simp,rfl⟩,?_⟩⟩
    have htest (n : ℕ) (hn : n ≤ 2*k+2) : test (row s (k+1)) n = true := by
      by_cases cut : 28 ≤ n
      · simp [test,cut]
      have n29 : n < 29 := by omega
      let i : Fin 29 := ⟨n,n29⟩
      have he := (stable s hk i (by dsimp [i]; omega)).symm.trans (row_correct s 14 i)
      have hn' : n < (row s (k+1)).toArray.size := by simpa using n29
      simpa only [test,decide_eq_false cut,Bool.false_or,acceptable,decide_eq_true_eq,
        Array.getElem?_eq_getElem,hn',Option.getD_some,Vector.getElem_toArray] using he ▸ (hyp n (by omega))
    exact Bool.and_eq_true_iff.mpr ⟨htest _ (by omega),htest _ (by omega)⟩

-- Endpoint rows are proven a stage at a time, so checking visits surviving prefixes only.
-- The concrete certificate
private def stage1 : List Row := [⟨#[1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩,⟨#[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩]
set_option maxRecDepth 4096 in
private theorem pass1 : survivors 1 = stage1 := by
  rw [survivors]
  decide +kernel
private def stage2 : List Row := [⟨#[1,-1,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩,⟨#[1,-1,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩,⟨#[1,1,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩,⟨#[1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩]
set_option maxRecDepth 4096 in
private theorem pass2 : survivors 2 = stage2 := by
  rw [survivors,pass1]
  decide +kernel
private def stage3 : List Row := [⟨#[1,-1,0,-1,1,-1,1,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩,⟨#[1,-1,0,-1,1,1,-1,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩,⟨#[1,-1,0,1,-1,-1,1,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩,⟨#[1,-1,0,1,-1,1,-1,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩,⟨#[1,1,0,-1,-1,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩,⟨#[1,1,0,-1,-1,1,1,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩,⟨#[1,1,0,1,1,-1,-1,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩,⟨#[1,1,0,1,1,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩]
set_option maxRecDepth 4096 in
private theorem pass3 : survivors 3 = stage3 := by
  rw [survivors,pass2]
  decide +kernel
private def stage4 : List Row := [⟨#[1,-1,0,-1,1,-1,1,1,0,-1,-1,1,-1,1,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩,⟨#[1,-1,0,-1,1,1,-1,-1,0,1,1,-1,-1,1,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩,⟨#[1,-1,0,1,-1,-1,1,-1,0,1,-1,1,1,-1,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩,⟨#[1,-1,0,1,-1,1,-1,1,0,-1,1,-1,1,-1,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩,⟨#[1,1,0,-1,-1,-1,-1,-1,0,1,1,1,1,1,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩,⟨#[1,1,0,-1,-1,1,1,1,0,-1,-1,-1,1,1,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩,⟨#[1,1,0,1,1,-1,-1,1,0,-1,1,1,-1,-1,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩,⟨#[1,1,0,1,1,1,1,-1,0,1,-1,-1,-1,-1,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩]
set_option maxRecDepth 4096 in
private theorem pass4 : survivors 4 = stage4 := by
  rw [survivors,pass3]
  decide +kernel
private def stage5 : List Row := [⟨#[1,-1,0,1,-1,-1,1,-1,0,0,0,1,0,0,1,0,0,0,-1,1,-1,-1,1,0,-1,1,0,0,0],rfl⟩,⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,-1,2,-2,1,0,0,0,-1,1,-1,1,-1,0,1,-1,0,0,0],rfl⟩,⟨#[1,1,0,-1,-1,-1,-1,-1,0,0,0,1,2,2,1,0,0,0,-1,-1,-1,-1,-1,0,1,1,0,0,0],rfl⟩,⟨#[1,1,0,-1,-1,1,1,1,0,0,0,-1,0,0,1,0,0,0,-1,-1,-1,1,1,0,-1,-1,0,0,0],rfl⟩]
set_option maxRecDepth 4096 in
private theorem pass5 : survivors 5 = stage5 := by
  rw [survivors,pass4]
  decide +kernel
private def stage6 : List Row := [⟨#[1,-1,0,1,-1,-1,1,-1,0,0,0,0,1,0,0,1,1,-1,0,1,-1,-1,0,0,-1,0,0,0,0],rfl⟩,⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,0,1,-2,2,-1,1,-1,0,1,-1,1,-2,2,-1,0,0,0,0],rfl⟩,⟨#[1,1,0,-1,-1,-1,-1,-1,0,0,0,0,1,2,2,1,1,1,0,-1,-1,-1,-2,-2,-1,0,0,0,0],rfl⟩,⟨#[1,1,0,-1,-1,1,1,1,0,0,0,0,1,0,0,-1,1,1,0,-1,-1,1,0,0,-1,0,0,0,0],rfl⟩]
set_option maxRecDepth 4096 in
private theorem pass6 : survivors 6 = stage6 := by
  rw [survivors,pass5]
  decide +kernel
private def stage7 : List Row := [⟨#[1,-1,0,1,-1,-1,1,-1,0,0,0,0,1,-1,1,1,0,0,1,0,0,-1,0,0,-1,-1,0,0,-1],rfl⟩,⟨#[1,-1,0,1,-1,-1,1,-1,0,0,0,0,1,1,-1,1,2,-2,-1,2,-2,-1,0,0,-1,1,0,0,1],rfl⟩,⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,0,1,-1,1,-1,2,-2,1,0,0,1,-2,2,-1,1,-2,2,-1],rfl⟩,⟨#[1,1,0,-1,-1,-1,-1,-1,0,0,0,0,1,1,1,1,2,2,1,0,0,-1,-2,-2,-1,-1,-2,-2,-1],rfl⟩,⟨#[1,1,0,-1,-1,1,1,1,0,0,0,0,1,-1,-1,-1,2,2,-1,-2,-2,1,0,0,-1,-1,0,0,1],rfl⟩,⟨#[1,1,0,-1,-1,1,1,1,0,0,0,0,1,1,1,-1,0,0,1,0,0,1,0,0,-1,1,0,0,-1],rfl⟩]
set_option maxRecDepth 4096 in
private theorem pass7 : survivors 7 = stage7 := by
  rw [survivors,pass6]
  decide +kernel
private def stage8 : List Row := [⟨#[1,-1,0,1,-1,-1,1,-1,0,0,0,0,1,-1,1,0,1,0,0,1,1,-2,1,0,-1,-1,0,-1,0],rfl⟩,⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,0,1,-1,1,0,1,-2,2,-1,1,0,-1,2,-1,1,-2,3,-2],rfl⟩,⟨#[1,1,0,-1,-1,-1,-1,-1,0,0,0,0,1,1,1,0,1,2,2,1,1,0,-1,-2,-1,-1,-2,-3,-2],rfl⟩,⟨#[1,1,0,-1,-1,1,1,1,0,0,0,0,1,1,1,0,1,0,0,-1,1,2,1,0,-1,1,0,1,0],rfl⟩]
set_option maxRecDepth 4096 in
private theorem pass8 : survivors 8 = stage8 := by
  rw [survivors,pass7]
  decide +kernel
private def stage9 : List Row := [⟨#[1,-1,0,1,-1,-1,1,-1,0,0,0,0,1,-1,1,0,1,-1,1,1,0,-1,2,-1,0,-1,0,-1,0],rfl⟩,⟨#[1,-1,0,1,-1,-1,1,-1,0,0,0,0,1,-1,1,0,1,1,-1,1,2,-3,0,1,-2,-1,0,-1,0],rfl⟩,⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,0,1,-1,1,0,1,-1,1,-1,2,-1,0,1,0,1,-2,3,-2],rfl⟩,⟨#[1,1,0,-1,-1,-1,-1,-1,0,0,0,0,1,1,1,0,1,1,1,1,2,1,0,-1,0,-1,-2,-3,-2],rfl⟩,⟨#[1,1,0,-1,-1,1,1,1,0,0,0,0,1,1,1,0,1,-1,-1,-1,2,3,0,-1,-2,1,0,1,0],rfl⟩,⟨#[1,1,0,-1,-1,1,1,1,0,0,0,0,1,1,1,0,1,1,1,-1,0,1,2,1,0,1,0,1,0],rfl⟩]
set_option maxRecDepth 4096 in
private theorem pass9 : survivors 9 = stage9 := by
  rw [survivors,pass8]
  decide +kernel
private def stage10 : List Row := [⟨#[1,-1,0,1,-1,-1,1,-1,0,0,0,0,1,-1,1,0,1,-1,1,0,1,-1,1,0,1,-2,1,-1,0],rfl⟩,⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,0,1,-1,1,0,1,-1,1,0,1,-1,1,0,1,0,-1,3,-2],rfl⟩,⟨#[1,1,0,-1,-1,-1,-1,-1,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,0,1,0,-1,-3,-2],rfl⟩,⟨#[1,1,0,-1,-1,1,1,1,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,0,1,2,1,1,0],rfl⟩]
set_option maxRecDepth 4096 in
private theorem pass10 : survivors 10 = stage10 := by
  rw [survivors,pass9]
  decide +kernel
private def stage11 : List Row := [⟨#[1,-1,0,1,-1,-1,1,-1,0,0,0,0,1,-1,1,0,1,-1,1,0,1,0,0,0,2,-3,0,0,-1],rfl⟩,⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,0,1,-1,1,0,1,-1,1,0,1,0,0,0,2,-1,0,2,-1],rfl⟩,⟨#[1,1,0,-1,-1,-1,-1,-1,0,0,0,0,1,1,1,0,1,1,1,0,1,0,0,0,2,1,0,-2,-1],rfl⟩,⟨#[1,1,0,-1,-1,1,1,1,0,0,0,0,1,1,1,0,1,1,1,0,1,0,0,0,2,3,0,0,-1],rfl⟩]
set_option maxRecDepth 4096 in
private theorem pass11 : survivors 11 = stage11 := by
  rw [survivors,pass10]
  decide +kernel
private def stage12 : List Row := [⟨#[1,-1,0,1,-1,-1,1,-1,0,0,0,0,1,-1,1,0,1,-1,1,0,1,0,0,1,1,-3,1,-1,-2],rfl⟩,⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,0,1,-1,1,0,1,-1,1,0,1,0,0,1,1,-1,1,1,0],rfl⟩,⟨#[1,1,0,-1,-1,-1,-1,-1,0,0,0,0,1,1,1,0,1,1,1,0,1,0,0,-1,1,1,1,-1,0],rfl⟩,⟨#[1,1,0,-1,-1,1,1,1,0,0,0,0,1,1,1,0,1,1,1,0,1,0,0,-1,1,3,1,1,-2],rfl⟩]
set_option maxRecDepth 4096 in
private theorem pass12 : survivors 12 = stage12 := by
  rw [survivors,pass11]
  decide +kernel
private def stage13 : List Row := [⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,0,1,-1,1,0,1,-1,1,0,1,0,0,1,1,0,0,1,1],rfl⟩,⟨#[1,1,0,-1,-1,-1,-1,-1,0,0,0,0,1,1,1,0,1,1,1,0,1,0,0,-1,1,0,0,-1,1],rfl⟩]
set_option maxRecDepth 4096 in
private theorem pass13 : survivors 13 = stage13 := by
  rw [survivors,pass12]
  decide +kernel
private def stage14 : List Row := [⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,0,1,-1,1,0,1,-1,1,0,1,0,0,1,1,0,0,0,2],rfl⟩,⟨#[1,1,0,-1,-1,-1,-1,-1,0,0,0,0,1,1,1,0,1,1,1,0,1,0,0,-1,1,0,0,0,2],rfl⟩]
set_option maxRecDepth 4096 in
private theorem pass14 : survivors 14 = stage14 := by
  rw [survivors,pass13]
  decide +kernel

/-- If all earlier coefficients are bounded by one, the coefficient of degree 28 equals two. -/
theorem forced_degree_28 (s : ℕ → Bool)
    (h : ∀ n < 28, -1 ≤ (product s 14).coeff n ∧ (product s 14).coeff n ≤ 1) :
    (product s 14).coeff 28 = 2 := by
  have mem := complete s h 14 (by decide)
  rw [pass14] at mem
  have both : ∀ a ∈ stage14, a[28] = 2 := by
    intro a ha
    simp only [stage14,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> decide
  exact (row_correct s 14 ⟨28,by decide⟩).symm.trans (both _ mem)

private def witness (i : ℕ) : Bool := decide (i ≠ 0 ∧ i ≠ 13)

private def w1 : Row := ⟨#[1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩
private theorem wr1 : row witness 1 = w1 := by rw [row]; decide +kernel
private def w2 : Row := ⟨#[1,-1,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩
private theorem wr2 : row witness 2 = w2 := by rw [row,wr1]; decide +kernel
private def w3 : Row := ⟨#[1,-1,0,1,-1,1,-1,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩
private theorem wr3 : row witness 3 = w3 := by rw [row,wr2]; decide +kernel
private def w4 : Row := ⟨#[1,-1,0,1,-1,1,-1,1,0,-1,1,-1,1,-1,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩
private theorem wr4 : row witness 4 = w4 := by rw [row,wr3]; decide +kernel
private def w5 : Row := ⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,-1,2,-2,1,0,0,0,-1,1,-1,1,-1,0,1,-1,0,0,0],rfl⟩
private theorem wr5 : row witness 5 = w5 := by rw [row,wr4]; decide +kernel
private def w6 : Row := ⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,0,1,-2,2,-1,1,-1,0,1,-1,1,-2,2,-1,0,0,0,0],rfl⟩
private theorem wr6 : row witness 6 = w6 := by rw [row,wr5]; decide +kernel
private def w7 : Row := ⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,0,1,-1,1,-1,2,-2,1,0,0,1,-2,2,-1,1,-2,2,-1],rfl⟩
private theorem wr7 : row witness 7 = w7 := by rw [row,wr6]; decide +kernel
private def w8 : Row := ⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,0,1,-1,1,0,1,-2,2,-1,1,0,-1,2,-1,1,-2,3,-2],rfl⟩
private theorem wr8 : row witness 8 = w8 := by rw [row,wr7]; decide +kernel
private def w9 : Row := ⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,0,1,-1,1,0,1,-1,1,-1,2,-1,0,1,0,1,-2,3,-2],rfl⟩
private theorem wr9 : row witness 9 = w9 := by rw [row,wr8]; decide +kernel
private def w10 : Row := ⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,0,1,-1,1,0,1,-1,1,0,1,-1,1,0,1,0,-1,3,-2],rfl⟩
private theorem wr10 : row witness 10 = w10 := by rw [row,wr9]; decide +kernel
private def w11 : Row := ⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,0,1,-1,1,0,1,-1,1,0,1,0,0,0,2,-1,0,2,-1],rfl⟩
private theorem wr11 : row witness 11 = w11 := by rw [row,wr10]; decide +kernel
private def w12 : Row := ⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,0,1,-1,1,0,1,-1,1,0,1,0,0,1,1,-1,1,1,0],rfl⟩
private theorem wr12 : row witness 12 = w12 := by rw [row,wr11]; decide +kernel
private def w13 : Row := ⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,0,1,-1,1,0,1,-1,1,0,1,0,0,1,1,0,0,1,1],rfl⟩
private theorem wr13 : row witness 13 = w13 := by rw [row,wr12]; decide +kernel
private def w14 : Row := ⟨#[1,-1,0,1,-1,1,-1,1,0,0,0,0,1,-1,1,0,1,-1,1,0,1,0,0,1,1,0,0,0,2],rfl⟩
private theorem wr14 : row witness 14 = w14 := by rw [row,wr13]; decide +kernel

/-- The same bound can actually hold through degree 27. -/
theorem possible_through_27 : ∃ s : ℕ → Bool, ∀ n < 28,
    -1 ≤ (product s 14).coeff n ∧ (product s 14).coeff n ≤ 1 := by
  refine ⟨witness, fun n hn => ?_⟩
  let i : Fin 29 := ⟨n,by omega⟩
  rw [← show _ = (product witness 14).coeff n from row_correct witness 14 i]
  rw [wr14]
  exact (by decide +kernel : ∀ j : Fin 28, -1 ≤ w14[j.val]'(Nat.lt_succ_of_lt j.isLt) ∧
    w14[j.val]'(Nat.lt_succ_of_lt j.isLt) ≤ 1) ⟨n,hn⟩

end OddBinomials
