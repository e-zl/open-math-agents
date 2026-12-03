import TripleSharp
/-! Finite local products with an explicit uniform bound for the omitted tail. -/
namespace SunTriple
open Finset Filter

lemma product_bounds (f a : ℕ → ℝ) (pos : ∀ i, 0 < f i) (ha : ∀ i, 0 ≤ a i)
    (he : ∀ i, |f i-1| ≤ a i) (ht : ∀ k, ∑ i ∈ range k, a i < 1) (k : ℕ) :
    1-(∑ i ∈ range k, a i) ≤ ∏ i ∈ range k, f i ∧
      (∏ i ∈ range k, f i)*(1-∑ i ∈ range k, a i) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let s := ∑ i ∈ range k, a i
    let z := ∏ i ∈ range k, f i
    have hs : 0 ≤ s := sum_nonneg fun i _ => ha i
    have hz : 0 ≤ z := prod_nonneg fun i _ => (pos i).le
    have hsa : s + a k < 1 := by simpa only [s,sum_range_succ] using ht (k+1)
    have hf := abs_le.mp (he k)
    have hl : 1-a k ≤ f k := by linarith
    have hu : f k ≤ 1+a k := by linarith
    have hx := mul_le_mul ih.1 hl (by linarith) hz
    rw [sum_range_succ,prod_range_succ]
    change 1-(s+a k) ≤ z*f k ∧ z*f k*(1-(s+a k)) ≤ 1
    constructor
    · change (1-s)*(1-a k) ≤ z*f k at hx
      nlinarith [mul_nonneg hs (ha k)]
    · have hy := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ 1-(s+a k))
      have hy' : f k*(1-(s+a k)) ≤ 1-s := by nlinarith [mul_nonneg hs (ha k),sq_nonneg (a k)]
      calc z*f k*(1-(s+a k)) = z*(f k*(1-(s+a k))) := by ring
           _ ≤ z*(1-s) := mul_le_mul_of_nonneg_left hy' hz
           _ ≤ 1 := ih.2

noncomputable def decrement (X i : ℕ) : ℝ := 17/(X+i:ℕ)-17/(X+i+1:ℕ)
lemma decrement_sum (X k : ℕ) : ∑ i ∈ range k, decrement X i = 17/(X:ℝ)-17/(X+k:ℕ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih];dsimp [decrement];push_cast;ring

lemma decrement_error {X : ℕ} (hX : 256 ≤ X) (N i : ℕ) :
    |localFactor N (X+i+1)-1| ≤ decrement X i := by
  let v := X+i+1
  have hp : 256 ≤ v := by dsimp [v];omega
  have h : |localFactor N v-1| ≤ 17/(v:ℝ)^2 := by
    unfold localFactor;split
    · rename_i pr
      let _ : Fact v.Prime := ⟨pr⟩
      exact sharp_error hp _
    · simp;positivity
  apply h.trans
  let t : ℝ := (X+i:ℕ)
  have ht : 0 < t := by dsimp [t];exact_mod_cast (show 0<X+i by omega)
  have ht' : 0 < t+1 := by linarith
  change 17/((X+i+1:ℕ):ℝ)^2 ≤ 17/((X+i:ℕ):ℝ)-17/((X+i+1:ℕ):ℝ)
  rw [Nat.cast_add_one]
  change 17/(t+1)^2 ≤ 17/t-17/(t+1)
  calc 17/(t+1)^2 ≤ 17/(t*(t+1)) := div_le_div_of_nonneg_left (by norm_num) (mul_pos ht ht') (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith : t ≤ t+1) ht'.le)
       _ = 17/t-17/(t+1) := by field_simp [ht.ne',ht'.ne'];ring

noncomputable def finiteProduct (X N : ℕ) := ∏ p ∈ range (X+1), localFactor N p

theorem prefix_enclosure {X : ℕ} (hX : 256 ≤ X) (N : ℕ) :
    finiteProduct X N*(1-17/(X:ℝ)) ≤ ∏' p, localFactor N p ∧
      (∏' p, localFactor N p)*(1-17/(X:ℝ)) ≤ finiteProduct X N := by
  have hpos : (0:ℝ) < X := by exact_mod_cast (by omega : 0<X)
  have htail : 17/(X:ℝ) < 1 := (div_lt_one hpos).mpr (by exact_mod_cast (by omega : 17<X))
  have bound (k : ℕ) := product_bounds (fun i => localFactor N (X+i+1)) (decrement X)
    (fun _ => local_pos ..) (fun i => (abs_nonneg _).trans (decrement_error hX N i))
    (decrement_error hX N) (fun k => by rw [decrement_sum]; exact (sub_le_self _ (by positivity)).trans_lt htail) k
  have prefixnonneg : 0 ≤ finiteProduct X N := prod_nonneg fun p _ => (local_pos ..).le
  have hb (k : ℕ) (hk : X+1 ≤ k) :
      finiteProduct X N*(1-17/(X:ℝ)) ≤ ∏ p ∈ range k,localFactor N p ∧
      (∏ p ∈ range k,localFactor N p)*(1-17/(X:ℝ)) ≤ finiteProduct X N := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    have h := bound j
    rw [decrement_sum] at h
    have hz : 0 ≤ ∏ i ∈ range j, localFactor N (X+i+1) := prod_nonneg fun _ _ => (local_pos ..).le
    have hfrac : 0 ≤ 17/((X+j:ℕ):ℝ) := by positivity
    have hlow := mul_le_mul_of_nonneg_left (show 1-17/(X:ℝ) ≤ ∏ i ∈ range j, localFactor N (X+i+1) by linarith [h.1]) prefixnonneg
    have hup : (∏ i ∈ range j, localFactor N (X+i+1))*(1-17/(X:ℝ)) ≤ 1 := by
      nlinarith [h.2,mul_nonneg hz hfrac]
    rw [prod_range_add]
    simp_rw [show ∀ i, X+1+i=X+i+1 by omega]
    exact ⟨hlow,by simpa [finiteProduct,mul_assoc] using mul_le_mul_of_nonneg_left hup prefixnonneg⟩
  obtain ⟨_,_,hS⟩ := has_positive_product N
  have ht := hS.multipliable.hasProd.tendsto_prod_nat
  exact ⟨ge_of_tendsto ht (by filter_upwards [eventually_ge_atTop (X+1)] with k hk using (hb k hk).1),
    le_of_tendsto (ht.mul_const _) (by filter_upwards [eventually_ge_atTop (X+1)] with k hk using (hb k hk).2)⟩

theorem simultaneous_factors (X : ℕ) (res : ℕ → ℕ) :
    ∃ N : ℕ, ∀ p ≤ X, localFactor N p = localFactor (res p) p := by
  let s := (range (X+1)).filter Nat.Prime
  let r := Nat.chineseRemainderOfFinset res id s (fun p hp => (mem_filter.mp hp).2.ne_zero)
    (fun p hp q hq hn => (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hn)
  refine ⟨r.val,fun p hp => ?_⟩
  by_cases h : p.Prime
  · have hm : p ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
    have he : (r.val : ZMod p) = (res p : ZMod p) := (ZMod.natCast_eq_natCast_iff ..).mpr (r.property p hm)
    simp [localFactor,h,he]
  · simp [localFactor,h]
end SunTriple
#print axioms SunTriple.prefix_enclosure
#print axioms SunTriple.simultaneous_factors
