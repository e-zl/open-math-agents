import Mathlib

/-! Arithmetic supporting the block sieve for decimal zero-free powers of two. -/
namespace ZeroFreePowers

lemma order_divides {d k : ℕ} (hd : 0 < d) (h : 2^k ≡ 1 [MOD 5^d]) :
    4 * 5^(d-1) ∣ k := by
  have mod5 := h.of_dvd (dvd_pow_self 5 hd.ne')
  have h4 : 4 ∣ k := by
    have id : 2^k = 16^(k/4)*2^(k%4) := by
      rw [show (16:ℕ) = 2^4 by decide, ← pow_mul, ← pow_add, Nat.div_add_mod]
    change 2^k % 5 = 1 at mod5
    have periodic : 16^(k/4) ≡ 1 [MOD 5] := by
      simpa only [one_pow] using Nat.ModEq.pow (k/4) (by decide : 16 ≡ 1 [MOD 5])
    rw [id, Nat.mul_mod, show 16^(k/4)%5 = 1 from periodic] at mod5
    have small := Nat.mod_lt k (by decide : 0 < 4)
    exact Nat.dvd_of_mod_eq_zero (by interval_cases k%4 <;> norm_num at *)
  obtain ⟨n,rfl⟩ := h4
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  apply Nat.mul_dvd_mul_left
  have hp : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨hp⟩
  have powpos : 1 < 16^n := one_lt_pow₀ (by decide) hn.ne'
  rw [pow_mul] at h
  have dvd16 : 5^d ∣ 16^n-1 := (Nat.modEq_iff_dvd' powpos.le).mp h.symm
  have val := padicValNat.pow_sub_pow (p := 5) (by decide : Odd 5)
    (by decide : 1 < 16) (by decide : 5 ∣ 16-1) (by decide : ¬ 5 ∣ 16) hn.ne'
  simp only [one_pow] at val
  have bound := (padicValNat_dvd_iff_le (show 16^n-1 ≠ 0 by omega)).mp dvd16
  have one : padicValNat 5 (16-1) = 1 := by decide +kernel
  exact (padicValNat_dvd_iff_le hn.ne').mpr (by omega)

theorem injective_on_period {d i j : ℕ} (hd : 0 < d)
    (hi : i < 4*5^(d-1)) (hj : j < 4*5^(d-1))
    (h : 2^i ≡ 2^j [MOD 5^d]) : i = j := by
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi h.symm (by omega)).symm
  have eq : 2^i*2^(j-i) ≡ 2^i*1 [MOD 5^d] := by
    simpa only [← pow_add, Nat.add_sub_of_le hle, Nat.mul_one] using h.symm
  have co : (5^d).Coprime (2^i) := ((by decide : Nat.Coprime 5 2).pow_left _).pow_right _
  have dvd := order_divides hd (Nat.ModEq.cancel_left_of_coprime co eq)
  by_contra! ne
  have bound := Nat.le_of_dvd (show 0 < j-i by omega) dvd
  omega

/-- Once the lower d places have been fixed, every admissible L-digit block
above them lies in the same residue class modulo 2^L. -/
theorem next_block_class {d L low u v : ℕ}
    (hu : 2^(d+L) ∣ low+10^d*u) (hv : 2^(d+L) ∣ low+10^d*v) :
    u ≡ v [MOD 2^L] := by
  have eq : low+10^d*u ≡ low+10^d*v [MOD 2^(d+L)] :=
    (Nat.modEq_zero_iff_dvd.mpr hu).trans (Nat.modEq_zero_iff_dvd.mpr hv).symm
  have fact := eq.add_left_cancel' low
  rw [show (10:ℕ)^d = 2^d * 5^d by rw [← mul_pow]; norm_num, pow_add,
    Nat.mul_assoc, Nat.mul_assoc] at fact
  have step := Nat.ModEq.mul_left_cancel' (by positivity : (2:ℕ)^d ≠ 0) fact
  exact Nat.ModEq.cancel_left_of_coprime (((by decide : Nat.Coprime 2 5).pow_left _).pow_right _) step

open Finset

/-- The first d digits, with leading zero padding allowed in the input. -/
def Good (d x : ℕ) : Prop := ∀ i < d, x / 10^i % 10 ≠ 0

instance (d x : ℕ) : Decidable (Good d x) := by unfold Good; infer_instance

def suffixes (d : ℕ) : Finset ℕ :=
  (range (10^d)).filter (fun x => 2^d ∣ x ∧ Good d x)

def blocks (L r : ℕ) : Finset ℕ :=
  (range (10^L)).filter (fun x => x % 2^L = r ∧ Good L x)

lemma low_digit {i d : ℕ} (x : ℕ) (hi : i < d) :
    x / 10^i % 10 = x % 10^d / 10^i % 10 := by
  have hd : 10^i*10 ∣ 10^d := by rw [← pow_succ]; exact Nat.pow_dvd_pow _ hi
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10^d),
    Nat.mod_mod_of_dvd x hd]

lemma truncate {d L x : ℕ} (hx : x ∈ suffixes (d+L)) : x%10^d ∈ suffixes d := by
  obtain ⟨_, hxdiv, good⟩ := mem_filter.mp hx
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_, ?_⟩
  · have hd : 2^d ∣ x := (Nat.pow_dvd_pow 2 (show d ≤ d+L by omega)).trans hxdiv
    have moddiv : (2:ℕ)^d ∣ 10^d := pow_dvd_pow_of_dvd (by decide) _
    exact (Nat.dvd_mod_iff moddiv).mpr hd
  · intro i hi
    rw [← low_digit x hi]
    exact good i (by omega)

lemma upper_good {d L x : ℕ} (hx : x ∈ suffixes (d+L)) :
    x/10^d < 10^L ∧ Good L (x/10^d) := by
  obtain ⟨h, _, good⟩ := mem_filter.mp hx
  constructor
  · apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    simpa only [pow_add, mul_comm] using (mem_range.mp h)
  · intro i hi
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    exact good (d+i) (by omega)

theorem extend_bound (d L M : ℕ) (cap : ∀ r < 2^L, (blocks L r).card ≤ M) :
    (suffixes (d+L)).card ≤ (suffixes d).card * M := by
  by_contra! beyond
  obtain ⟨low, _, crowded⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun x : ℕ => x%10^d) (fun _ hx => truncate hx) beyond
  let fiber := (suffixes (d+L)).filter (fun x => x%10^d = low)
  change M < fiber.card at crowded
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (show 0 < fiber.card by omega)
  let r := (x0/10^d) % 2^L
  have lift (x : ℕ) (hx : x ∈ fiber) : 2^(d+L) ∣ low+10^d*(x/10^d) := by
    obtain ⟨mem, same⟩ := mem_filter.mp hx
    rw [← same, Nat.mod_add_div]
    exact (mem_filter.mp mem).2.1
  have inject : fiber.card ≤ (blocks L r).card := by
    apply card_le_card_of_injOn (fun x : ℕ => x/10^d)
    · intro x hx
      obtain ⟨lt, gd⟩ := upper_good (mem_filter.mp hx).1
      have eq := next_block_class (lift x hx) (lift x0 hx0)
      exact mem_filter.mpr ⟨mem_range.mpr lt, eq, gd⟩
    · intro x hx y hy eq
      change x/10^d = y/10^d at eq
      have ax := (mem_filter.mp hx).2
      have ay := (mem_filter.mp hy).2
      calc
        x = x%10^d + 10^d*(x/10^d) := (Nat.mod_add_div _ _).symm
        _ = y%10^d + 10^d*(y/10^d) := by rw [ax, ay, eq]
        _ = y := Nat.mod_add_div _ _
  exact (not_lt_of_ge (inject.trans (cap r (Nat.mod_lt _ (by positivity))))) crowded

theorem suffix_bound (L M b : ℕ) (cap : ∀ r < 2^L, (blocks L r).card ≤ M) :
    (suffixes (b*L)).card ≤ M^b := by
  induction b with
  | zero => simp [suffixes, Good]
  | succ b ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (extend_bound (b*L) L M cap).trans (Nat.mul_le_mul_right M ih)

/- The decimal membership lemma is reused from the project reduction
   reductions/oeis-a298607.R1.lean, under the project Apache-2.0 license. -/
lemma digit_mem (i : ℕ) : ∀ x : ℕ, 10 ^ (i + 1) ≤ x → x / 10 ^ i % 10 = 0 → 0 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x hx h
    have hx0 : 0 < x := by simp at hx; omega
    rw [Nat.digits_def' (by norm_num) hx0]
    simp only [pow_zero, Nat.div_one] at h
    rw [h]; exact List.mem_cons_self
  | succ i ih =>
    intro x hx h
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    rw [Nat.digits_def' (by norm_num) hx0]
    apply List.mem_cons_of_mem
    apply ih (x / 10)
    · rw [Nat.le_div_iff_mul_le (by norm_num)]
      calc 10 ^ (i + 1) * 10 = 10 ^ (i + 1 + 1) := by ring
        _ ≤ x := hx
    · rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h

def exceptional (N : ℕ) : Finset ℕ := (range N).filter (fun k => 0 ∉ Nat.digits 10 (2^k))

/-- A uniform finite bound for every cutoff within one full exponent period. -/
theorem bound_by_suffixes (d N : ℕ) (hd : 0 < d) (period : N ≤ 4*5^(d-1)) :
    (exceptional N).card ≤ 4*d + (suffixes d).card := by
  let large := (exceptional N).filter (fun k => 4*d ≤ k)
  have cover : exceptional N ⊆ range (4*d) ∪ large := by
    intro k hk
    by_cases short : k < 4*d
    · exact mem_union_left _ (mem_range.mpr short)
    · exact mem_union_right _ (mem_filter.mpr ⟨hk, by omega⟩)
  have count : large.card ≤ (suffixes d).card := by
    apply card_le_card_of_injOn (fun k : ℕ => 2^k % 10^d)
    · intro k hk
      obtain ⟨mem, long⟩ := mem_filter.mp hk
      obtain ⟨_, nozero⟩ := mem_filter.mp mem
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_, ?_⟩
      · apply (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) d)).mpr
        exact Nat.pow_dvd_pow 2 (by omega)
      · intro i hi zero
        have bound : 10^(i+1) ≤ 2^k := calc
          10^(i+1) ≤ 10^d := Nat.pow_le_pow_right (by decide) hi
          _ ≤ 16^d := Nat.pow_le_pow_left (by decide) d
          _ = 2^(4*d) := (pow_mul (2:ℕ) 4 d).symm
          _ ≤ 2^k := Nat.pow_le_pow_right (by decide) long
        exact nozero (digit_mem i _ bound ((low_digit _ hi).trans zero))
    · intro i hi j hj eq
      have get (k : ℕ) (hk : k ∈ large) : k < N := mem_range.mp (mem_filter.mp (mem_filter.mp hk).1).1
      have congr : 2^i ≡ 2^j [MOD 10^d] := eq
      exact injective_on_period hd ((get i hi).trans_le period) ((get j hj).trans_le period)
        (congr.of_dvd (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) d))
  calc
    (exceptional N).card ≤ (range (4*d) ∪ large).card := card_le_card cover
    _ ≤ (range (4*d)).card + large.card := card_union_le _ _
    _ ≤ 4*d + (suffixes d).card := by rw [card_range]; exact Nat.add_le_add_left count _

theorem exponent_bound (L M b N : ℕ) (hd : 0 < b*L) (period : N ≤ 4*5^(b*L-1))
    (cap : ∀ r < 2^L, (blocks L r).card ≤ M) :
    (exceptional N).card ≤ 4*(b*L) + M^b :=
  (bound_by_suffixes (b*L) N hd period).trans (Nat.add_le_add_left (suffix_bound L M b cap) _)

/-- An entirely kernel-computed instance, with no external block table. -/
theorem two_digit_exponents (b N : ℕ) (hb : 0 < b) (hn : N ≤ 4*5^(b*2-1)) :
    (exceptional N).card ≤ 4*(b*2) + 23^b := by
  apply exponent_bound 2 23 b N (by omega) hn
  intro r hr
  change r < 4 at hr
  interval_cases r <;> decide +kernel

/-- Bound on the prefix contribution for one specified final digit. -/
def contribution (K : ℕ) (w : ℕ → ℕ) (state a : ℕ) : ℕ :=
  if a=0 then 0 else ∑ u ∈ range K, if (10*u+a)%(2*K) = state then w u else 0

/-- A finite table of positive weights can bound blocks of every length.
Only the two possible lifts of each class modulo 2^s need to be checked. -/
theorem weighted_blocks (s F D A : ℕ) (w : ℕ → ℕ)
    (base : ∀ r < 2^s, (blocks s r).card * F ≤ w (r % 2^s))
    (step : ∀ t < 2*2^s, (∑ a ∈ range 10, contribution (2^s) w t a)*D ≤ w (t%2^s)*A) :
    ∀ n r : ℕ, r < 2^(s+n) → (blocks (s+n) r).card * (F*D^n) ≤ w (r%2^s)*A^n := by
  intro n
  induction n with
  | zero => simpa using base
  | succ n ih =>
    intro r hr
    let j := s+n
    let K := 2^s
    let state := r % (2*K)
    let pool := blocks (j+1) r
    have card := Finset.card_eq_sum_card_fiberwise (s := pool) (t := range 10)
      (f := fun x : ℕ => x%10) (fun x _ => mem_range.mpr (Nat.mod_lt _ (by decide)))
    have term (a : ℕ) :
        (pool.filter (fun x => x%10=a)).card * (F*D^n) ≤ contribution K w state a * A^n := by
      let fiber := pool.filter (fun x => x%10=a)
      by_cases empty : fiber = ∅
      · change fiber.card * _ ≤ _
        simp [empty]
      obtain ⟨x0,h0⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      let u := (x0/10)%2^j
      have get (x : ℕ) (hx : x ∈ fiber) :
          x < 10^(j+1) ∧ x % 2^(j+1) = r ∧ Good (j+1) x ∧ x%10=a := by
        obtain ⟨mem,last⟩ := mem_filter.mp hx
        obtain ⟨size,residue,gd⟩ := mem_filter.mp mem
        exact ⟨mem_range.mp size,residue,gd,last⟩
      obtain ⟨_, res0, good0, last0⟩ := get x0 h0
      have div10 (x : ℕ) (hx : x%10=a) : 10*(x/10)+a=x := by rw [← hx, Nat.add_comm, Nat.mod_add_div]
      have map (x : ℕ) (hx : x ∈ fiber) : x/10 ∈ blocks j u := by
        obtain ⟨size,residue,gd,last⟩ := get x hx
        apply mem_filter.mpr
        refine ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using size)), ?_, ?_⟩
        · have eq : 10*(x/10)+a ≡ 10*(x0/10)+a [MOD 2^(j+1)] := by
            rw [div10 x last, div10 x0 last0]
            exact residue.trans res0.symm
          have e := eq.add_right_cancel' a
          rw [pow_succ', show (10:ℕ) = 2*5 by decide, Nat.mul_assoc, Nat.mul_assoc] at e
          exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 5).pow_left _)
            (Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ) ≠ 0) e)
        · intro i hi
          rw [Nat.div_div_eq_div_mul, ← pow_succ']
          exact gd _ (by omega)
      have size : fiber.card ≤ (blocks j u).card := by
        apply card_le_card_of_injOn (fun x : ℕ => x/10) map
        intro x hx y hy e
        change x/10=y/10 at e
        rw [← div10 x (get x hx).2.2.2, ← div10 y (get y hy).2.2.2, e]
      have hK : K ∣ 2^j := Nat.pow_dvd_pow _ (by dsimp [j]; omega)
      have low : u%K = (x0/10)%K := Nat.mod_mod_of_dvd _ hK
      have congr : 10*(u%K)+a ≡ x0 [MOD 2*K] := by
        rw [low]
        conv_rhs => rw [← div10 x0 last0]
        have z : (x0/10)%K ≡ x0/10 [MOD K] := Nat.mod_modEq _ _
        have z' := ((z.mul_left' 2).mul_left 5).add_right a
        simpa only [← Nat.mul_assoc, show 5*2=10 by decide] using z'
      have lowres : x0 % (2*K) = state := by
        have dv : 2*K ∣ 2^(j+1) := by rw [pow_succ']; exact Nat.mul_dvd_mul_left _ hK
        rw [← Nat.mod_mod_of_dvd x0 dv, res0]
      have nonzero : a ≠ 0 := by
        have m := good0 0 (by omega)
        simpa [last0] using m
      have below : w (u%K) ≤ contribution K w state a := by
        rw [contribution, if_neg nonzero]
        have mem : u%K ∈ range K := mem_range.mpr (Nat.mod_lt _ (by dsimp [K]; positivity))
        have z := Finset.single_le_sum (f := fun i : ℕ => if (10*i+a)%(2*K)=state then w i else 0)
          (fun i _ => Nat.zero_le _) mem
        simpa only [show (10*(u%K)+a)%(2*K)=state from congr.trans lowres, if_true] using z
      exact (Nat.mul_le_mul_right _ size).trans
        ((ih u (Nat.mod_lt _ (by positivity))).trans (Nat.mul_le_mul_right _ below))
    have sumle := Finset.sum_le_sum (s := range 10) (fun i _ => term i)
    simp only [← Finset.sum_mul, ← card] at sumle
    have eqstate : state%K=r%K := Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)
    have bound := step state (Nat.mod_lt _ (by dsimp [K]; positivity))
    change (∑ a ∈ range 10, contribution K w state a)*D ≤ w (state%K)*A at bound
    rw [eqstate] at bound
    change pool.card * (F*D^(n+1)) ≤ w (r%K)*A^(n+1)
    calc
      _ = (pool.card * (F*D^n))*D := by ring
      _ ≤ ((∑ a ∈ range 10, contribution K w state a)*A^n)*D := Nat.mul_le_mul_right _ sumle
      _ = ((∑ a ∈ range 10, contribution K w state a)*D)*A^n := by ring
      _ ≤ (w (r%K)*A)*A^n := Nat.mul_le_mul_right _ bound
      _ = _ := by ring

/-- A 32-class certificate, indexed by the residue modulo 32. -/
def weights : List ℕ :=
  [10005674, 12229076, 10000000, 12724435, 10000000, 12229076,
   10005674, 12864306, 10036749, 12260192, 10036785, 12754454,
   10030059, 12260372, 10030051, 12864278, 10005646, 12235731,
   10012324, 12729804, 10012324, 12235731, 10005646, 12864278,
   10030051, 12260372, 10030059, 12754454, 10036785, 12260192,
   10036749, 12864306]

def weight (i : ℕ) : ℕ := weights.getD i 0

lemma weight_range : ∀ r : Fin 32, 10000000 ≤ weight r.val ∧ weight r.val ≤ 12864306 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma weight_step : ∀ t : Fin 64,
    (∑ a ∈ range 10, contribution 32 weight t.val a) * 100000 ≤ weight (t.val%32) * 450016 := by
  decide +kernel

/-- At most one member of a class modulo 32 occurs per 32 consecutive
integers. The additional decimal constraint only decreases this bound. -/
private lemma five_places (r : ℕ) : (blocks 5 r).card ≤ 3125 := by
  have inj : (blocks 5 r).card ≤ (range 3125).card := by
    apply card_le_card_of_injOn (fun x : ℕ => x/32)
    · intro x hx
      have h := mem_range.mp (mem_filter.mp hx).1
      change x < 100000 at h
      apply mem_range.mpr
      change x/32 < 3125
      omega
    · intro x hx y hy e
      have xx := (mem_filter.mp hx).2.1
      have yy := (mem_filter.mp hy).2.1
      change x%32=r at xx
      change y%32=r at yy
      change x/32=y/32 at e
      omega
  simpa using inj

/-- The numerator and denominator here are exact natural numbers. -/
theorem weighted_exponents (n N : ℕ) (period : N ≤ 4*5^(5+n-1)) :
    (exceptional N).card ≤ 4*(5+n) + 3127*450016^n/100000^n := by
  have pre : ∀ r < 2^5, (blocks 5 r).card * 3200 ≤ weight (r%2^5) := by
    intro r hr
    rw [Nat.mod_eq_of_lt hr]
    exact (Nat.mul_le_mul_right 3200 (five_places r)).trans (weight_range ⟨r,hr⟩).1
  have bound := weighted_blocks 5 3200 100000 450016 weight pre
    (fun t ht => weight_step ⟨t,ht⟩) n 0 (by positivity)
  rw [Nat.zero_mod, show weight 0=10005674 by decide] at bound
  have equal : suffixes (5+n) = blocks (5+n) 0 := by
    ext x
    simp [suffixes, blocks, Nat.dvd_iff_mod_eq_zero]
  have cap : (suffixes (5+n)).card ≤ 3127*450016^n/100000^n := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [equal]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3200)
    calc
      _ = (blocks (5+n) 0).card * (3200*100000^n) := by ring
      _ ≤ 10005674*450016^n := bound
      _ ≤ 3200*(3127*450016^n) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
  exact (bound_by_suffixes (5+n) N (by omega) period).trans (Nat.add_le_add_left cap _)

private theorem linear_part (n : ℕ) :
    4*(5+n)*100000^n ≤ 20*450016^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      _ ≤ (4*(5+n)*100000^n)*450016 := by
        rw [pow_succ]
        have h : 4*(5+(n+1))*100000 ≤ 4*(5+n)*450016 := by omega
        calc
          _ = (4*(5+(n+1))*100000)*100000^n := by ring
          _ ≤ (4*(5+n)*450016)*100000^n := Nat.mul_le_mul_right _ h
          _ = _ := by ring
      _ ≤ (20*450016^n)*450016 := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

/-- The exponent comparison uses only exact integer arithmetic. -/
private theorem growth_ratio : (450016:ℕ)^6250 ≤ 100000^6250 * 5^5841 := by
  decide +kernel

set_option exponentiation.threshold 6500 in
/-- The exceptional exponent count is at most 10 times N^(5841/6250).
This integer formulation avoids any rounding convention for real powers. -/
theorem power_saving (N : ℕ) :
    (exceptional N).card^6250 ≤ 10^6250 * N^5841 := by
  by_cases short : N < 500
  · have size : (exceptional N).card ≤ N := (card_filter_le _ _).trans (by simp)
    calc
      _ ≤ N^6250 := Nat.pow_le_pow_left size _
      _ = N^409 * N^5841 := (pow_add N 409 5841)
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left short.le 409).trans (by decide +kernel))
  let n := Nat.log 5 (N/500)
  have positive : N/500 ≠ 0 := by omega
  have low : 5^n * 500 ≤ N := (Nat.le_div_iff_mul_le (by decide)).mp (Nat.pow_log_le_self 5 positive)
  have high : N < 5^(n+1)*500 := (Nat.div_lt_iff_lt_mul (by decide)).mp (Nat.lt_pow_succ_log_self (by decide) _)
  have period : N ≤ 4*5^(5+n-1) := by
    rw [show 5+n-1=n+4 by omega, pow_add]
    rw [pow_succ] at high
    omega
  have whole := Nat.mul_le_mul_right (100000^n) (weighted_exponents n N period)
  rw [Nat.add_mul] at whole
  have quot := Nat.div_mul_le_self (3127*450016^n) (100000^n)
  have small := linear_part n
  have combined : (exceptional N).card * 100000^n ≤ 3147*450016^n := by omega
  have powered := Nat.pow_le_pow_left combined 6250
  rw [mul_pow, mul_pow] at powered
  have growth := Nat.pow_le_pow_left growth_ratio n
  rw [mul_pow] at growth
  have commute (a h k : ℕ) : (a^h)^k = (a^k)^h := by rw [← pow_mul, Nat.mul_comm h k, pow_mul]
  rw [commute 450016 6250 n, commute 100000 6250 n, commute 5 5841 n] at growth
  have fin := powered.trans (Nat.mul_le_mul_left (3147^6250) growth)
  rw [show 3147^6250*((100000^n)^6250*(5^n)^5841) =
      (3147^6250*(5^n)^5841)*(100000^n)^6250 by ring] at fin
  have plain := Nat.le_of_mul_le_mul_right fin (by positivity)
  have shift : (3147:ℕ)^6250 ≤ 10^6250 * 500^5841 := by decide +kernel
  calc
    _ ≤ 3147^6250*(5^n)^5841 := plain
    _ ≤ (10^6250*500^5841)*(5^n)^5841 := Nat.mul_le_mul_right _ shift
    _ = 10^6250*(5^n*500)^5841 := by rw [mul_pow, Nat.mul_comm ((5^n)^5841), ← Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _)

end ZeroFreePowers
