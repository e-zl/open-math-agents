import Mathlib

namespace ChebyshevFive

/-- e is the sign imposed by the Chebyshev local cofactor test. -/
def Local (v C e : ℤ) : Prop := (e=1 ∨ e= -1) ∧
  (v-e) ∣ v*C-1 ∧ ¬(v+e) ∣ v*C-1 ∧ v ∣ C-e

/-- The two consecutive divisors of the cofactor offset are coprime. -/
theorem consecutive_product {v C e : ℤ} (h : Local v C e) :
    v*(v-e) ∣ C-e := by
  obtain ⟨sign,offset,_,prime⟩ := h
  rcases sign with rfl|rfl
  · have both : v-1 ∣ C-1 := by
      obtain ⟨k,hk⟩ := offset
      use k-C
      linarith only [hk]
    have cop : IsCoprime v (v-1) := ⟨1,-1,by ring⟩
    exact cop.mul_dvd prime both
  · have both : v- -1 ∣ C- -1 := by
      obtain ⟨k,hk⟩ := offset
      use C-k
      linarith only [hk]
    have cop : IsCoprime v (v- -1) := ⟨-1,1,by ring⟩
    exact cop.mul_dvd prime both

/-- With two prime factors still unknown, both are bounded by the product
of all earlier factors. This uses the local test at the largest one only. -/
theorem largest_bound {N u v e : ℤ} (hN : 1<N) (hu : 2≤u) (huv : u<v)
    (h : Local v (N*u) e) : v≤N ∧ v*(v-1)≤N*u+1 := by
  have d := consecutive_product h
  have pos : 0<N*u-e := by rcases h.1 with he|he <;> rw [he] <;> nlinarith
  have bound := Int.le_of_dvd pos d
  have lower : v*(v-1) ≤ N*u+1 := by
    rcases h.1 with he|he <;> rw [he] at bound <;> nlinarith
  refine ⟨?_, lower⟩
  by_contra! bad
  have upper : N*u ≤ (v-1)*(v-1) := mul_le_mul (by omega) (by omega) (by omega) (by omega)
  nlinarith only [lower,upper,hu,huv]

/-- The product and signed cofactor sum of a list of (factor,sign) pairs. -/
def P : List (ℤ × ℤ) → ℤ
  | [] => 1
  | (x,_)::tail => x * P tail

def S : List (ℤ × ℤ) → ℤ
  | [] => 0
  | (x,e)::tail => e*P tail + x*S tail

theorem append_P (a b : List (ℤ × ℤ)) : P (a++b) = P a * P b := by
  induction a with
  | nil => simp [P]
  | cons x xs ih => rcases x with ⟨x,e⟩; simp [P,ih,mul_assoc]

theorem append_S (a b : List (ℤ × ℤ)) : S (a++b) = S a * P b + P a * S b := by
  induction a with
  | nil => simp [S,P]
  | cons x xs ih =>
    rcases x with ⟨x,e⟩
    simp only [List.cons_append,S,P,ih,append_P]
    ring

theorem prod_pos (l : List (ℤ × ℤ)) (h : ∀ k ∈ l, 1≤k.1) : 0<P l := by
  induction l with
  | nil => decide
  | cons k ks ih =>
    exact mul_pos (h k (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem suffix_bound {b : ℤ} (hb : 1≤b) (l : List (ℤ × ℤ))
    (h : ∀ k ∈ l, b≤k.1 ∧ |k.2|≤1) :
    |S l| *b ≤ (l.length : ℤ)*P l := by
  induction l with
  | nil => simp [S,P]
  | cons k ks ih =>
    rcases k with ⟨x,e⟩
    have ⟨hx,he⟩ := h (x,e) (by simp)
    have rest (k) (hk : k∈ks) := h k (by simp [hk])
    have pos := prod_pos ks (fun i hi => hb.trans (rest i hi).1)
    have tail := ih rest
    change b≤x at hx
    change |e|≤1 at he
    simp only [List.length_cons, Int.natCast_add, Int.cast_ofNat_Int, S, P]
    have sum := abs_add_le (e*P ks) (x*S ks)
    rw [abs_mul,abs_mul,abs_of_pos pos,abs_of_pos (by omega : 0<x)] at sum
    have upper := mul_le_mul_of_nonneg_right sum (by omega : 0≤b)
    have first : |e| *P ks*b ≤ x*P ks := calc
      _ ≤ 1*P ks*x := by gcongr
      _ = _ := by ring
    have last := mul_le_mul_of_nonneg_left tail (by omega : 0≤x)
    nlinarith only [upper,first,last]

/-- A signed cofactor sum equal to one bounds the first remaining factor
using the already chosen numerator and product. -/
theorem next_bound (pre : List (ℤ × ℤ)) (b e : ℤ) (rest : List (ℤ × ℤ))
    (hp : ∀ k∈pre, 1≤k.1) (hb : 1≤b)
    (hl : ∀ k∈(b,e)::rest, b≤k.1 ∧ |k.2|≤1)
    (eq : S (pre++(b,e)::rest)=1) :
    |S pre| *b ≤ ((rest.length:ℤ)+1)*P pre+1 := by
  let tail := (b,e)::rest
  have Ppos := prod_pos pre hp
  have Qpos := prod_pos tail (fun k hk => hb.trans (hl k hk).1)
  have Qbig : b ≤ P tail := by
    have Rpos := prod_pos rest (fun k hk => hb.trans (hl k (by simp [hk])).1)
    change b ≤ b*P rest
    nlinarith
  have bound := suffix_bound hb tail hl
  change S (pre++tail)=1 at eq
  rw [append_S] at eq
  have tri : |S pre| *P tail ≤ 1+P pre*|S tail| := by
    have rel : S pre * P tail = 1-P pre*S tail := by omega
    rw [←abs_of_pos Qpos,←abs_mul,rel]
    simpa [abs_mul,abs_of_pos Ppos] using abs_sub (1:ℤ) (P pre*S tail)
  have scale := mul_le_mul_of_nonneg_right tri (by omega : 0≤b)
  have total := mul_le_mul_of_nonneg_left bound Ppos.le
  have len : (tail.length:ℤ) = (rest.length:ℤ)+1 := by simp [tail]
  rw [len] at total
  apply le_of_mul_le_mul_right (a := P tail) _ Qpos
  nlinarith only [scale,total,Qbig]

/-- The remaining signed sum fixes both the residue of u*v and its
signed sum of factors. The latter is what the square-discriminant test uses. -/
theorem two_remaining (pre : List (ℤ × ℤ)) (u v d e : ℤ)
    (h : S (pre++[(u,d),(v,e)])=1) :
    S pre*(u*v) + P pre*(d*v+e*u)=1 ∧ P pre ∣ 1-S pre*(u*v) := by
  rw [append_S] at h
  simp only [S,P,mul_one,mul_zero,add_zero] at h
  have eq : S pre*(u*v) + P pre*(d*v+e*u)=1 := by linarith only [h]
  exact ⟨eq, d*v+e*u, by linarith only [eq]⟩

theorem pair_discriminant (u v d e : ℤ) :
    (d*v+e*u)^2 - 4*(d*e)*(u*v) = (d*v-e*u)^2 := by
  ring

private theorem member_dvd_P {l : List (ℤ × ℤ)} {a : ℤ × ℤ} (h : a∈l) : a.1 ∣ P l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.mem_cons] at h
    rcases h with rfl|ht
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih ht) _

private theorem residue_sum (l : List (ℤ × ℤ))
    (h : ∀ a∈l, (a.2 : ZMod 3) = -(a.1 : ZMod 3)) :
    (S l : ZMod 3) = -(l.length : ZMod 3) * (P l : ZMod 3) := by
  induction l with
  | nil => simp [S,P]
  | cons x xs ih =>
    rcases x with ⟨x,e⟩
    have he := h (x,e) (by simp)
    change (e : ZMod 3) = -(x : ZMod 3) at he
    simp only [S,P,List.length_cons,Int.cast_add,Int.cast_mul,Nat.cast_add,Nat.cast_one,
      he,ih (fun a ha => h a (by simp [ha]))]
    ring

/-- If n is 2 modulo 3, the cofactor identity forces the number of factors
to be 1 modulo 3. In particular a three-free five-factor candidate is 1 mod 3. -/
theorem count_mod_three (l : List (ℤ × ℤ)) (res : (P l : ZMod 3) = -1)
    (eq : S l = 1) (loc : ∀ a∈l, (a.2=1 ∨ a.2= -1) ∧ (a.1-a.2) ∣ P l-1) :
    (l.length : ZMod 3) = 1 := by
  have signs (a : ℤ × ℤ) (ha : a∈l) : (a.2 : ZMod 3) = -(a.1 : ZMod 3) := by
    have ⟨hs,hdiv⟩ := loc a ha
    have table : ∀ x y : ZMod 3, x≠0 → y≠0 → x≠y → y= -x := by decide
    apply table
    · obtain ⟨k,hk⟩ := member_dvd_P ha
      have h := congrArg (fun z : ℤ => (z : ZMod 3)) hk
      simp only [Int.cast_mul,res] at h
      intro zero
      rw [zero,zero_mul] at h
      exact (by decide : (-1 : ZMod 3) ≠ 0) h
    · rcases hs with he|he <;> rw [he] <;> decide
    · obtain ⟨k,hk⟩ := hdiv
      have h := congrArg (fun z : ℤ => (z : ZMod 3)) hk
      simp only [Int.cast_mul,Int.cast_sub,Int.cast_one,res] at h
      intro same
      rw [same,sub_self,zero_mul] at h
      exact (by decide : (-1 : ZMod 3)-1 ≠ 0) h
  have result := residue_sum l signs
  rw [eq,res] at result
  simpa using result.symm

end ChebyshevFive
