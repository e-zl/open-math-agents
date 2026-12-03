import OMAReductions.R_OeisA105020_conjecture_R1
import Mathlib
/-! Exact finite pigeonhole estimates for semiprimes within a single antidiagonal. -/
namespace GoldbachRows
open OeisA105020 OMA.R_OeisA105020_conjecture_R1 Finset

def witnesses (c : ℕ) := (Icc 1 c).filter (fun t => (a (triangularNumber c+t)).IsSemiprime)

lemma pair_witness {c p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hs : p+q=2*c+2) : p-1 ∈ witnesses c := by
  have hp2 := hp.two_le
  have ht : p-1 ≤ c := by omega
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨by omega,ht⟩,?_⟩
  rw [entry_factors _ _ ht,show p-1+1=p by omega,show 2*c+1-(p-1)=q by omega]
  exact hp.mul_isAlmostPrime_two hq

lemma many_from_finite_with_sum {N k : ℕ} {s : Finset ℕ}
    (pr : ∀ p ∈ s, p.Prime ∧ Odd p ∧ p ≤ N)
    (hc : (2*N+1)*2*k < s.card*s.card) :
    ∃ c ≤ N, (∃ p ∈ s, ∃ q ∈ s, p+q=2*c+2) ∧ k < (witnesses c).card := by
  classical
  let f (x : ℕ×ℕ) := (x.1+x.2, decide (x.1≤x.2))
  let target := range (2*N+1) ×ˢ (univ : Finset Bool)
  have maps : ∀ x ∈ s ×ˢ s, f x ∈ target := by
    rintro ⟨p,q⟩ hx
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    exact mem_product.mpr ⟨mem_range.mpr (by have := (pr _ hp).2.2; have := (pr _ hq).2.2; dsimp [f]; omega),mem_univ _⟩
  obtain ⟨⟨z,b⟩,hz,hcard⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n:=k) maps
    (by simpa [target,card_product] using hc)
  let fiber := (s ×ˢ s).filter (fun x => f x = (z,b))
  have facts (x : ℕ×ℕ) (hx : x ∈ fiber) :
      x.1.Prime ∧ x.2.Prime ∧ Odd x.1 ∧ Odd x.2 ∧ x.1+x.2=z ∧ decide (x.1≤x.2)=b := by
    obtain ⟨hm,he⟩ := mem_filter.mp hx
    obtain ⟨h₁,h₂⟩ := mem_product.mp hm
    exact ⟨(pr _ h₁).1,(pr _ h₂).1,(pr _ h₁).2.1,(pr _ h₂).2.1,
      congrArg Prod.fst he,congrArg Prod.snd he⟩
  let c := z/2-1
  obtain ⟨⟨p,q⟩,hpq⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le k) hcard)
  have hf := facts (p,q) hpq
  obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hpq).1
  have hz' : p+q=2*c+2 := by
    obtain ⟨hp',hq',⟨u,hu⟩,⟨v,hv⟩,hs,_⟩ := hf
    dsimp at hu hv hs
    dsimp [c];omega
  refine ⟨c,by have := mem_range.mp (mem_product.mp hz).1; dsimp [c]; omega,
    ⟨p,hp,q,hq,hz'⟩,lt_of_lt_of_le hcard ?_⟩
  apply card_le_card_of_injOn (fun (x : ℕ×ℕ) => min x.1 x.2 - 1)
  · intro x hx
    obtain ⟨h₁,h₂,⟨v,hv⟩,⟨u,hu⟩,hs,_⟩ := facts x hx
    have he : x.1+x.2=2*c+2 := by dsimp [c]; omega
    change min x.1 x.2 - 1 ∈ witnesses c
    rcases le_total x.1 x.2 with h|h
    · rw [min_eq_left h]; exact pair_witness h₁ h₂ h he
    · rw [min_eq_right h]; exact pair_witness h₂ h₁ h (by omega)
  · rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv he
    obtain ⟨hx,hy,_,_,hs,hb⟩ := facts _ hxy
    obtain ⟨hu,hv,_,_,hs',hb'⟩ := facts _ huv
    have hp := hx.two_le; have hq := hy.two_le
    have hp' := hu.two_le; have hq' := hv.two_le
    simp only [Prod.mk.injEq]
    dsimp at *
    cases b <;> simp_all only [decide_eq_true_eq,decide_eq_false_iff_not,not_le] <;> omega

lemma many_from_finite {N k : ℕ} {s : Finset ℕ}
    (pr : ∀ p ∈ s, p.Prime ∧ Odd p ∧ p ≤ N)
    (hc : (2*N+1)*2*k < s.card*s.card) :
    ∃ c ≤ N, k < (witnesses c).card := by
  obtain ⟨c,hc,_,hk⟩ := many_from_finite_with_sum pr hc
  exact ⟨c,hc,hk⟩

lemma count_at_two_pow (k : ℕ) (hk : 0 < k) :
    2^k ≤ k*(2^k).primeCounting+k+1 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : 1 < (2:ℝ)^k := one_lt_pow₀ (by norm_num) hk.ne'
  have h := Chebyshev.pi_ge (2^k)
  push_cast at h
  have hd : 0 < Real.log ((2:ℝ)^k) := Real.log_pos hx
  have h' := (div_le_iff₀ hd).mp h
  have hl : Real.log ((2:ℝ)^k+1) ≤ Real.log ((2:ℝ)^(k+1)) :=
    Real.log_le_log (by positivity) (by rw [pow_succ]; linarith)
  rw [Real.log_pow] at h' hl
  push_cast at hl
  have H : (2:ℝ)^k ≤ (k:ℝ)*((2^k).primeCounting:ℕ)+(k:ℝ)+1 := by
    apply (mul_le_mul_iff_left₀ h2).mp
    nlinarith only [hl,h']
  exact_mod_cast H

lemma square_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ 2 i]; nlinarith [Nat.mul_le_mul_right i hi]

theorem unbounded_witnesses (K B : ℕ) :
    ∃ c > B, K < (witnesses c).card := by
  let T := K+B+1
  let h := 16*(T+1)
  let p := 2^h
  let N := p*p
  let s := N.primesLE.erase 2
  have hT : 0 < T := by dsimp [T]; omega
  have hh : 4 ≤ h := by dsimp [h]; omega
  have hsq : h^2 ≤ p := square_le_two_pow h hh
  have hp : 4 ≤ p := by nlinarith [Nat.mul_le_mul_right h hh]
  have hN : 2 ≤ N := by dsimp [N]; nlinarith
  have hlarge : (8*T+4)*h+4 ≤ p := by
    apply le_trans _ hsq
    dsimp [h]; nlinarith
  have hpow : 2^(2*h)=N := by dsimp [N,p]; rw [two_mul,pow_add]
  have hc := count_at_two_pow (2*h) (by omega)
  rw [hpow] at hc
  have hcount : 4*T*p < N.primeCounting := by
    by_contra! hx
    have hbound := Nat.mul_le_mul_left (2*h) hx
    have hl := Nat.mul_le_mul_right p hlarge
    have hl' := Nat.mul_le_mul_right h hp
    dsimp [N] at hc
    change (p*p).primeCounting ≤ 4*T*p at hx
    dsimp [N] at hbound
    nlinarith
  have hmem : 2 ∈ N.primesLE := Nat.mem_primesLE.mpr ⟨hN,Nat.prime_two⟩
  have hcard : s.card = N.primeCounting - 1 := by simp [s,card_erase_of_mem hmem]
  have hs : 4*T*p ≤ s.card := by omega
  have hs' : 4*p ≤ s.card := le_trans (by nlinarith [Nat.le_mul_of_pos_left p hT]) hs
  have ht : (2*N+1)*2*T < s.card*s.card := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul hs' hs)
    dsimp [N]
    have hpp : 1 ≤ p*p := by nlinarith
    nlinarith [Nat.mul_le_mul_left T hpp]
  obtain ⟨c,_,hw⟩ := many_from_finite (s:=s) (N:=N) (k:=T) (fun x hx => by
    obtain ⟨hx,hx'⟩ := mem_erase.mp hx
    have pr := Nat.prime_of_mem_primesLE hx'
    exact ⟨pr,pr.odd_of_ne_two hx,Nat.le_of_mem_primesLE hx'⟩) ht
  have hc' : (witnesses c).card ≤ c := by
    calc (witnesses c).card ≤ (Icc 1 c).card := card_le_card (filter_subset _ _)
         _ = c := by simp
  exact ⟨c,by dsimp [T] at hw; omega,by dsimp [T] at hw; omega⟩
end GoldbachRows

#print axioms GoldbachRows.unbounded_witnesses
