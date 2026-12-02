import OMAReductions.R_oeis_a235682_R1

namespace A235682Finite
open OMA.S_oeis_a235682

def fastPhi : ℕ → ℕ → ℕ
  | 0, n => n.totient
  | _+1, 0 => 0
  | _+1, 1 => 1
  | fuel+1, n+2 =>
    let d := (n+2).minFac
    let m := (n+2)/d
    (if d ∣ m then d else d-1) * fastPhi fuel m

theorem fastPhi_eq (fuel n : ℕ) : fastPhi fuel n=n.totient := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    rcases n with _ | _ | n
    · rfl
    · rfl
    · let d := (n+2).minFac
      let m := (n+2)/d
      have hp : d.Prime := Nat.minFac_prime (by omega)
      have he : d*m=n+2 := Nat.mul_div_cancel' (Nat.minFac_dvd _)
      change (if d ∣ m then d else d-1) * fastPhi fuel m = (n+2).totient
      rw [ih, ← he]
      by_cases hd : d ∣ m
      · rw [if_pos hd, Nat.totient_mul_of_prime_of_dvd hp hd]
      · rw [if_neg hd, Nat.totient_mul_of_prime_of_not_dvd hp hd]

def ranks : List (ℕ × ℕ) := [
  (41,179), (61,283), (71,353), (89,461), (271,1741), (281,1823), (293,1913)]

def primeB (x : ℕ) : Bool :=
  decide (2 ≤ x) && (List.range (x.sqrt+1)).all (fun d => decide (d < 2 ∨ x % d ≠ 0))

theorem primeB_iff (x : ℕ) : primeB x=true ↔ x.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeB,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun d hd hs dvd => ?_⟩
    have := h d (by omega)
    have := Nat.mod_eq_zero_of_dvd dvd
    omega
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun d hd => ?_⟩
    by_cases small : d<2
    · exact Or.inl small
    · exact Or.inr (fun mod0 => h d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero mod0))

def rankCount (r : ℕ) : ℕ := (List.range r).countP primeB

theorem rankCount_eq (r : ℕ) : rankCount r=Nat.count Nat.Prime r := by
  have eq : primeB = fun n => decide n.Prime := by
    funext n
    apply Bool.eq_iff_iff.mpr
    simp [primeB_iff]
  simp [rankCount,Nat.count,eq]

def validRank (row : ℕ × ℕ) : Bool :=
  let (q,r) := row
  primeB q && primeB r && decide (rankCount r=q-1) && primeB (r-q+1) && primeB (q*(q+1)-r)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem ranks_valid : ranks.all validRank=true := by decide +kernel

theorem prime_data {q : ℕ} (h : ranks.any (fun row => row.1 == q)=true) :
    q.Prime ∧ (pr q-q+1).Prime ∧ (q*(q+1)-pr q).Prime := by
  obtain ⟨⟨s,r⟩,hm,he⟩ := List.any_eq_true.mp h
  have he' : s=q := by simpa using he
  subst s
  have hv := List.all_eq_true.mp ranks_valid (q,r) hm
  simp only [validRank,Bool.and_eq_true,primeB_iff,decide_eq_true_eq,rankCount_eq] at hv
  obtain ⟨⟨⟨⟨hp,hr⟩,hc⟩,ha⟩,hb⟩ := hv
  have nth : pr q=r := by
    unfold pr
    rw [← hc]
    exact Nat.nth_count hr
  exact ⟨hp,nth ▸ ha,nth ▸ hb⟩

def validAt (n k : ℕ) : Bool :=
  let m := n-k
  let q := fastPhi 16 k + fastPhi 16 m / 2 + 1
  decide (0 < k ∧ k ≤ n ∧ 2 < m) && ranks.any (fun row => row.1 == q)

theorem positive_of_valid (n k : ℕ) (h : validAt n k=true) : 0 < a n := by
  let m := n-k
  obtain ⟨hb,hr⟩ := Bool.and_eq_true_iff.mp h
  change decide (0 < k ∧ k ≤ n ∧ 2 < m) = true at hb
  obtain ⟨hk,hkn,hm⟩ := of_decide_eq_true hb
  change ranks.any (fun row => row.1 == (fastPhi 16 k + fastPhi 16 m/2+1))=true at hr
  simp only [fastPhi_eq] at hr
  have hp := prime_data hr
  have hw : P n k m := ⟨by dsimp [m]; omega,hk,hm,hp⟩
  have fin : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
    intro t ht
    have hsum : t.1+t.2=n := ht.1
    exact ⟨by change t.1 ≤ n; omega, by change t.2 ≤ n; omega⟩
  exact (Set.ncard_pos fin).mpr ⟨(k,m),hw⟩

def checkBlock : ℕ → List ℕ → Bool
  | _, [] => true
  | n, k::ks => validAt n k && checkBlock (n+1) ks

theorem block_sound {ks : List ℕ} {start n : ℕ} (h : checkBlock start ks=true)
    (lo : start ≤ n) (hi : n < start+ks.length) : 0 < a n := by
  induction ks generalizing start with
  | nil => simp at hi; omega
  | cons k ks ih =>
    obtain ⟨hv,rest⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.eq_or_lt_of_le lo with rfl | lt
    · exact positive_of_valid _ k hv
    · exact ih rest (by omega) (by simp only [List.length_cons] at hi; omega)

theorem block85 {n : ℕ} (lo : 85 ≤ n) (hi : n < 101) : 0 < a n :=
  block_sound (ks:=[12,23,57,11,74,39,50,76,58,74,62,5,23,64,8,5]) (by decide +kernel) lo hi

theorem block101 {n : ℕ} (lo : 101 ≤ n) (hi : n < 117) : 0 < a n :=
  block_sound (ks:=[10,68,8,11,10,62,12,21,24,11,19,62,25,58,22,5]) (by decide +kernel) lo hi

theorem block117 {n : ℕ} (lo : 117 ≤ n) (hi : n < 133) : 0 < a n :=
  block_sound (ks:=[43,5,8,46,10,5,12,56,8,44,10,58,12,38,23,44]) (by decide +kernel) lo hi

theorem block133 {n : ℕ} (lo : 133 ≤ n) (hi : n < 149) : 0 < a n :=
  block_sound (ks:=[11,70,11,32,21,34,34,5,39,26,8,16,10,22,12,20]) (by decide +kernel) lo hi

theorem block149 {n : ℕ} (lo : 149 ≤ n) (hi : n < 165) : 0 < a n :=
  block_sound (ks:=[23,50,5,16,5,8,35,8,5,10,1,2,17,10,48,12]) (by decide +kernel) lo hi

theorem block165 {n : ℕ} (lo : 165 ≤ n) (hi : n < 181) : 0 < a n :=
  block_sound (ks:=[11,30,37,72,43,40,69,32,17,34,15,16,37,34,20,20]) (by decide +kernel) lo hi

theorem block181 {n : ℕ} (lo : 181 ≤ n) (hi : n < 197) : 0 < a n :=
  block_sound (ks:=[4,50,33,24,15,16,5,32,18,8,19,10,37,12,5,40]) (by decide +kernel) lo hi

theorem block197 {n : ℕ} (lo : 197 ≤ n) (hi : n < 213) : 0 < a n :=
  block_sound (ks:=[11,8,27,10,17,12,14,48,37,76,15,16,11,36,10,20]) (by decide +kernel) lo hi

theorem block213 {n : ℕ} (lo : 213 ≤ n) (hi : n < 229) : 0 < a n :=
  block_sound (ks:=[11,34,19,24,31,34,15,16,5,30,27,8,7,10,5,12]) (by decide +kernel) lo hi

theorem block229 {n : ℕ} (lo : 229 ≤ n) (hi : n < 245) : 0 < a n :=
  block_sound (ks:=[21,8,5,10,5,12,45,8,5,10,5,12,46,8,63,10]) (by decide +kernel) lo hi

theorem block245 {n : ℕ} (lo : 245 ≤ n) (hi : n < 261) : 0 < a n :=
  block_sound (ks:=[21,12,17,62,210,40,13,28,33,72,15,16,5,48,21,8]) (by decide +kernel) lo hi

theorem block261 {n : ℕ} (lo : 261 ≤ n) (hi : n < 277) : 0 < a n :=
  block_sound (ks:=[11,10,35,12,9,28,39,52,29,30,25,22,7,36,5,102]) (by decide +kernel) lo hi

theorem block277 {n : ℕ} (lo : 277 ≤ n) (hi : n < 293) : 0 < a n :=
  block_sound (ks:=[19,8,33,10,21,12,17,18,27,26,35,28,25,44,39,70]) (by decide +kernel) lo hi

theorem block293 {n : ℕ} (lo : 293 ≤ n) (hi : n < 309) : 0 < a n :=
  block_sound (ks:=[13,72,5,36,33,8,25,10,13,12,23,52,35,26,33,28]) (by decide +kernel) lo hi

theorem block309 {n : ℕ} (lo : 309 ≤ n) (hi : n < 325) : 0 < a n :=
  block_sound (ks:=[21,34,23,54,19,26,45,28,35,84,13,82,27,42,29,36]) (by decide +kernel) lo hi

theorem block325 {n : ℕ} (lo : 325 ≤ n) (hi : n < 341) : 0 < a n :=
  block_sound (ks:=[13,56,21,32,9,42,7,26,9,16,23,60,19,14,7,28]) (by decide +kernel) lo hi

theorem block341 {n : ℕ} (lo : 341 ≤ n) (hi : n < 357) : 0 < a n :=
  block_sound (ks:=[17,18,15,44,27,14,7,30,7,50,9,46,5,42,25,8]) (by decide +kernel) lo hi

theorem block357 {n : ℕ} (lo : 357 ≤ n) (hi : n < 373) : 0 < a n :=
  block_sound (ks:=[3,4,17,6,11,26,33,28,45,66,13,16,105,80,335,36]) (by decide +kernel) lo hi

theorem block373 {n : ℕ} (lo : 373 ≤ n) (hi : n < 389) : 0 < a n :=
  block_sound (ks:=[13,44,21,34,11,42,29,50,21,28,11,60,7,26,9,28]) (by decide +kernel) lo hi

theorem block389 {n : ℕ} (lo : 389 ≤ n) (hi : n < 405) : 0 < a n :=
  block_sound (ks:=[15,36,7,14,9,22,17,18,5,14,51,8,29,42,13,12]) (by decide +kernel) lo hi

theorem block405 {n : ℕ} (lo : 405 ≤ n) (hi : n < 421) : 0 < a n :=
  block_sound (ks:=[105,46,5,58,239,8,21,10,23,12,7,26,9,28,5,20]) (by decide +kernel) lo hi

theorem block421 {n : ℕ} (lo : 421 ≤ n) (hi : n < 437) : 0 < a n :=
  block_sound (ks:=[289,8,39,10,15,36,241,48,45,20,41,42,13,24,5,46]) (by decide +kernel) lo hi

theorem block437 {n : ℕ} (lo : 437 ≤ n) (hi : n < 453) : 0 < a n :=
  block_sound (ks:=[23,60,241,10,21,12,23,96,19,26,39,28,17,102,287,287]) (by decide +kernel) lo hi

theorem block453 {n : ℕ} (lo : 453 ≤ n) (hi : n < 469) : 0 < a n :=
  block_sound (ks:=[27,58,15,36,227,205,211,20,11,42,387,24,75,46,257,84]) (by decide +kernel) lo hi

theorem block469 {n : ℕ} (lo : 469 ≤ n) (hi : n < 485) : 0 < a n :=
  block_sound (ks:=[305,30,233,22,11,90,55,32,259,34,29,48,305,61,223,22]) (by decide +kernel) lo hi

theorem block485 {n : ℕ} (lo : 485 ≤ n) (hi : n < 501) : 0 < a n :=
  block_sound (ks:=[11,48,7,32,9,34,29,48,369,14,5,22,211,18,287,10]) (by decide +kernel) lo hi

theorem block501 {n : ℕ} (lo : 501 ≤ n) (hi : n < 517) : 0 < a n :=
  block_sound (ks:=[387,12,199,48,7,49,9,16,193,150,223,14,247,81,35,18]) (by decide +kernel) lo hi

theorem block517 {n : ℕ} (lo : 517 ≤ n) (hi : n < 533) : 0 < a n :=
  block_sound (ks:=[7,85,9,58,5,30,229,14,45,10,5,18,223,8,193,10]) (by decide +kernel) lo hi

theorem block533 {n : ℕ} (lo : 533 ≤ n) (hi : n < 549) : 0 < a n :=
  block_sound (ks:=[239,12,221,32,221,34,385,150,32,73,15,16,35,121,229,20]) (by decide +kernel) lo hi

theorem block549 {n : ℕ} (lo : 549 ≤ n) (hi : n < 565) : 0 < a n :=
  block_sound (ks:=[39,70,333,24,429,117,45,495,17,30,221,91,100,52,17,60]) (by decide +kernel) lo hi

theorem block565 {n : ℕ} (lo : 565 ≤ n) (hi : n < 581) : 0 < a n :=
  block_sound (ks:=[191,56,173,163,60,90,110,32,224,34,154,71,211,32,182,34]) (by decide +kernel) lo hi

theorem block581 {n : ℕ} (lo : 581 ≤ n) (hi : n < 597) : 0 < a n :=
  block_sound (ks:=[235,72,146,161,148,40,17,48,38,37,167,75,5,48,62,8]) (by decide +kernel) lo hi

theorem block597 {n : ℕ} (lo : 597 ≤ n) (hi : n < 613) : 0 < a n :=
  block_sound (ks:=[38,10,82,12,191,32,494,34,22,60,186,155,260,40,150,47]) (by decide +kernel) lo hi

theorem block613 {n : ℕ} (lo : 613 ≤ n) (hi : n < 629) : 0 < a n :=
  block_sound (ks:=[54,478,15,16,100,48,122,20,124,109,386,24,228,45,74,97]) (by decide +kernel) lo hi

theorem block629 {n : ℕ} (lo : 629 ≤ n) (hi : n < 645) : 0 < a n :=
  block_sound (ks:=[76,30,191,9,52,502,217,183,14,99,151,446,18,243,158,101]) (by decide +kernel) lo hi

theorem block645 {n : ℕ} (lo : 645 ≤ n) (hi : n < 661) : 0 < a n :=
  block_sound (ks:=[476,133,17,243,132,25,70,464,72,19,199,19,163,33,78,159]) (by decide +kernel) lo hi

theorem block661 {n : ℕ} (lo : 661 ≤ n) (hi : n < 677) : 0 < a n :=
  block_sound (ks:=[108,32,124,34,84,11,114,482,44,40,90,285,38,79,15,16]) (by decide +kernel) lo hi

theorem block677 {n : ℕ} (lo : 677 ≤ n) (hi : n < 693) : 0 < a n :=
  block_sound (ks:=[22,48,126,20,163,121,186,24,216,484,302,91,54,30,54,95]) (by decide +kernel) lo hi

theorem block693 {n : ℕ} (lo : 693 ≤ n) (hi : n < 709) : 0 < a n :=
  block_sound (ks:=[131,61,163,123,167,95,131,61,248,189,199,388,327,446,162,111]) (by decide +kernel) lo hi

theorem block709 {n : ℕ} (lo : 709 ≤ n) (hi : n < 725) : 0 < a n :=
  block_sound (ks:=[254,77,127,91,212,111,161,77,161,478,127,117,252,376,151,362]) (by decide +kernel) lo hi

theorem block725 {n : ℕ} (lo : 725 ≤ n) (hi : n < 741) : 0 < a n :=
  block_sound (ks:=[151,93,219,574,303,43,218,93,292,65,127,49,139,81,181,346]) (by decide +kernel) lo hi

theorem block741 {n : ℕ} (lo : 741 ≤ n) (hi : n < 757) : 0 < a n :=
  block_sound (ks:=[399,79,146,620,148,31,113,37,146,69,148,446,158,31,122,135]) (by decide +kernel) lo hi

theorem block757 {n : ℕ} (lo : 757 ≤ n) (hi : n < 773) : 0 < a n :=
  block_sound (ks:=[124,334,155,332,109,326,124,448,291,49,146,51,131,572,107,314]) (by decide +kernel) lo hi

theorem block773 {n : ℕ} (lo : 773 ≤ n) (hi : n < 789) : 0 < a n :=
  block_sound (ks:=[86,63,181,101,62,25,145,362,64,35,139,302,62,33,76,422]) (by decide +kernel) lo hi

theorem block789 {n : ℕ} (lo : 789 ≤ n) (hi : n < 805) : 0 < a n :=
  block_sound (ks:=[405,302,103,45,154,422,97,338,44,302,52,292,151,19,50,15]) (by decide +kernel) lo hi

theorem block805 {n : ℕ} (lo : 805 ≤ n) (hi : n < 821) : 0 < a n :=
  block_sound (ks:=[16,446,187,7,20,3,4,7,6,9,14,470,70,406,14,326]) (by decide +kernel) lo hi

theorem block821 {n : ℕ} (lo : 821 ≤ n) (hi : n < 837) : 0 < a n :=
  block_sound (ks:=[38,81,18,262,78,412,159,358,163,262,84,804,215,328,231,352]) (by decide +kernel) lo hi

theorem block837 {n : ℕ} (lo : 837 ≤ n) (hi : n < 853) : 0 < a n :=
  block_sound (ks:=[54,103,254,804,131,398,222,79,816,254,163,244,180,774,79,248]) (by decide +kernel) lo hi

theorem block853 {n : ℕ} (lo : 853 ≤ n) (hi : n < 869) : 0 < a n :=
  block_sound (ks:=[600,398,79,532,103,81,201,226,624,254,245,334,163,232,73,434]) (by decide +kernel) lo hi

theorem block869 {n : ℕ} (lo : 869 ≤ n) (hi : n < 885) : 0 < a n :=
  block_sound (ks:=[73,218,570,364,71,302,129,278,720,214,71,206,122,774,151,400]) (by decide +kernel) lo hi

theorem block885 {n : ℕ} (lo : 885 ≤ n) (hi : n < 901) : 0 < a n :=
  block_sound (ks:=[67,618,91,380,95,286,67,31,147,206,151,71,243,242,145,81]) (by decide +kernel) lo hi

theorem block901 {n : ℕ} (lo : 901 ≤ n) (hi : n < 917) : 0 < a n :=
  block_sound (ks:=[160,398,61,7,61,9,111,448,243,382,14,302,117,310,18,410]) (by decide +kernel) lo hi

theorem block917 {n : ℕ} (lo : 917 ≤ n) (hi : n < 933) : 0 < a n :=
  block_sound (ks:=[315,172,77,362,77,19,62,290,113,244,243,164,135,27,135,474]) (by decide +kernel) lo hi

theorem block933 {n : ℕ} (lo : 933 ≤ n) (hi : n < 949) : 0 < a n :=
  block_sound (ks:=[546,158,93,81,93,398,162,146,38,146,99,142,47,31,73,152]) (by decide +kernel) lo hi

theorem block949 {n : ℕ} (lo : 949 ≤ n) (hi : n < 965) : 0 < a n :=
  block_sound (ks:=[780,142,47,134,81,350,101,362,43,134,43,206,163,344,41,122]) (by decide +kernel) lo hi

theorem block965 {n : ℕ} (lo : 965 ≤ n) (hi : n < 981) : 0 < a n :=
  block_sound (ks:=[49,122,139,124,95,334,121,262,71,118,47,182,55,182,153,322]) (by decide +kernel) lo hi

theorem block981 {n : ℕ} (lo : 981 ≤ n) (hi : n < 997) : 0 < a n :=
  block_sound (ks:=[162,254,131,190,111,190,546,672,960,158,117,94,219,254,31,104]) (by decide +kernel) lo hi

theorem block997 {n : ℕ} (lo : 997 ≤ n) (hi : n < 1001) : 0 < a n :=
  block_sound (ks:=[75,94,213,86]) (by decide +kernel) lo hi

theorem interval {n : ℕ} (lo : 84 < n) (hi : n ≤ 1000) : 0 < a n := by
  by_cases h549 : n < 549
  · by_cases h309 : n < 309
    · by_cases h197 : n < 197
      · by_cases h133 : n < 133
        · by_cases h101 : n < 101
          · exact block85 (by omega) (by omega)
          · by_cases h117 : n < 117
            · exact block101 (by omega) (by omega)
            · exact block117 (by omega) (by omega)
        · by_cases h165 : n < 165
          · by_cases h149 : n < 149
            · exact block133 (by omega) (by omega)
            · exact block149 (by omega) (by omega)
          · by_cases h181 : n < 181
            · exact block165 (by omega) (by omega)
            · exact block181 (by omega) (by omega)
      · by_cases h245 : n < 245
        · by_cases h213 : n < 213
          · exact block197 (by omega) (by omega)
          · by_cases h229 : n < 229
            · exact block213 (by omega) (by omega)
            · exact block229 (by omega) (by omega)
        · by_cases h277 : n < 277
          · by_cases h261 : n < 261
            · exact block245 (by omega) (by omega)
            · exact block261 (by omega) (by omega)
          · by_cases h293 : n < 293
            · exact block277 (by omega) (by omega)
            · exact block293 (by omega) (by omega)
    · by_cases h421 : n < 421
      · by_cases h357 : n < 357
        · by_cases h325 : n < 325
          · exact block309 (by omega) (by omega)
          · by_cases h341 : n < 341
            · exact block325 (by omega) (by omega)
            · exact block341 (by omega) (by omega)
        · by_cases h389 : n < 389
          · by_cases h373 : n < 373
            · exact block357 (by omega) (by omega)
            · exact block373 (by omega) (by omega)
          · by_cases h405 : n < 405
            · exact block389 (by omega) (by omega)
            · exact block405 (by omega) (by omega)
      · by_cases h485 : n < 485
        · by_cases h453 : n < 453
          · by_cases h437 : n < 437
            · exact block421 (by omega) (by omega)
            · exact block437 (by omega) (by omega)
          · by_cases h469 : n < 469
            · exact block453 (by omega) (by omega)
            · exact block469 (by omega) (by omega)
        · by_cases h517 : n < 517
          · by_cases h501 : n < 501
            · exact block485 (by omega) (by omega)
            · exact block501 (by omega) (by omega)
          · by_cases h533 : n < 533
            · exact block517 (by omega) (by omega)
            · exact block533 (by omega) (by omega)
  · by_cases h773 : n < 773
    · by_cases h661 : n < 661
      · by_cases h597 : n < 597
        · by_cases h565 : n < 565
          · exact block549 (by omega) (by omega)
          · by_cases h581 : n < 581
            · exact block565 (by omega) (by omega)
            · exact block581 (by omega) (by omega)
        · by_cases h629 : n < 629
          · by_cases h613 : n < 613
            · exact block597 (by omega) (by omega)
            · exact block613 (by omega) (by omega)
          · by_cases h645 : n < 645
            · exact block629 (by omega) (by omega)
            · exact block645 (by omega) (by omega)
      · by_cases h709 : n < 709
        · by_cases h677 : n < 677
          · exact block661 (by omega) (by omega)
          · by_cases h693 : n < 693
            · exact block677 (by omega) (by omega)
            · exact block693 (by omega) (by omega)
        · by_cases h741 : n < 741
          · by_cases h725 : n < 725
            · exact block709 (by omega) (by omega)
            · exact block725 (by omega) (by omega)
          · by_cases h757 : n < 757
            · exact block741 (by omega) (by omega)
            · exact block757 (by omega) (by omega)
    · by_cases h885 : n < 885
      · by_cases h821 : n < 821
        · by_cases h789 : n < 789
          · exact block773 (by omega) (by omega)
          · by_cases h805 : n < 805
            · exact block789 (by omega) (by omega)
            · exact block805 (by omega) (by omega)
        · by_cases h853 : n < 853
          · by_cases h837 : n < 837
            · exact block821 (by omega) (by omega)
            · exact block837 (by omega) (by omega)
          · by_cases h869 : n < 869
            · exact block853 (by omega) (by omega)
            · exact block869 (by omega) (by omega)
      · by_cases h949 : n < 949
        · by_cases h917 : n < 917
          · by_cases h901 : n < 901
            · exact block885 (by omega) (by omega)
            · exact block901 (by omega) (by omega)
          · by_cases h933 : n < 933
            · exact block917 (by omega) (by omega)
            · exact block933 (by omega) (by omega)
        · by_cases h981 : n < 981
          · by_cases h965 : n < 965
            · exact block949 (by omega) (by omega)
            · exact block965 (by omega) (by omega)
          · by_cases h997 : n < 997
            · exact block981 (by omega) (by omega)
            · exact block997 (by omega) (by omega)

end A235682Finite

theorem OMA.solution : OMA.R_oeis_a235682_R1.H1 := by
  intro n lo hi
  exact A235682Finite.interval lo hi
