import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1

/-!
# A false large-prime density estimate in an auxiliary reduction of Erdős 396

For y = 2b and N = 2b², partition the factorial into b blocks of length y.
Every small-prime valuation in each binomial coefficient costs at most
log_p N. Comparing products forces more than N/64 of the numbers up to N
to have a prime factor above y when b is a sufficiently large power of two.
At k = 126 and M = 128 this contradicts the proposed upper bound.
-/


open Finset Nat
namespace LargePrimeObstruction

private abbrev smallPrimes (y : ℕ) := (range (y+1)).filter Nat.Prime
private abbrev largeTerms (N y : ℕ) := (Icc 1 N).filter (fun s => ∃ p ∈ s.primeFactors, y<p)

private theorem facprod (N : ℕ) : (∏ s ∈ Icc 1 N, s) = N.factorial := by
  rw [← Ico_add_one_right_eq_Icc]
  exact Finset.prod_Ico_id_eq_factorial _

private theorem block_val (p y b N : ℕ) (bound : b*y ≤ N) :
    ((b*y).factorial).factorization p ≤ b*((y.factorial).factorization p + Nat.log p N) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have inc : b*y ≤ N := (Nat.mul_le_mul_right y (by omega : b ≤ b+1)).trans bound
    have cy : y ≤ (b+1)*y := by rw [Nat.succ_mul]; omega
    have fac := Nat.choose_mul_factorial_mul_factorial cy
    have plus : (b+1)*y-y=b*y := by rw [Nat.succ_mul]; omega
    rw [plus] at fac
    have nz := (Nat.choose_pos cy).ne'
    have cf := congrArg (fun z : ℕ => z.factorization p) fac
    simp only [Nat.factorization_mul (Nat.mul_ne_zero nz y.factorial_ne_zero) (b*y).factorial_ne_zero,
      Nat.factorization_mul nz y.factorial_ne_zero,Finsupp.add_apply] at cf
    have limit : (((b+1)*y).choose y).factorization p ≤ Nat.log p N :=
      Nat.factorization_choose_le_log.trans (Nat.log_mono_right bound)
    have back := ih inc
    rw [Nat.succ_mul b (_+_)]
    omega

/-- Counting the large-prime terms of a factorial by comparison with factorials of shorter blocks. -/
theorem block_count_bound (b y N : ℕ) (eq : b*y=N) (hn : 0<N) :
    N.factorial ≤ y^N * N^(b*(smallPrimes y).card+(largeTerms N y).card) := by
  classical
  let S := smallPrimes y
  let L := largeTerms N y
  let F := (Icc 1 N) \ L
  let D := ∏ s ∈ F, s
  let K := ∏ s ∈ L, s
  let V := ∏ p ∈ S, p^(Nat.log p N)
  have ds (s : ℕ) (h : s ∈ F) := Finset.mem_Icc.mp (Finset.mem_sdiff.mp h).1
  have ls (s : ℕ) (h : s ∈ L) := Finset.mem_Icc.mp (Finset.mem_filter.mp h).1
  have dz : D ≠ 0 := (Finset.prod_pos (fun s hs => (ds s hs).1)).ne'
  have vz : V ≠ 0 := (Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _)).ne'
  have split : D*K=N.factorial := by
    rw [show D*K=∏ s ∈ Icc 1 N, s from Finset.prod_sdiff (Finset.filter_subset _ _) ]
    exact facprod _
  have dn : D ∣ N.factorial := ⟨K,split.symm⟩
  have db : D ∣ (y.factorial*V)^b := by
    apply (Nat.factorization_le_iff_dvd dz (pow_ne_zero _ (Nat.mul_ne_zero y.factorial_ne_zero vz))).mp
    intro p
    by_cases pr : p.Prime
    · by_cases sm : p≤y
      · have mem : p∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),pr⟩
        have dv : p^(Nat.log p N) ∣ V := Finset.dvd_prod_of_mem _ mem
        have v := (pr.pow_dvd_iff_le_factorization vz).mp dv
        have cnt := block_val p y b N (le_of_eq eq)
        rw [eq] at cnt
        have le := (Nat.factorization_le_iff_dvd dz N.factorial_ne_zero).mpr dn p
        simp only [Nat.factorization_pow,Nat.factorization_mul y.factorial_ne_zero vz,Finsupp.smul_apply,
          Finsupp.add_apply,smul_eq_mul]
        exact (le.trans cnt).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left v _))
      · have nd : ¬ p ∣ D := by
          intro dvd
          obtain ⟨s,hs,sd⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp dvd
          exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hs).1,
            p,Nat.mem_primeFactors.mpr ⟨pr,sd,(show s ≠ 0 by have := (ds s hs).1; omega)⟩,by omega⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd nd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime D pr]
      exact Nat.zero_le _
  have vl : V ≤ N^S.card := by
    calc
      V ≤ ∏ _p ∈ S, N := Finset.prod_le_prod' (fun _ _ => Nat.pow_log_le_self _ hn.ne')
      _ = _ := by simp
  have kl : K ≤ N^L.card := by
    calc
      K ≤ ∏ _s ∈ L, N := Finset.prod_le_prod' (fun s hs => (ls s hs).2)
      _ = _ := by simp
  have yl : y.factorial ≤ y^y := by
    rw [← facprod]
    calc
      _ ≤ ∏ _s ∈ Icc 1 y, y := Finset.prod_le_prod' (fun s hs => (Finset.mem_Icc.mp hs).2)
      _ = _ := by simp
  have bound := Nat.mul_le_mul (Nat.le_of_dvd (pow_pos (Nat.mul_pos y.factorial_pos (Nat.pos_of_ne_zero vz)) _) db) kl
  rw [split] at bound
  apply bound.trans
  calc
    (y.factorial*V)^b * N^L.card ≤ (y^y*N^S.card)^b * N^L.card :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul yl vl) _)
    _ = y^N * N^(b*S.card+L.card) := by
      rw [mul_pow,← pow_mul,← pow_mul,show y*b=N by rw [mul_comm,eq],show S.card*b=b*S.card by ring,
        pow_add,mul_assoc]


private theorem prime_count (y : ℕ) (hy : 120 ≤ y) : 8*(smallPrimes y).card ≤ 3*y := by
  classical
  let T := range (y/6+1)
  have sub : smallPrimes y ⊆ ({2,3} : Finset ℕ) ∪ ((T.image (fun k => 6*k+1)) ∪ (T.image (fun k => 6*k+5))) := by
    intro p hp
    obtain ⟨le,pr⟩ := mem_filter.mp hp
    have bound := mem_range.mp le
    by_cases two : p=2
    · simp [two]
    by_cases three : p=3
    · simp [three]
    obtain ⟨odd,nd2⟩ := pr.odd_of_ne_two two
    have nd3 : ¬ 3 ∣ p := fun d => ((Nat.dvd_prime pr).mp d).elim (by omega) (by omega)
    have mod := Nat.mod_add_div p 6
    have k : p/6 ∈ T := mem_range.mpr (by omega)
    apply mem_union_right
    by_cases r : p%6=1
    · exact mem_union_left _ (mem_image.mpr ⟨p/6,k,by omega⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨p/6,k,by omega⟩)
  have card := (card_le_card sub).trans (card_union_le _ _)
  have c1 := card_union_le (T.image (fun k => 6*k+1)) (T.image (fun k => 6*k+5))
  have c2 : (T.image (fun k => 6*k+1)).card ≤ y/6+1 := (Finset.card_image_le).trans (by simp [T])
  have c3 : (T.image (fun k => 6*k+5)).card ≤ y/6+1 := (Finset.card_image_le).trans (by simp [T])
  have c4 : ({2,3} : Finset ℕ).card=2 := by decide
  omega

private theorem factorial_lower (d n : ℕ) : d^n ≤ (d+n).factorial := by
  induction n with
  | zero => simpa only [pow_zero,Nat.add_zero] using (show 1 ≤ d.factorial from Nat.factorial_pos d)
  | succ n ih =>
    rw [pow_succ,show d+(n+1)=(d+n)+1 by omega,Nat.factorial_succ,mul_comm (d+n+1)]
    exact Nat.mul_le_mul ih (by omega)

/-- For y twice a power of two and N half its square, more than N/64
integers up to N have a prime factor exceeding y. -/
theorem many_large (t b y N T : ℕ) (ht : 200≤t) (hb : b=2^t)
    (hy : y=2*b) (hn : N=b*y) (hT : 128*T=N) : 2*T < (largeTerms N y).card := by
  have bp : 0<b := by rw [hb]; positivity
  have y0 : 120≤y := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show 6≤t by omega)
    norm_num at h
    omega
  have np : 0<N := by rw [hn]; positivity
  by_contra! few
  have top := block_count_bound b y N hn.symm np
  have primeN := prime_count y y0
  have dN : 8*T+120*T=N := by omega
  have low := factorial_lower (8*T) (120*T)
  rw [dN] at low
  have expo : N=2^(2*t+1) := by rw [hn,hy,hb,show 2*t+1=t+t+1 by omega,pow_succ,pow_add]; ring
  have ypow : y=2^(t+1) := by rw [hy,hb,pow_succ]; ring
  have dpow : 8*T=2^(2*t-3) := by
    have ex : 2^(2*t+1)=2^(2*t-3)*16 := by
      rw [show 2*t+1=(2*t-3)+4 by omega,pow_add]; norm_num
    omega
  have big := low.trans top
  rw [dpow,ypow] at big
  rw [show N^(b*(smallPrimes (2^(t+1))).card+(largeTerms N (2^(t+1))).card) =
      (2^(2*t+1))^(b*(smallPrimes y).card+(largeTerms N y).card) by rw [← ypow,← expo]] at big
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add] at big
  have n := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp big
  have sub : (2*t-3)+3=2*t := by omega
  have bound : 8*(b*(smallPrimes y).card) ≤ 3*N := by
    have := Nat.mul_le_mul_left b primeN
    rw [hn]
    nlinarith only [this]
  have pbound : b*(smallPrimes y).card+(largeTerms N y).card ≤ 50*T := by omega
  have mult := Nat.mul_le_mul_left (2*t+1) pbound
  have posT : 0<T := by omega
  have strict : 44*T < 3*(t*T) := by nlinarith only [Nat.mul_le_mul_right T ht,posT]
  nlinarith only [n,mult,hT,congrArg (fun z : ℕ => z*(120*T)) sub,
    congrArg (fun z : ℕ => (t+1)*z) hT, strict, Nat.mul_le_mul_right T ht,posT]



/-- The large-prime T/4 hypothesis in this alternative reduction is false. -/
theorem not_large_prime_step :
    ¬ OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  classical
  intro allK
  obtain ⟨cut,hcut⟩ := allK 126
  let B := max 128 cut
  obtain ⟨time,late⟩ := hcut B (le_max_right _ _) 128 (by decide)
    (fun p _ hp => (Nat.le_of_dvd (by decide : 0<128) hp).trans (le_max_left _ _))
  let t := max 200 (max B time)
  have ht : 200≤t := le_max_left _ _
  have tb : B≤t := (le_max_left _ _).trans (le_max_right _ _)
  have tt : time≤t := (le_max_right _ _).trans (le_max_right _ _)
  let b := 2^t
  let y := 2*b
  let N := b*y
  let T := 2^(2*t-6)
  have tp : 0<T := by dsimp [T]; positivity
  have Bsmall : B ≤ y := by have := Nat.lt_two_pow_self (n := t); dsimp [y,b]; omega
  have start : time≤T := by
    have e : t≤2*t-6 := by omega
    exact tt.trans ((Nat.lt_two_pow_self (n := t)).le.trans (Nat.pow_le_pow_right (by decide) e))
  have mult : 128*T=N := by
    dsimp [T,N,y,b]
    calc
      128*2^(2*t-6) = 2^((2*t-6)+7) := by rw [pow_add]; ring
      _ = 2^(t+t+1) := by congr 1; omega
      _ = 2^t*(2*2^t) := by rw [pow_succ,pow_add]; ring
  have square : y*y=2*N := by dsimp [N,y]; ring
  let G := (range (128*T)).filter fun s =>
    128 ≤ s%128+126+1 ∧ ∃ p ∈ s.primeFactors, B<p ∧ Nat.sqrt (128*T)<p ∧ 2*(s/p)<p
  have smallG : 4*G.card ≤ T := late T start
  let Z := (range T).image (fun k => 128*(k+1))
  have coverage : largeTerms N y ⊆ Z ∪ G := by
    intro s hs
    obtain ⟨lim,⟨p,pm,big⟩⟩ := mem_filter.mp hs
    obtain ⟨sl,sn⟩ := mem_Icc.mp lim
    by_cases r : s%128=0
    · apply mem_union_left
      exact mem_image.mpr ⟨s/128-1,mem_range.mpr (by omega),by omega⟩
    · apply mem_union_right
      have pos := (Nat.mem_primeFactors.mp pm).1.pos
      have sq : 2*N < p*p := by
        rw [← square]
        exact Nat.mul_self_lt_mul_self big
      have root : Nat.sqrt (128*T)<p := by
        rw [mult]
        exact Nat.sqrt_lt'.mpr (by nlinarith only [sq])
      have digits : 2*(s/p)<p := by
        by_contra! high
        have h1 := Nat.mul_le_mul_right p high
        have h2 := Nat.div_mul_le_self s p
        nlinarith only [h1,h2,sn,sq]
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,
        p,pm,lt_of_le_of_lt Bsmall big,root,digits⟩
  have z : Z.card ≤ T := Finset.card_image_le.trans (by simp)
  have covered := (card_le_card coverage).trans (card_union_le _ _)
  have many := many_large t b y N T ht rfl rfl rfl mult
  omega

end LargePrimeObstruction

#print axioms LargePrimeObstruction.not_large_prime_step

