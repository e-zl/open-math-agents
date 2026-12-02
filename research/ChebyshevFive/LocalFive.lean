import FiveSmall

namespace ChebyshevFive

private theorem local_piece {p C e R : ℤ} (h : Local p C e) : p ∣ e*C+p*R-1 := by
  obtain ⟨k,hk⟩ := h.2.2.2
  rcases h.1 with hs|hs
  · use k+R
    rw [hs] at hk ⊢
    linarith only [hk]
  · use R-k
    rw [hs] at hk ⊢
    linarith only [hk]

private theorem cop {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (h : a<b) :
    IsCoprime (a:ℤ) (b:ℤ) :=
  (ha.coprime_iff_not_dvd.mpr (fun d => h.ne ((Nat.prime_dvd_prime_iff_eq ha hb).mp d))).isCoprime

private theorem signed_exact {p s t u v : ℕ} {a b c d e : ℤ}
    (hp : p.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime) (hv : v.Prime) (hmin : 5≤p)
    (hps : p<s) (hst : s<t) (htu : t<u) (huv : u<v)
    (lp : Local p ((s:ℤ)*t*u*v) a) (ls : Local s ((p:ℤ)*t*u*v) b)
    (lt : Local t ((p:ℤ)*s*u*v) c) (lu : Local u ((p:ℤ)*s*t*v) d)
    (lv : Local v ((p:ℤ)*s*t*u) e) : S [(p,a),(s,b),(t,c),(u,d),(v,e)]=1 := by
  let X := S [((p:ℤ),a),(s,b),(t,c),(u,d),(v,e)]
  let N := (p:ℤ)*s*t*u*v
  have dp : (p:ℤ) ∣ X-1 := by
    convert local_piece (R := b*(t:ℤ)*(u:ℤ)*(v:ℤ) + c*(s:ℤ)*(u:ℤ)*(v:ℤ) + d*(s:ℤ)*(t:ℤ)*(v:ℤ) + e*(s:ℤ)*(t:ℤ)*(u:ℤ)) lp using 1; simp [X,S,P]; ring
  have ds : (s:ℤ) ∣ X-1 := by
    convert local_piece (R := a*(t:ℤ)*(u:ℤ)*(v:ℤ) + c*(p:ℤ)*(u:ℤ)*(v:ℤ) + d*(p:ℤ)*(t:ℤ)*(v:ℤ) + e*(p:ℤ)*(t:ℤ)*(u:ℤ)) ls using 1; simp [X,S,P]; ring
  have dt : (t:ℤ) ∣ X-1 := by
    convert local_piece (R := a*(s:ℤ)*(u:ℤ)*(v:ℤ) + b*(p:ℤ)*(u:ℤ)*(v:ℤ) + d*(p:ℤ)*(s:ℤ)*(v:ℤ) + e*(p:ℤ)*(s:ℤ)*(u:ℤ)) lt using 1; simp [X,S,P]; ring
  have du : (u:ℤ) ∣ X-1 := by
    convert local_piece (R := a*(s:ℤ)*(t:ℤ)*(v:ℤ) + b*(p:ℤ)*(t:ℤ)*(v:ℤ) + c*(p:ℤ)*(s:ℤ)*(v:ℤ) + e*(p:ℤ)*(s:ℤ)*(t:ℤ)) lu using 1; simp [X,S,P]; ring
  have dv : (v:ℤ) ∣ X-1 := by
    convert local_piece (R := a*(s:ℤ)*(t:ℤ)*(u:ℤ) + b*(p:ℤ)*(t:ℤ)*(u:ℤ) + c*(p:ℤ)*(s:ℤ)*(u:ℤ) + d*(p:ℤ)*(s:ℤ)*(t:ℤ)) lv using 1; simp [X,S,P]; ring
  have dprod := (cop hp hs hps).mul_dvd dp ds
  have copt : IsCoprime ((p:ℤ)*(s:ℤ)) (t:ℤ) := by
    simp only [IsCoprime.mul_left_iff]
    repeat' apply And.intro
    all_goals apply cop <;> first | assumption | omega
  have dprod := copt.mul_dvd dprod dt
  have copu : IsCoprime ((p:ℤ)*(s:ℤ)*(t:ℤ)) (u:ℤ) := by
    simp only [IsCoprime.mul_left_iff]
    repeat' apply And.intro
    all_goals apply cop <;> first | assumption | omega
  have dprod := copu.mul_dvd dprod du
  have copv : IsCoprime ((p:ℤ)*(s:ℤ)*(t:ℤ)*(u:ℤ)) (v:ℤ) := by
    simp only [IsCoprime.mul_left_iff]
    repeat' apply And.intro
    all_goals apply cop <;> first | assumption | omega
  have dprod := copv.mul_dvd dprod dv
  have divides : N ∣ X-1 := dprod
  let tail : List (ℤ×ℤ) := [(s,b),(t,c),(u,d),(v,e)]
  have sign1 {x C f : ℤ} (h : Local x C f) : |f|=1 := by
    rcases h.1 with he|he <;> rw [he] <;> decide
  have a1 := sign1 lp
  have b1 := sign1 ls
  have c1 := sign1 lt
  have d1 := sign1 lu
  have e1 := sign1 lv
  have s6 : (6:ℤ) ≤ s := by omega
  have tsh : ∀ k∈tail, (6:ℤ)≤k.1 ∧ |k.2|≤1 := by
    intro k hk
    simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> dsimp <;> exact ⟨by omega, by omega⟩
  have tailPos := prod_pos tail (fun k hk => by have := (tsh k hk).1; omega)
  have tailBound := suffix_bound (by decide : (1:ℤ)≤6) tail tsh
  have len : (tail.length:ℤ)=4 := rfl
  rw [len] at tailBound
  have p5 : (5:ℤ)≤p := by omega
  have tri : |X| ≤ P tail+(p:ℤ)*|S tail| := by
    change |a*P tail+(p:ℤ)*S tail| ≤ _
    simpa [abs_mul,a1,abs_of_pos tailPos] using abs_add_le (a*P tail) ((p:ℤ)*S tail)
  have scale := mul_le_mul_of_nonneg_left tailBound (show (0:ℤ)≤p by omega)
  have pLarge := mul_le_mul_of_nonneg_right p5 tailPos.le
  have nEq : N = (p:ℤ)*P tail := by simp [N,tail,P]; ring
  have bound : |X| *30 ≤ 26*N := by rw [nEq]; nlinarith only [tri,scale,pLarge]
  have nBig : 10 < N := by
    dsimp [N]
    have A : (30:ℤ) ≤ (p:ℤ)*s := mul_le_mul p5 s6 (by decide) (by omega)
    have B : 1≤(t:ℤ) := by omega
    have C : 1≤(u:ℤ) := by omega
    have D : 1≤(v:ℤ) := by omega
    nlinarith only [mul_le_mul (mul_le_mul (mul_le_mul A B (by decide) (by positivity)) C (by decide) (by positivity)) D (by decide) (by positivity)]
  have ltN : |X|+1 < N := by omega
  change X=1
  by_contra! bad
  by_cases pos : 0<X-1
  · have := Int.le_of_dvd pos divides
    have := le_abs_self X
    omega
  · have dv := dvd_neg.mpr divides
    have := Int.le_of_dvd (by omega : 0< -(X-1)) dv
    have := neg_le_abs X
    omega

/-- A certificate rules out the original local alternatives at every factor
for any size of the remaining four primes. -/
theorem no_local_five {p s t u v : ℕ} {a b c d e : ℤ} (checked : checkFive p)
    (hp : p.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime) (hv : v.Prime) (hmin : 5≤p)
    (hps : p<s) (hst : s<t) (htu : t<u) (huv : u<v)
    (lp : Local p ((s:ℤ)*t*u*v) a) (ls : Local s ((p:ℤ)*t*u*v) b)
    (lt : Local t ((p:ℤ)*s*u*v) c) (lu : Local u ((p:ℤ)*s*t*v) d)
    (lv : Local v ((p:ℤ)*s*t*u) e) : False := by
  have exactSum := signed_exact hp hs ht hu hv hmin hps hst htu huv lp ls lt lu lv
  have mem {x C e : ℤ} (h : Local x C e) : e∈signs := by simpa [signs] using h.1
  apply checkFive_sound checked (by omega) hs ht hps hst htu huv (mem lp) (mem ls)
    (mem lt) (mem lu) (mem lv) exactSum
  exact ⟨by convert lp.2.1 using 1; ring,by convert ls.2.1 using 1; ring,
    by convert lt.2.1 using 1; ring,by convert lu.2.1 using 1; ring,
    by convert lv.2.1 using 1; ring⟩

end ChebyshevFive
