import Completion

namespace ChebyshevFive

def signs : List ℤ := [1,-1]

def block (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range' (lo+1) (hi-lo)).all f

theorem in_block {lo hi x : ℕ} {f : ℕ → Bool} (h : block lo hi f)
    (hx : lo<x) (up : x≤hi) : f x := by
  apply List.all_eq_true.mp h x
  exact List.mem_range'_1.mpr ⟨by omega,by omega⟩

/-- The final prime is recovered by exact division. Test only the local
divisibility that is needed here; the earlier cofactor identity is explicit. -/
def finish (p s t u : ℕ) (a b c d e : ℤ) : Bool :=
  let N : ℤ := (p:ℤ)*s*t
  let A : ℤ := a*s*t + b*p*t + c*p*s
  let D := A*u+d*N
  let F := 1-e*N*u
  let v := F/D
  let n := N*u*v
  decide (D=0 ∨ D*v≠F ∨ v≤u ∨
    ¬((p:ℤ)-a ∣ n-1 ∧ (s:ℤ)-b ∣ n-1 ∧ (t:ℤ)-c ∣ n-1 ∧ (u:ℤ)-d ∣ n-1 ∧ v-e ∣ n-1))

def checkU (p s t : ℕ) (a b c : ℤ) : Bool :=
  let A := (a*s*t + b*p*t + c*p*s).natAbs
  decide (0<A) && block t ((2*p*s*t+1)/A)
    (fun u => signs.all fun d => signs.all fun e => finish p s t u a b c d e)

def checkT (p s : ℕ) (a b : ℤ) : Bool :=
  let A := (a*s+b*p).natAbs
  decide (0<A) && block s ((3*p*s+1)/A)
    (fun t => decide (¬t.Prime) || signs.all fun c => checkU p s t a b c)

def checkFive (p : ℕ) : Bool := signs.all fun a =>
  block p (4*p+1) fun s => decide (¬s.Prime) || signs.all fun b => checkT p s a b

private theorem bound_pre (pre tail : List (ℤ × ℤ)) (x e : ℤ)
    (hp : ∀ a∈pre, 1≤a.1) (hx : 1≤x) (hs : ∀ a∈(x,e)::tail, x≤a.1 ∧ |a.2|≤1)
    (h : S (pre++(x,e)::tail)=1) :
    |S pre| * x ≤ ((tail.length:ℤ)+1)*P pre+1 := next_bound pre x e tail hp hx hs h

private theorem abs_sign {x : ℤ} (h : x∈signs) : |x|=1 := by
  simp [signs] at h
  rcases h with rfl|rfl <;> decide

/-- Bounds on the second, third and fourth factors, shared by the direct
and residue-class checks. -/
theorem prefix_limits {p s t u v : ℕ} {a b c d e : ℤ} (hp : 2≤p)
    (hps : p<s) (hst : s<t) (htu : t<u) (huv : u<v)
    (ha : a∈signs) (hb : b∈signs) (hc : c∈signs) (hd : d∈signs) (he : e∈signs)
    (eq : S [(p,a),(s,b),(t,c),(u,d),(v,e)]=1) :
    s≤4*p+1 ∧ (a*s+b*p).natAbs*t≤3*p*s+1 ∧
    (a*s*t+b*p*t+c*p*s).natAbs*u≤2*p*s*t+1 := by
  have a1 := abs_sign ha
  have b1 := abs_sign hb
  have c1 := abs_sign hc
  have d1 := abs_sign hd
  have e1 := abs_sign he
  have i1 : 1 ≤ (p:ℤ) := by omega
  have i2 : (p:ℤ) ≤ s := by omega
  have i3 : (s:ℤ) ≤ t := by omega
  have i4 : (t:ℤ) ≤ u := by omega
  have i5 : (u:ℤ) ≤ v := by omega
  have all_signs (lo : ℤ) (k : ℤ × ℤ) (mem : k∈[((p:ℤ),a),((s:ℤ),b),((t:ℤ),c),((u:ℤ),d),((v:ℤ),e)])
      (le : lo≤k.1) : lo≤k.1 ∧ |k.2|≤1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> exact ⟨le,by dsimp; omega⟩
  have Z1 := bound_pre [(p,a)] [(t,c),(u,d),(v,e)] s b (by simp [i1]) (by omega) (by
    intro k hk
    apply all_signs _ k (by simp_all)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> dsimp <;> omega) eq
  have Z2 := bound_pre [(p,a),(s,b)] [(u,d),(v,e)] t c (by simp; omega) (by omega) (by
    intro k hk
    apply all_signs _ k (by simp_all)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl <;> dsimp <;> omega) eq
  have Z3 := bound_pre [(p,a),(s,b),(t,c)] [(v,e)] u d (by simp; omega) (by omega) (by
    intro k hk
    apply all_signs _ k (by simp_all)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl <;> dsimp <;> omega) eq
  simp [S,P,a1] at Z1
  simp [S,P] at Z2 Z3
  have smax : s ≤ 4*p+1 := by omega
  let A2 : ℤ := a*s+b*p
  have tlim : A2.natAbs*t ≤ 3*p*s+1 := by
    rw [← Nat.cast_le (α := ℤ)]
    push_cast
    dsimp [A2]
    rw [mul_comm b (p:ℤ),mul_assoc (3:ℤ) (p:ℤ) (s:ℤ)]
    exact Z2
  let A3 : ℤ := a*s*t+b*p*t+c*p*s
  have ulim : A3.natAbs*u ≤ 2*p*s*t+1 := by
    rw [← Nat.cast_le (α := ℤ)]
    push_cast
    dsimp [A3]
    rw [show a*(s:ℤ)*t+b*p*t+c*p*s = a*(s*t)+(p:ℤ)*(b*t+s*c) by ring,
      show (2:ℤ)*p*s*t+1 = 2*(p*(s*t))+1 by ring]
    exact Z3
  exact ⟨smax,tlim,ulim⟩

theorem checkFive_sound {p s t u v : ℕ} {a b c d e : ℤ} (cert : checkFive p)
    (hp : 2≤p) (hs : s.Prime) (ht : t.Prime)
    (hps : p<s) (hst : s<t) (htu : t<u) (huv : u<v)
    (ha : a∈signs) (hb : b∈signs) (hc : c∈signs) (hd : d∈signs) (he : e∈signs)
    (eq : S [(p,a),(s,b),(t,c),(u,d),(v,e)]=1) :
    ¬((p:ℤ)-a ∣ (p:ℤ)*s*t*u*v-1 ∧ (s:ℤ)-b ∣ (p:ℤ)*s*t*u*v-1 ∧
      (t:ℤ)-c ∣ (p:ℤ)*s*t*u*v-1 ∧ (u:ℤ)-d ∣ (p:ℤ)*s*t*u*v-1 ∧
      (v:ℤ)-e ∣ (p:ℤ)*s*t*u*v-1) := by
  intro localTests
  obtain ⟨smax,tlim,ulim⟩ := prefix_limits hp hps hst htu huv ha hb hc hd he eq
  have atS := in_block (List.all_eq_true.mp cert _ ha) hps smax
  have atT := List.all_eq_true.mp (show signs.all (checkT p s a) by simpa [hs] using atS) _ hb
  simp only [checkT,Bool.and_eq_true,decide_eq_true_eq] at atT
  have atV := in_block atT.2 hst ((Nat.le_div_iff_mul_le atT.1).mpr (by simpa [Nat.mul_comm] using tlim))
  have ok3 := List.all_eq_true.mp (show signs.all (checkU p s t a b) by simpa [ht] using atV) _ hc
  simp only [checkU,Bool.and_eq_true,decide_eq_true_eq] at ok3
  let A3 : ℤ := a*s*t+b*p*t+c*p*s
  have ok4 := in_block ok3.2 htu ((Nat.le_div_iff_mul_le ok3.1).mpr (by simpa [Nat.mul_comm] using ulim))
  have fin := List.all_eq_true.mp (List.all_eq_true.mp ok4 _ hd) _ he
  let N : ℤ := (p:ℤ)*s*t
  let D := A3*u+d*N
  let F := 1-e*N*u
  have hEq : D*v=F := by
    dsimp [D,A3,N,F]
    simp only [S,P,mul_one,mul_zero,add_zero] at eq
    linarith only [eq]
  have nz : D≠0 := by
    intro zero
    dsimp [F,N] at hEq
    rw [zero,zero_mul] at hEq
    have big : 1 < (p:ℤ)*s*t*u := by
      have h1 : 1 < (p:ℤ) := by omega
      have h2 : 1 < (s:ℤ) := by omega
      have h3 : 1 < (t:ℤ) := by omega
      have h4 : 1 < (u:ℤ) := by omega
      exact one_lt_mul (one_lt_mul (one_lt_mul h1.le h2).le h3).le h4
    simp [signs] at he
    rcases he with rfl|rfl <;> nlinarith only [big,hEq]
  have quot : F/D=v := by rw [←hEq,mul_comm,Int.mul_ediv_cancel _ nz]
  change decide (D=0 ∨ D*(F/D)≠F ∨ F/D≤u ∨
    ¬((p:ℤ)-a ∣ N*u*(F/D)-1 ∧ (s:ℤ)-b ∣ N*u*(F/D)-1 ∧
       (t:ℤ)-c ∣ N*u*(F/D)-1 ∧ (u:ℤ)-d ∣ N*u*(F/D)-1 ∧ F/D-e ∣ N*u*(F/D)-1)) = true at fin
  rw [quot] at fin
  simp [nz,hEq,show ¬(v:ℤ)≤u by omega,N,localTests] at fin

end ChebyshevFive
