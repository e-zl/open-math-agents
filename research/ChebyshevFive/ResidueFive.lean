import ResiduePairs
import Original

namespace ChebyshevFive

def prefixModulus (p s t : ℕ) (a b c : ℤ) : ℤ :=
  lcm (lcm ((p:ℤ)-a) ((s:ℤ)-b)) ((t:ℤ)-c)

def residueU (p s t : ℕ) (a b c : ℤ) : Bool :=
  let A : ℤ := a*s*t+b*p*t+c*p*s
  let N := p*s*t
  let U := min (N-1) ((2*p*s*t+1)/A.natAbs)
  let V := min N (1+Nat.sqrt (N*U+1))
  let M := prefixModulus p s t a b c
  decide (0<A.natAbs) && (decide (U≤t) || (decide (0<M) &&
    pairCheck A N M ((t+1:ℕ)*(t+2):ℕ) (U*V:ℕ)))

def residueT (p s : ℕ) (a b : ℤ) : Bool :=
  let A := (a*s+b*p).natAbs
  decide (0<A) && block s ((3*p*s+1)/A)
    (fun t => decide (¬t.Prime) || signs.all fun c => residueU p s t a b c)

def checkResidues (p : ℕ) : Bool :=
  signs.all fun a => block p (4*p+1) fun s =>
    decide (¬s.Prime) || signs.all fun b => residueT p s a b

theorem no_five_residues {p s t u v : ℕ} (cert : checkResidues p)
    (hp : p.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime) (hv : v.Prime)
    (hmin : 5≤p) (hps : p<s) (hst : s<t) (htu : t<u) (huv : u<v) : ¬ Pass (p*s*t*u*v) := by
  intro test
  obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he⟩ := signs_of_pass hp hs ht hu hv hmin hps hst htu huv test
  have signed := signed_exact hp hs ht hu hv hmin hps hst htu huv ha hb hc hd he
  have mem {x C f : ℤ} (h : Local x C f) : f∈signs := by simpa [signs] using h.1
  obtain ⟨smax,tlim,ulim⟩ := prefix_limits (by omega : 2≤p) hps hst htu huv
    (mem ha) (mem hb) (mem hc) (mem hd) (mem he) signed
  have atS := in_block (List.all_eq_true.mp cert _ (mem ha)) hps smax
  have atT := List.all_eq_true.mp (show signs.all (residueT p s a) by simpa [hs] using atS) _ (mem hb)
  simp only [residueT,Bool.and_eq_true,decide_eq_true_eq] at atT
  have row := in_block atT.2 hst ((Nat.le_div_iff_mul_le atT.1).mpr (by simpa [Nat.mul_comm] using tlim))
  have atU := List.all_eq_true.mp (show signs.all (residueU p s t a b) by simpa [ht] using row) _ (mem hc)
  let N := p*s*t
  let A : ℤ := a*s*t+b*p*t+c*p*s
  let U := min (N-1) ((2*p*s*t+1)/A.natAbs)
  let V := min N (1+Nat.sqrt (N*U+1))
  let M := prefixModulus p s t a b c
  have Nbig : 1 < (N:ℤ) := by
    exact_mod_cast (show 1<p*s*t from one_lt_mul (one_lt_mul hp.one_lt.le hs.one_lt).le ht.one_lt)
  have lv : Local v ((N:ℤ)*u) e := by simpa [N] using he
  obtain ⟨vmax,vsq⟩ := largest_bound (N:=(N:ℤ)) Nbig (by omega) (by omega) lv
  have vN : v≤N := by exact_mod_cast vmax
  change (decide (0<A.natAbs) && (decide (U≤t) || (decide (0<M) &&
    pairCheck A N M ((t+1)*(t+2):ℕ) (U*V:ℕ)))) = true at atU
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at atU
  have uU : u≤U := le_min (by omega)
    ((Nat.le_div_iff_mul_le atU.1).mpr (by simpa [Nat.mul_comm] using ulim))
  have lower : 0≤(v:ℤ)-1 := by omega
  have vsqN : (v-1)^2≤N*U+1 := by
    have monotone := Nat.mul_le_mul_left N uU
    have translated : (N:ℤ)*u≤(N:ℤ)*U := by exact_mod_cast monotone
    have cast : ((v-1:ℕ):ℤ)=(v:ℤ)-1 := by omega
    rw [←Nat.cast_le (α := ℤ)]
    push_cast [cast]
    nlinarith only [lower,vsq,translated]
  have vV : v≤V := le_min vN (by
    have := Nat.le_sqrt'.mpr vsqN
    omega)
  obtain bad|⟨mpos,certPair⟩ := atU.2
  · omega
  have eq : A*((u:ℤ)*v)+(N:ℤ)*(d*v+e*u)=1 := by
    simp only [S,P,mul_one,mul_zero,add_zero] at signed
    dsimp [A,N]
    linarith only [signed]
  have divM : M ∣ (N:ℤ)*((u:ℤ)*v)-1 := by
    change lcm (lcm ((p:ℤ)-a) ((s:ℤ)-b)) ((t:ℤ)-c) ∣ (p:ℤ)*s*t*(u*v)-1
    apply lcm_dvd
    · apply lcm_dvd
      · exact (show (p:ℤ)*((s:ℤ)*t*u*v)-1=(p:ℤ)*s*t*(u*v)-1 by ring) ▸ ha.2.1
      · exact (show (s:ℤ)*((p:ℤ)*t*u*v)-1=(p:ℤ)*s*t*(u*v)-1 by ring) ▸ hb.2.1
    · exact (show (t:ℤ)*((p:ℤ)*s*u*v)-1=(p:ℤ)*s*t*(u*v)-1 by ring) ▸ hc.2.1
  apply pairCheck_sound certPair (by omega) mpos _ _ (by positivity) eq divM hd.1 he.1
  · exact_mod_cast (Nat.mul_le_mul (by omega : t+1≤u) (by omega : t+2≤v))
  · exact_mod_cast (Nat.mul_le_mul uU vV)

end ChebyshevFive
