import Completion
import Mathlib.Data.Int.Sqrt
import Mathlib.RingTheory.Coprime.Lemmas

namespace ChebyshevFive

/-- Reduce the two linear congruences on the final product to a single
residue. The checker validates this representative before using it. -/
def pairResidue (A N M : ℤ) : ℤ :=
  let h := Int.gcdA N M % M
  h + M * (((1-A*h)*Int.gcdA (A*M) N) % N)

def nonsquare (z : ℤ) : Bool := decide (Int.sqrt z * Int.sqrt z ≠ z)

def rejectProduct (A N W : ℤ) : Bool :=
  let T := (1-A*W)/N
  nonsquare (T^2-4*W) && nonsquare (T^2+4*W)

def pairCheck (A N M lo hi : ℤ) : Bool :=
  if hi<lo ∨ Int.gcd N M≠1 then true else
  let R := pairResidue A N M
  let step := N*M
  decide (0≤R ∧ R<step ∧ N ∣ A*R-1 ∧ M ∣ N*R-1) &&
    (List.range ((hi/step).toNat+1)).all fun k =>
      let W := R+step*k
      decide (W<lo ∨ hi<W) || rejectProduct A N W

private theorem test_square {x z : ℤ} (eq : x*x=z) : nonsquare z = false := by
  simp [nonsquare,(Int.exists_mul_self z).mp ⟨x,eq⟩]

private theorem accept_product {A N u v d e : ℤ} (hN : 0<N)
    (h : A*(u*v)+N*(d*v+e*u)=1) (hd : d=1 ∨ d= -1) (he : e=1 ∨ e= -1) :
    rejectProduct A N (u*v) = false := by
  have quotient : (1-A*(u*v))/N=d*v+e*u := by
    rw [show 1-A*(u*v)=(d*v+e*u)*N by linarith only [h],Int.mul_ediv_cancel _ hN.ne']
  simp only [rejectProduct,quotient]
  rcases hd with rfl|rfl <;> rcases he with rfl|rfl
  · rw [test_square (x := v-u) (by ring)]; rfl
  · apply Bool.and_eq_false_iff.mpr (Or.inr (test_square (x := v+u) (by ring)))
  · apply Bool.and_eq_false_iff.mpr (Or.inr (test_square (x := v+u) (by ring)))
  · rw [test_square (x := v-u) (by ring)]; rfl

/-- Every admissible final pair occurs in the tested residue class and
has a square discriminant for one of the two possible sign products. -/
theorem pairCheck_sound {A N M lo hi u v d e : ℤ} (cert : pairCheck A N M lo hi)
    (hN : 0<N) (hM : 0<M) (hlo : lo≤u*v) (hhi : u*v≤hi) (pos : 0≤u*v)
    (eq : A*(u*v)+N*(d*v+e*u)=1) (divM : M ∣ N*(u*v)-1)
    (hd : d=1 ∨ d= -1) (he : e=1 ∨ e= -1) : False := by
  let W := u*v
  let R := pairResidue A N M
  let step := N*M
  have cNA : IsCoprime N A := ⟨d*v+e*u,W,by dsimp [W]; linarith only [eq]⟩
  obtain ⟨m,hm⟩ := divM
  have cNM : IsCoprime N M := ⟨W,-m,by dsimp [W]; linarith only [hm]⟩
  have gcd := Int.isCoprime_iff_gcd_eq_one.mp cNM
  rw [pairCheck,if_neg (not_or.mpr ⟨not_lt.mpr (hlo.trans hhi),not_not.mpr gcd⟩)] at cert
  simp only [Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨r0,rmax,dn,dm⟩,all⟩ := cert
  have dwN : N ∣ A*W-1 := ⟨-(d*v+e*u),by dsimp [W]; linarith only [eq]⟩
  have dn' : N ∣ W-R := by
    apply cNA.dvd_of_dvd_mul_left
    convert dvd_sub dwN dn using 1
    dsimp [R]; ring
  have dm' : M ∣ W-R := by
    apply cNM.symm.dvd_of_dvd_mul_left
    have dwM : M ∣ N*W-1 := ⟨m,hm⟩
    convert dvd_sub dwM dm using 1
    dsimp [R]; ring
  obtain ⟨k,hk⟩ := cNM.mul_dvd dn' dm'
  have sPos : 0<step := mul_pos hN hM
  change W-R=step*k at hk
  change 0≤R at r0
  change R<step at rmax
  have k0 : 0≤k := by
    by_contra! neg
    have := mul_le_mul_of_nonneg_left (show k≤ -1 by omega) sPos.le
    change 0≤W at pos
    omega
  have khi : k ≤ hi/step := (Int.le_ediv_iff_mul_le sPos).mpr (by
    change W≤hi at hhi
    rw [mul_comm]; omega)
  have kmem : k.toNat ∈ List.range ((hi/step).toNat+1) := List.mem_range.mpr (by omega)
  have row := List.all_eq_true.mp all k.toNat kmem
  have ident : R+step*(k.toNat:ℤ)=W := by rw [Int.toNat_of_nonneg k0]; omega
  change (decide (R+step*(k.toNat:ℤ)<lo ∨ hi<R+step*(k.toNat:ℤ)) ||
    rejectProduct A N (R+step*(k.toNat:ℤ))) = true at row
  rw [ident] at row
  change lo≤W at hlo
  change W≤hi at hhi
  simp [not_lt.mpr hlo,not_lt.mpr hhi,W,accept_product hN eq hd he] at row

end ChebyshevFive
