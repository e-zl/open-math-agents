import ResidueFive

namespace ChebyshevFive

/-- A block fixes the two signs before checking the possible second primes. -/
def signedBlock (p : ℕ) (a b : ℤ) (lo hi : ℕ) : Bool :=
  block lo hi fun s => decide (¬s.Prime) || residueT p s a b

theorem join_blocks {lo mid hi : ℕ} {f : ℕ → Bool} (left : block lo mid f) (right : block mid hi f) :
    block lo hi f := by
  apply List.all_eq_true.mpr
  intro x hx
  rcases List.mem_range'_1.mp hx with ⟨hxlo,hxhi⟩
  by_cases le : x ≤ mid
  · exact in_block left (by omega) le
  · exact in_block right (by omega) (by omega)

def thirdBlock (p s : ℕ) (a b : ℤ) (lo hi : ℕ) : Bool :=
  block lo hi fun t => decide (¬t.Prime) || signs.all fun c => residueU p s t a b c

theorem finish_third {p s : ℕ} {a b : ℤ} (nz : 0<(a*s+b*p).natAbs)
    (h : thirdBlock p s a b s ((3*p*s+1)/(a*s+b*p).natAbs)) : residueT p s a b := by
  simp only [residueT,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨nz,h⟩

theorem single_second {p s : ℕ} {a b : ℤ} (h : residueT p (s+1) a b) :
    signedBlock p a b s (s+1) := by
  apply List.all_eq_true.mpr
  intro x hx
  rcases List.mem_range'_1.mp hx with ⟨lo,hi⟩
  have same : x=s+1 := by omega
  subst x
  simp [h]

theorem assemble_signs (p : ℕ)
    (pp : signedBlock p 1 1 p (4*p+1)) (pm : signedBlock p 1 (-1) p (4*p+1))
    (mp : signedBlock p (-1) 1 p (4*p+1)) (mm : signedBlock p (-1) (-1) p (4*p+1)) :
    checkResidues p := by
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro s hs
  by_cases prime : s.Prime
  · simp only [prime,not_true_eq_false,decide_false,Bool.false_or]
    apply List.all_eq_true.mpr
    intro b hb
    simp [signs] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · simpa [prime] using List.all_eq_true.mp pp s hs
    · simpa [prime] using List.all_eq_true.mp pm s hs
    · simpa [prime] using List.all_eq_true.mp mp s hs
    · simpa [prime] using List.all_eq_true.mp mm s hs
  · simp [prime]

end ChebyshevFive
