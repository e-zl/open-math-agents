import LeastInClasses

namespace A261625Research

-- For a prime modulus, count residue classes of the input at which the
-- two different linear polynomials can both have prime values exceeding s.
theorem two_linear_survivors (s : ℕ) [Fact s.Prime] {u v : ZMod s}
    (hu : u ≠ 0) (hv : v ≠ 0) (hne : u ≠ v) :
    (Finset.univ.filter (fun x : ZMod s => u*x+1 ≠ 0 ∧ v*x+1 ≠ 0)).card + 2 = s := by
  classical
  have root {c : ZMod s} (h : c ≠ 0) (x : ZMod s) : c*x+1=0 ↔ x= -c⁻¹ := by
    constructor
    · intro eq
      have cm : c*x=c*(-c⁻¹) := by rw [mul_neg,mul_inv_cancel₀ h]; linear_combination eq
      exact mul_left_cancel₀ h cm
    · rintro rfl
      simp [h]
  have distinct : -u⁻¹ ≠ -v⁻¹ := by simpa using hne
  let t := Finset.univ.erase (-u⁻¹)
  have eq : Finset.univ.filter (fun x : ZMod s => u*x+1 ≠ 0 ∧ v*x+1 ≠ 0) = t.erase (-v⁻¹) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,t,and_true]
    exact ⟨fun h => ⟨(not_congr (root hv x)).mp h.2,(not_congr (root hu x)).mp h.1⟩,
      fun h => ⟨(not_congr (root hu x)).mpr h.2,(not_congr (root hv x)).mpr h.1⟩⟩
  have c1 := Finset.card_erase_add_one (s:=Finset.univ) (Finset.mem_univ (-u⁻¹))
  have hmem : -v⁻¹ ∈ t := Finset.mem_erase.mpr ⟨Ne.symm distinct,Finset.mem_univ _⟩
  have c2 := Finset.card_erase_add_one hmem
  have all : (Finset.univ : Finset (ZMod s)).card=s := by simp
  rw [eq]
  change t.card+1=(Finset.univ : Finset (ZMod s)).card at c1
  omega

theorem one_linear_survivors (s : ℕ) [Fact s.Prime] {u : ZMod s} (hu : u ≠ 0) :
    (Finset.univ.filter (fun x : ZMod s => u*x+1 ≠ 0)).card + 1 = s := by
  classical
  have eq : Finset.univ.filter (fun x : ZMod s => u*x+1 ≠ 0) = Finset.univ.erase (-u⁻¹) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true]
    apply not_congr
    constructor
    · intro h
      apply mul_left_cancel₀ hu
      rw [mul_neg,mul_inv_cancel₀ hu]
      linear_combination h
    · rintro rfl
      simp [hu]
  rw [eq,Finset.card_erase_add_one (Finset.mem_univ _)]
  simp

end A261625Research
