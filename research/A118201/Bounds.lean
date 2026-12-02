import Prefix

namespace A118201Certificate
open OMA.S_oeis_a118201

def covered (s : State) (bound : Nat) : Bool :=
  (List.range (bound+1)).all (fun k => s.vertices.testBit k)

def checkPrefix (steps bound : Nat) : Bool :=
  match run 0 initial steps with
  | some s => covered s bound
  | none => false

theorem covered_of_valid {a : Nat → Nat} {steps bound : Nat} {s : State}
    (hs : Valid s a steps) (hc : covered s bound = true) {k : Nat} (hk : k ≤ bound) :
    ∃ i ≤ steps, a i = k := by
  have hmem : k ∈ List.range (bound+1) := List.mem_range.mpr (by omega)
  have bit := (List.all_eq_true.mp hc) k hmem
  by_contra hno
  have fresh : Fresh a steps k := by
    intro i hi heq
    exact hno ⟨i, hi, heq⟩
  have hf := (hs.vertices k).mpr fresh
  simp_all

end A118201Certificate
