import Mathlib
namespace AliquotCertificate
abbrev Book (α : Type) := Array (Array α)

def cell {α : Type} (book : Book α) (fallback : α) (i : ℕ) : α :=
  (((book[i/64]?).getD #[])[i%64]?).getD fallback

lemma cell_ok {α : Type} (book : Book α) (fallback : α) (test : α → Bool)
    (pages : ∀ page ∈ book, page.all test = true) (base : test fallback = true) (i : ℕ) :
    test (cell book fallback i) = true := by
  cases h : book[i/64]? with
  | none => simpa [cell,h] using base
  | some page =>
    cases h' : page[i%64]? with
    | none => simpa [cell,h,h'] using base
    | some row =>
      simpa [cell,h,h'] using (Array.all_eq_true_iff_forall_mem.mp
        (pages _ (Array.mem_of_getElem? h))) _ (Array.mem_of_getElem? h')

lemma list_checks_cons {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (hx : P x) (hl : ∀ y ∈ xs, P y) : ∀ y ∈ x::xs, P y := by
  intro y hy
  rcases List.mem_cons.mp hy with h | h
  · exact h ▸ hx
  · exact hl _ h

lemma list_checks_apply {α : Type} (P : α → Prop) {x : α} {xs : List α}
    (hx : x ∈ xs) (hl : ∀ y ∈ xs, P y) : P x := hl x hx

end AliquotCertificate
