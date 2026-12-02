import OMAStatements.S_oeis_a118201

namespace A118201Certificate
open OMA.S_oeis_a118201

structure State where
  x : Nat
  vertices : Nat
  differences : Nat
  lower : Nat
  deriving DecidableEq

def mark (bits index : Nat) := bits ||| 2^index

def initial : State := ⟨0, 1, 0, 1⟩

def firstFree (bits start : Nat) : Nat → Option Nat
  | 0 => none
  | fuel+1 => if bits.testBit start then firstFree bits (start+1) fuel else some start

def destination (s : State) (d : Nat) : Option Nat :=
  if s.differences.testBit d then none
  else if d < s.x ∧ s.vertices.testBit (s.x-d) = false then some (s.x-d)
  else if s.vertices.testBit (s.x+d) then none else some (s.x+d)

def choose (s : State) (d : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | fuel+1 => match destination s d with
    | some x => some (d, x)
    | none => choose s (d+1) fuel

def step (s : State) (fuel : Nat) : Option State := do
  let lower ← firstFree s.differences s.lower fuel
  let (d, x) ← choose s lower fuel
  return ⟨x, mark s.vertices x, mark s.differences d, lower⟩

def run (n : Nat) (s : State) : Nat → Option State
  | 0 => some s
  | k+1 => do
    let t ← step s (2*n+3)
    run (n+1) t k

structure Valid (s : State) (a : Nat → Nat) (n : Nat) : Prop where
  atVertex : s.x = a n
  vertices : ∀ k, s.vertices.testBit k = false ↔ Fresh a n k
  differences : ∀ d, s.differences.testBit d = true ↔ UsedDiff a n d
  lowerPos : 0 < s.lower
  below : ∀ d, 0 < d → d < s.lower → UsedDiff a n d

theorem initial_valid {a : Nat → Nat} (ha : IsA118201 a) : Valid initial a 0 := by
  refine ⟨ha.1.symm, ?_, ?_, by decide, by intro d hp hh; change d < 1 at hh; omega⟩
  · intro k
    change (1 : Nat).testBit k = false ↔ _
    have hbit := @Nat.testBit_one_eq_true_iff_self_eq_zero k
    rw [Bool.eq_false_iff]
    simp only [Fresh, Nat.le_zero, forall_eq, ha.1]
    exact (not_congr hbit).trans (not_congr eq_comm)
  · intro d
    simp [initial, UsedDiff]

theorem firstFree_spec {bits start fuel r : Nat} (h : firstFree bits start fuel = some r) :
    start ≤ r ∧ ∀ j, start ≤ j → j < r → bits.testBit j = true := by
  induction fuel generalizing start with
  | zero => simp [firstFree] at h
  | succ f ih =>
    simp only [firstFree] at h
    split at h
    next hb =>
      obtain ⟨hr, hh⟩ := ih h
      refine ⟨by omega, ?_⟩
      intro j hj hjr
      by_cases he : j = start
      · simpa [he] using hb
      · exact hh _ (by omega) hjr
    next hb =>
      cases h
      exact ⟨le_rfl, by intros; omega⟩

theorem choose_spec {s : State} {start fuel d x : Nat} (h : choose s start fuel = some (d,x)) :
    start ≤ d ∧ destination s d = some x ∧
      ∀ e, start ≤ e → e < d → destination s e = none := by
  induction fuel generalizing start with
  | zero => simp [choose] at h
  | succ f ih =>
    simp only [choose] at h
    split at h
    next y he =>
      cases h
      exact ⟨le_rfl, he, by intros; omega⟩
    next he =>
      obtain ⟨hr, hd, hl⟩ := ih h
      refine ⟨by omega, hd, ?_⟩
      intro e hes hed
      by_cases eq : e = start
      · simpa [eq] using he
      · exact hl _ (by omega) hed

theorem destination_none {a : Nat → Nat} {n d : Nat} {s : State}
    (h : Valid s a n) (hp : 0 < d) :
    destination s d = none ↔ ¬ Admissible a n d := by
  have hd : (d < s.x ∧ s.vertices.testBit (s.x-d) = false) ↔ DownOK a n d := by
    rw [h.atVertex, h.vertices]
    rfl
  simp only [destination]
  split
  next hused =>
    have hu := (h.differences _).mp hused
    simp [Admissible, hu]
  next hfree =>
    have hu := mt (h.differences _).mpr hfree
    split
    next hdown =>
      have hok := hd.mp hdown
      simp [Admissible, hp, hu, hok]
    next hnodown =>
      have hok := mt hd.mpr hnodown
      rw [h.atVertex]
      cases hb : s.vertices.testBit (a n+d) <;> simp_all [Admissible, ← h.vertices]

theorem step_valid {s t : State} {a : Nat → Nat} (ha : IsA118201 a)
    {n fuel : Nat} (hs : Valid s a n) (st : step s fuel = some t) : Valid t a (n+1) := by
  cases hl : firstFree s.differences s.lower fuel with
  | none => simp [step, hl] at st
  | some lo =>
    cases hc : choose s lo fuel with
    | none => simp [step, hl, hc] at st
    | some p =>
      obtain ⟨d, x⟩ := p
      simp [step, hl, hc] at st
      subst t
      obtain ⟨hlo, hskip⟩ := firstFree_spec hl
      obtain ⟨hld, hdest, hprior⟩ := choose_spec hc
      have hp := hs.lowerPos
      have hpos : 0 < d := by omega
      have had : Admissible a n d := by
        by_contra h
        have := (destination_none hs hpos).mpr h
        simp_all
      have hbelow : ∀ e, 0 < e → e < lo → UsedDiff a n e := by
        intro e he hlt
        by_cases hsmall : e < s.lower
        · exact hs.below _ he hsmall
        · exact (hs.differences _).mp (hskip _ (by omega) hlt)
      obtain ⟨e, he, hmove⟩ := ha.2 n
      have hed := he.2 had
      have hsame : e = d := by
        by_contra hne
        have hlt : e < d := by omega
        by_cases helo : e < lo
        · exact he.1.2.1 (hbelow e he.1.1 helo)
        · exact ((destination_none hs he.1.1).mp (hprior _ (by omega) hlt)) he.1
      subst e
      have hfree : s.differences.testBit d ≠ true := mt (hs.differences _).mp had.2.1
      have hdown : (d < s.x ∧ s.vertices.testBit (s.x-d) = false) ↔ DownOK a n d := by
        rw [hs.atVertex, hs.vertices]
        rfl
      have hx : x = a (n+1) := by
        rcases hmove with ⟨hd, eq⟩ | ⟨hd, eq⟩
        · have hh : x = s.x-d := by simpa [destination, hfree, hdown.mpr hd] using hdest.symm
          simpa only [hs.atVertex, eq] using hh
        · have hf : s.vertices.testBit (s.x+d) = false := by
            rw [hs.atVertex, hs.vertices]
            exact had.2.2.resolve_left hd
          have hh : x = s.x+d := by simpa [destination, hfree, mt hdown.mp hd, hf] using hdest.symm
          simpa only [hs.atVertex, eq] using hh
      have hdist : Nat.dist (a (n+1)) (a n) = d := by
        rcases hmove with ⟨hd, eq⟩ | ⟨hd, eq⟩
        · have := hd.1
          rw [eq, Nat.dist]
          omega
        · simp [eq, Nat.dist]
      refine ⟨hx, ?_, ?_, (show 0 < lo by omega), ?_⟩
      · intro k
        change (mark s.vertices x).testBit k = false ↔ _
        simp only [mark, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff,
          decide_eq_false_iff_not, hs.vertices, hx]
        constructor
        · rintro ⟨hv, hne⟩ i hi
          rcases Nat.lt_or_eq_of_le hi with h | rfl
          · exact hv _ (by omega)
          · exact hne
        · intro h
          exact ⟨fun i hi => h i (by omega), h _ le_rfl⟩
      · intro k
        change (mark s.differences d).testBit k = true ↔ _
        simp only [mark, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
          hs.differences]
        constructor
        · rintro (⟨i, hi, heq⟩ | rfl)
          · exact ⟨i, by omega, heq⟩
          · exact ⟨n, by omega, hdist.symm⟩
        · rintro ⟨i, hi, heq⟩
          by_cases hn : i = n
          · subst i
            exact Or.inr (heq.trans hdist).symm
          · exact Or.inl ⟨i, by omega, heq⟩
      · intro k hk hlt
        obtain ⟨i, hi, heq⟩ := hbelow k hk hlt
        exact ⟨i, by omega, heq⟩

theorem run_valid {s t : State} {a : Nat → Nat} (ha : IsA118201 a)
    {n k : Nat} (hs : Valid s a n) (h : run n s k = some t) : Valid t a (n+k) := by
  induction k generalizing n s with
  | zero =>
    simp [run] at h
    subst t
    exact hs
  | succ k ih =>
    cases he : step s (2*n+3) with
    | none => simp [run, he] at h
    | some u =>
      simp [run, he] at h
      exact Nat.add_right_comm n 1 k ▸ ih (step_valid ha hs he) h

end A118201Certificate
