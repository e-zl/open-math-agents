import CaptureBand

namespace OMA.S_oeis_a118201

-- At either earlier blocker, an unused distance back to the present vertex
-- was admissible because that vertex had not yet appeared.
theorem blocker_jump_lt {a : ℕ → ℕ} (ha : IsA118201 a) {n i d : ℕ}
    (hi : i < n) (hd : 0 < d) (hroom : d < a n) (hu : ¬ UsedDiff a n d)
    (hv : a i = a n - d ∨ a i = a n + d) : jump a i < d := by
  have hf : Fresh a i (a n) := by
    intro j hj heq
    have := sequence_injective ha heq
    omega
  have hfree : ¬ UsedDiff a i d := fun h => hu (usedDiff_mono hi.le h)
  have hadm : Admissible a i d := by
    refine ⟨hd,hfree,?_⟩
    rcases hv with h | h
    · right
      have hb : a i+d=a n := by omega
      simpa only [hb] using hf
    · left
      refine ⟨by omega, ?_⟩
      have hb : a i-d=a n := by omega
      simpa only [hb] using hf
  have hle := (step_isLeast ha i).2 hadm
  have hne : jump a i ≠ d := fun h => hu ⟨i, hi, h.symm⟩
  exact lt_of_le_of_ne hle hne

-- Before a jump larger than r from a vertex above r, the previously unused
-- positive distances through r comprise strictly less than one third of [1,r].
open Classical in
theorem skipped_density {a : ℕ → ℕ} (ha : IsA118201 a) {n r : ℕ}
    (hr : 0 < r) (hjump : r < jump a n) (hx : r < a n) :
    3 * (((Finset.Icc 1 r).filter (fun d => ¬ UsedDiff a n d)).card) < r := by
  classical
  let pool := Finset.Icc 1 r
  let holes := pool.filter (fun d => ¬ UsedDiff a n d)
  let small := (Finset.range n).filter (fun i => jump a i ≤ r)
  let earlier := small.erase 0
  let V := earlier.image a
  let left := holes.image (fun d => a n-d)
  let right := holes.image (fun d => a n+d)
  have hn : 0 < n := by
    by_contra! h
    have eq : n=0 := by omega
    subst n
    rw [ha.1] at hx
    omega
  have props {d} (h : d ∈ holes) : 0 < d ∧ d ≤ r ∧ ¬ UsedDiff a n d := by
    obtain ⟨hi,hf⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2,hf⟩
  have embed {i d} (hd : d ∈ holes) (hip : 0 < i) (hin : i < n)
      (hval : a i = a n-d ∨ a i = a n+d) : a i ∈ V := by
    obtain ⟨hp,hle,hfree⟩ := props hd
    have hj := blocker_jump_lt ha hin hp (lt_of_le_of_lt hle hx) hfree hval
    exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨by omega,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin,by omega⟩⟩, rfl⟩
  have contained : left ∪ right ⊆ V := by
    intro v hv
    rcases Finset.mem_union.mp hv with hl | hright
    · obtain ⟨d,hm,rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨hp,hle,hfree⟩ := props hm
      obtain ⟨i,hip,hin,hi⟩ := (two_blockers ha hp (lt_of_le_of_lt hle hjump) (lt_of_le_of_lt hle hx) hfree).1
      exact hi ▸ embed hm hip hin (Or.inl hi)
    · obtain ⟨d,hm,rfl⟩ := Finset.mem_image.mp hright
      obtain ⟨hp,hle,hfree⟩ := props hm
      obtain ⟨i,hip,hin,hi⟩ := (two_blockers ha hp (lt_of_le_of_lt hle hjump) (lt_of_le_of_lt hle hx) hfree).2
      exact hi ▸ embed hm hip hin (Or.inr hi)
  have disj : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    rintro v hl hright
    obtain ⟨d, _, h1⟩ := Finset.mem_image.mp hl
    obtain ⟨e, he, h2⟩ := Finset.mem_image.mp hright
    have := (props he).1
    change a n-d = v at h1
    change a n+e = v at h2
    omega
  have cardleft : left.card = holes.card := by
    apply Finset.card_image_of_injOn
    intro d hd e he h
    have h1 := (props hd).2.1
    have h2 := (props he).2.1
    change a n-d = a n-e at h
    omega
  have cardright : right.card = holes.card :=
    Finset.card_image_of_injOn (fun i _ j _ h => Nat.add_left_cancel h)
  have hpairs := Finset.card_le_card contained
  rw [Finset.card_union_of_disjoint disj, cardleft, cardright] at hpairs
  have hv : V.card ≤ earlier.card := Finset.card_image_le
  have hz : 0 ∈ small := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, by
    rw [first_jump_one ha]; exact hr⟩
  have her : earlier.card+1=small.card := Finset.card_erase_add_one hz
  have range_used : small.image (jump a) ⊆ pool \ holes := by
    rintro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hin,hle⟩ := Finset.mem_filter.mp hi
    have hused : UsedDiff a n (jump a i) := ⟨i, Finset.mem_range.mp hin,rfl⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨step_positive ha i,hle⟩,
      fun h => (props h).2.2 hused⟩
  have hc := Finset.card_le_card range_used
  have inj : (small.image (jump a)).card = small.card :=
    Finset.card_image_of_injOn (fun _ _ _ _ h => differences_injective ha h)
  rw [inj] at hc
  have hsum := Finset.card_sdiff_add_card_eq_card (show holes ⊆ pool from Finset.filter_subset _ _)
  have hpool : pool.card=r := by simp [pool, Nat.card_Icc]
  change 3*holes.card < r
  omega

end OMA.S_oeis_a118201
