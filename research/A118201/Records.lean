import OMAStatements.S_oeis_a118201

namespace OMA.S_oeis_a118201

-- Prior structural lemmas by @Ciphore, desk notes #573181 and #573193.
theorem fresh_successor {a : ℕ → ℕ} (ha : IsA118201 a) (n : ℕ) :
    Fresh a n (a (n + 1)) := by
  obtain ⟨d, hd, hs⟩ := ha.2 n
  rcases hs with ⟨hdown, heq⟩ | ⟨hnotdown, heq⟩
  · rw [heq]
    exact hdown.2
  · rw [heq]
    exact hd.1.2.2.resolve_left hnotdown

theorem sequence_injective {a : ℕ → ℕ} (ha : IsA118201 a) :
    Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · cases j with
    | zero => omega
    | succ j => exact False.elim ((fresh_successor ha j) i (by omega) hij)
  · exact heq
  · cases i with
    | zero => omega
    | succ i => exact False.elim ((fresh_successor ha i) j (by omega) hij.symm)

theorem step_isLeast {a : ℕ → ℕ} (ha : IsA118201 a) (n : ℕ) :
    IsLeast {e : ℕ | Admissible a n e} (Nat.dist (a (n + 1)) (a n)) := by
  obtain ⟨d, hd, hs⟩ := ha.2 n
  have hdist : Nat.dist (a (n + 1)) (a n) = d := by
    rcases hs with ⟨hdown, heq⟩ | ⟨hnotdown, heq⟩
    · have hlt := hdown.1
      rw [heq, Nat.dist]
      omega
    · rw [heq, Nat.dist]
      omega
  rw [hdist]
  exact hd

theorem step_positive {a : ℕ → ℕ} (ha : IsA118201 a) (n : ℕ) :
    0 < Nat.dist (a (n + 1)) (a n) :=
  (step_isLeast ha n).1.1

theorem differences_injective {a : ℕ → ℕ} (ha : IsA118201 a) :
    Function.Injective (fun n => Nat.dist (a (n + 1)) (a n)) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim ((step_isLeast ha j).1.2.1 ⟨i, hlt, hij.symm⟩)
  · exact heq
  · exact False.elim ((step_isLeast ha i).1.2.1 ⟨j, hgt, hij⟩)

theorem usedDiff_mono {a : ℕ → ℕ} {m n d : ℕ}
    (hmn : m ≤ n) (hd : UsedDiff a m d) : UsedDiff a n d := by
  obtain ⟨i, hi, heq⟩ := hd
  exact ⟨i, lt_of_lt_of_le hi hmn, heq⟩

theorem skipped_difference_earlier_small {a : ℕ → ℕ} (ha : IsA118201 a)
    {i e : ℕ} (he : 0 < e) (hunused : ¬ UsedDiff a i e)
    (hlarge : e < Nat.dist (a (i + 1)) (a i)) :
    ∃ j, j < i ∧ Nat.dist (a (j + 1)) (a j) < e ∧ a j = a i + e := by
  have hex : ∃ j, j ≤ i ∧ a j = a i + e := by
    by_contra hnone
    have hfresh : Fresh a i (a i + e) := by
      intro j hj heq
      exact hnone ⟨j, hj, heq⟩
    have hadm : Admissible a i e := ⟨he, hunused, Or.inr hfresh⟩
    have hle := (step_isLeast ha i).2 hadm
    omega
  obtain ⟨j, hji, hval⟩ := hex
  have hjlt : j < i := by
    have hne : j ≠ i := by
      intro hsame
      rw [hsame] at hval
      omega
    omega
  have haipos : 0 < a i := by
    by_contra hnpos
    have haizero : a i = a 0 := by rw [ha.1]; omega
    have hi0 := sequence_injective ha haizero
    omega
  have hdown : DownOK a j e := by
    refine ⟨by omega, ?_⟩
    intro r hr heq
    have hsub : a j - e = a i := by omega
    have hri := sequence_injective ha (heq.trans hsub)
    omega
  have hunusedj : ¬ UsedDiff a j e :=
    fun hused => hunused (usedDiff_mono hji hused)
  have hle : Nat.dist (a (j + 1)) (a j) ≤ e :=
    (step_isLeast ha j).2 ⟨he, hunusedj, Or.inl hdown⟩
  have hne : Nat.dist (a (j + 1)) (a j) ≠ e := by
    intro heq
    exact hunused ⟨j, hjlt, heq.symm⟩
  exact ⟨j, hjlt, by omega, hval⟩

-- Strengthen the earlier injection by counting small-step indices outside its image.
theorem unused_difference_count {a : ℕ → ℕ} (ha : IsA118201 a)
    {n e : ℕ} (he : 0 < e) (hunused : ¬ UsedDiff a n e) :
    n + 2 + ((Finset.range n).filter (fun i =>
      Nat.dist (a (i + 1)) (a i) < e ∧ a i < e)).card ≤ 2 * e := by
  classical
  let delta := fun i => Nat.dist (a (i + 1)) (a i)
  let S := (Finset.range n).filter (fun i => delta i < e)
  let L := (Finset.range n).filter (fun i => e < delta i)
  have hcover : Finset.range n ⊆ S ∪ L := by
    intro i hi
    by_cases hsmall : delta i < e
    · exact Finset.mem_union_left L (Finset.mem_filter.mpr ⟨hi, hsmall⟩)
    · have hne : delta i ≠ e := by
        intro heq
        exact hunused ⟨i, Finset.mem_range.mp hi, heq.symm⟩
      exact Finset.mem_union_right S (Finset.mem_filter.mpr ⟨hi, by omega⟩)
  have hcount : n ≤ S.card + L.card := by
    calc
      n = (Finset.range n).card := (Finset.card_range n).symm
      _ ≤ (S ∪ L).card := Finset.card_le_card hcover
      _ ≤ S.card + L.card := Finset.card_union_le S L
  have hsmall_count : S.card + 1 ≤ e := by
    have hzero : 0 ∉ S.image delta := by
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      have hpos := step_positive ha i
      change delta i = 0 at hi
      change 0 < delta i at hpos
      omega
    have hsub : insert 0 (S.image delta) ⊆ Finset.range e := by
      intro v hv
      rcases Finset.mem_insert.mp hv with h0 | himage
      · exact Finset.mem_range.mpr (by omega)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp himage
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    have hc := Finset.card_le_card hsub
    have himage : (S.image delta).card = S.card :=
      Finset.card_image_of_injOn (fun i _ j _ hij => differences_injective ha hij)
    rw [Finset.card_insert_of_notMem hzero, himage, Finset.card_range] at hc
    exact hc
  have hex : ∀ i : L, ∃ j, j ∈ S ∧ a j = a i + e := by
    intro i
    have hi := Finset.mem_filter.mp i.property
    have hin : (i : ℕ) < n := Finset.mem_range.mp hi.1
    have hunusedi : ¬ UsedDiff a i e :=
      fun hused => hunused (usedDiff_mono (Nat.le_of_lt hin) hused)
    obtain ⟨j, hji, hjdelta, hjval⟩ :=
      skipped_difference_earlier_small ha he hunusedi hi.2
    exact ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_trans hji hin), hjdelta⟩, hjval⟩
  let low := S.filter (fun i => a i < e)
  have himage : Set.MapsTo (fun i => a i + e) L ((S \ low).image a) := by
    intro i hi
    obtain ⟨j, hj, hv⟩ := hex ⟨i, hi⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨hj, fun h => by
      have := (Finset.mem_filter.mp h).2
      omega⟩, hv⟩
  have hin : Set.InjOn (fun i => a i + e) L := by
    intro i hi j hj h
    apply sequence_injective ha
    change a i + e = a j + e at h
    omega
  have hc := Finset.card_le_card_of_injOn _ himage hin
  have hcs := Finset.card_image_le (s := S \ low) (f := a)
  have hlow : low ⊆ S := Finset.filter_subset _ _
  have hsum := Finset.card_sdiff_add_card_eq_card hlow
  have heq : low = (Finset.range n).filter (fun i =>
      Nat.dist (a (i + 1)) (a i) < e ∧ a i < e) := by
    ext i
    simp only [low, S, delta, Finset.mem_filter]
    tauto
  rw [← heq]
  omega

def recordAt (a : ℕ → ℕ) (n : ℕ) : Prop := ∀ i ≤ n, a i ≤ a n

def jump (a : ℕ → ℕ) (n : ℕ) : ℕ := Nat.dist (a (n+1)) (a n)

theorem record_succ {a : ℕ → ℕ} {n : ℕ} (hr : recordAt a n)
    (hu : a n < a (n+1)) : recordAt a (n+1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le hi with h | rfl
  · exact le_trans (hr _ (by omega)) hu.le
  · exact le_rfl

theorem record_min {a : ℕ → ℕ} (ha : IsA118201 a) {n : ℕ}
    (hr : recordAt a n) {d : ℕ} (hp : 0 < d) (hf : ¬ UsedDiff a n d) :
    jump a n ≤ d := by
  apply (step_isLeast ha n).2
  refine ⟨hp, hf, Or.inr ?_⟩
  intro i hi
  have := hr i hi
  omega

theorem record_bound {a : ℕ → ℕ} (ha : IsA118201 a) {n : ℕ} (hr : recordAt a n) :
    jump a n ≤ n+1 := by
  classical
  let used := (Finset.range n).image (jump a)
  have hcard : (insert 0 used).card < (Finset.range (n+2)).card := by
    have := Finset.card_insert_le 0 used
    have hi := Finset.card_image_le (s := Finset.range n) (f := jump a)
    change used.card ≤ (Finset.range n).card at hi
    simp only [Finset.card_range] at *
    omega
  obtain ⟨d, hd, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hpos : 0 < d := by
    by_contra! hz
    exact hf (by simp [Nat.eq_zero_of_le_zero hz])
  have hu : ¬ UsedDiff a n d := by
    rintro ⟨i, hi, rfl⟩
    exact hf (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩))
  have := record_min ha hr hpos hu
  have := Finset.mem_range.mp hd
  omega

theorem record_jump_lt_next {a : ℕ → ℕ} (ha : IsA118201 a) {n : ℕ}
    (hr : recordAt a n) : jump a n < jump a (n+1) := by
  have h := step_isLeast ha (n+1)
  have hle := record_min ha hr h.1.1 (fun hu => h.1.2.1 (usedDiff_mono (by omega) hu))
  have hne : jump a n ≠ jump a (n+1) := fun he => by
    have := differences_injective ha he
    omega
  exact lt_of_le_of_ne hle hne

theorem upwards_forbids_down {a : ℕ → ℕ} (ha : IsA118201 a) {n : ℕ}
    (hu : a n < a (n+1)) : ¬ DownOK a n (jump a n) := by
  obtain ⟨d, hd, hs⟩ := ha.2 n
  rcases hs with ⟨hok, he⟩ | ⟨hno, he⟩
  · omega
  · have hdist : jump a n = d := by simp [jump, Nat.dist, he]
    rwa [hdist]

-- Three upward moves from a record force the third jump to span the first two.
theorem record_third_jump {a : ℕ → ℕ} (ha : IsA118201 a) {n : ℕ}
    (hr : recordAt a n) (u : a n < a (n+1)) (v : a (n+1) < a (n+2))
    (w : a (n+2) < a (n+3)) :
    jump a n + jump a (n+1) ≤ jump a (n+2) := by
  have hv := record_jump_lt_next ha (record_succ hr u)
  change jump a (n+1) < jump a (n+2) at hv
  have hno := upwards_forbids_down ha w
  change ¬ DownOK a (n+2) (jump a (n+2)) at hno
  have h0 : jump a n = a (n+1) - a n := by change Nat.dist _ _ = _; unfold Nat.dist; omega
  have h1 : jump a (n+1) = a (n+2) - a (n+1) := by
    change Nat.dist (a (n+2)) (a (n+1)) = _
    unfold Nat.dist
    omega
  by_contra! h
  apply hno
  refine ⟨by omega, ?_⟩
  intro i hi heq
  by_cases hprev : i ≤ n
  · have := hr i hprev
    omega
  · have hj : i = n+1 ∨ i = n+2 := by omega
    rcases hj with rfl | rfl <;> omega

theorem first_jump_one {a : ℕ → ℕ} (ha : IsA118201 a) : jump a 0 = 1 := by
  have hb := record_bound ha (n := 0) (by
    intro i hi
    have hz : i = 0 := Nat.eq_zero_of_le_zero hi
    rw [hz])
  have hp := step_positive ha 0
  change 0 < jump a 0 at hp
  omega

theorem strict_lower_bound {a : ℕ → ℕ} (ha : IsA118201 a) {n : ℕ} (hn : n ≠ 0) :
    n + 3 ≤ 2 * jump a n := by
  classical
  let d := jump a n
  have hd : 0 < d := step_positive ha n
  have he : d ≠ 1 := by
    intro h
    have eq : jump a n = jump a 0 := h.trans (first_jump_one ha).symm
    exact hn (differences_injective ha eq)
  have h := unused_difference_count ha hd (step_isLeast ha n).1.2.1
  have hmem : 0 ∈ (Finset.range n).filter (fun i => jump a i < d ∧ a i < d) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [first_jump_one ha]; omega,
      by rw [ha.1]; exact hd⟩
  have hc := Finset.card_pos.mpr ⟨0, hmem⟩
  change n + 2 + ((Finset.range n).filter (fun i => jump a i < d ∧ a i < d)).card ≤ 2*d at h
  change n+3 ≤ 2*d
  omega

theorem no_three_record_ascents {a : ℕ → ℕ} (ha : IsA118201 a) {n : ℕ}
    (hn : n ≠ 0) (hr : recordAt a n)
    (u : a n < a (n+1)) (v : a (n+1) < a (n+2)) : a (n+3) < a (n+2) := by
  by_contra! h
  have hne : a (n+2) ≠ a (n+3) := fun he => by have := sequence_injective ha he; omega
  have hw := record_third_jump ha hr u v (lt_of_le_of_ne h hne)
  have hu := record_jump_lt_next ha hr
  have hd := strict_lower_bound ha hn
  have hb := record_bound ha (record_succ (record_succ hr u) v)
  change jump a (n+2) ≤ (n+2)+1 at hb
  omega

-- Every fixed initial segment eventually lies below the current jump, so the
-- improvement over the former bound n + 2 ≤ 2 * jump cannot stay bounded.
theorem eventual_jump_slack {a : ℕ → ℕ} (ha : IsA118201 a) (k : ℕ) :
    ∃ N, ∀ n ≥ N, n + k + 2 ≤ 2 * jump a n := by
  classical
  let M := (Finset.range k).sup (fun i => max (a i) (jump a i))
  refine ⟨max k (2*M+1), ?_⟩
  intro n hn
  have hk : k ≤ n := le_trans (le_max_left _ _) hn
  have hm : 2*M+1 ≤ n := le_trans (le_max_right _ _) hn
  have h := unused_difference_count ha (step_positive ha n) (step_isLeast ha n).1.2.1
  let T := (Finset.range n).filter (fun i => jump a i < jump a n ∧ a i < jump a n)
  change n+2+T.card ≤ 2*jump a n at h
  have hlarge : M < jump a n := by omega
  have hs : Finset.range k ⊆ T := by
    intro i hi
    have hb : max (a i) (jump a i) ≤ M := Finset.le_sup (f := fun j => max (a j) (jump a j)) hi
    have hstep := le_trans (le_max_right _ _) hb
    have hval := le_trans (le_max_left _ _) hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hk),
      lt_of_le_of_lt hstep hlarge, lt_of_le_of_lt hval hlarge⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_range] at hc
  omega

end OMA.S_oeis_a118201
