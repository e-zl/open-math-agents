import Heights
import LowerCandidates

namespace OMA.S_oeis_a118201

-- For every unused positive distance smaller than the selected jump, both
-- candidate destinations are already in the prefix if the lower one is positive.
theorem two_blockers {a : ℕ → ℕ} (ha : IsA118201 a) {n d : ℕ} (hd : 0 < d)
    (hsmall : d < jump a n) (hroom : d < a n) (hf : ¬ UsedDiff a n d) :
    (∃ i, 0 < i ∧ i < n ∧ a i = a n - d) ∧
    (∃ i, 0 < i ∧ i < n ∧ a i = a n + d) := by
  have hno : ¬ Admissible a n d := fun h => (not_le_of_gt hsmall) ((step_isLeast ha n).2 h)
  have blocked (v : ℕ) (hpos : 0 < v) (hne : v ≠ a n) (hnf : ¬ Fresh a n v) :
      ∃ i, 0 < i ∧ i < n ∧ a i = v := by
    unfold Fresh at hnf
    push Not at hnf
    obtain ⟨i, hi, hval⟩ := hnf
    have hn : i ≠ n := fun he => by subst i; exact hne hval.symm
    have hz : i ≠ 0 := fun he => by subst i; rw [ha.1] at hval; omega
    exact ⟨i, by omega, by omega, hval⟩
  refine ⟨blocked _ (by omega) (by omega) (fun hv => ?_),
          blocked _ (by omega) (by omega) (fun hv => ?_)⟩
  · exact hno ⟨hd, hf, Or.inl ⟨hroom, hv⟩⟩
  · exact hno ⟨hd, hf, Or.inr hv⟩

-- For a descent to k, none of the earlier vertices at or below k can block
-- an unused distance smaller than that descent. Count those vertices separately.
theorem jump_upper_with_floor {a : ℕ → ℕ} (ha : IsA118201 a) {n k : ℕ}
    (hx : k < a n) (hstep : jump a n = a n-k) :
    2*(a n-k) + ((Finset.range n).filter (fun i => a i ≤ k)).card ≤ 3*n+2 := by
  classical
  let j := a n-k
  have hj : jump a n=j := hstep
  let pool := Finset.Ico 1 j
  let used := (Finset.range n).image (jump a)
  let holes := pool \ used
  let left := holes.image (fun d => a n-d)
  let right := holes.image (fun d => a n+d)
  let low := (Finset.range n).filter (fun i => a i ≤ k)
  let high := Finset.range n \ low
  have hole {d} (hd : d ∈ holes) : 0 < d ∧ d < j ∧ ¬ UsedDiff a n d := by
    obtain ⟨hi,hu⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hp,hj⟩ := Finset.mem_Ico.mp hi
    refine ⟨hp,hj,?_⟩
    rintro ⟨i,hin,rfl⟩
    exact hu (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hin,rfl⟩)
  have embed {i v} (hin : i<n) (hval : a i=v) (hv : k<v) : v ∈ high.image a := by
    apply Finset.mem_image.mpr
    exact ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hin,fun hm => by
      have := (Finset.mem_filter.mp hm).2
      change a i ≤ k at this
      omega⟩,hval⟩
  have blocks {d} (hd : d ∈ holes) : a n-d ∈ high.image a ∧ a n+d ∈ high.image a := by
    obtain ⟨hp,hlt,hu⟩ := hole hd
    have hsub : d<a n-k := hlt
    obtain ⟨⟨i,_,hi,hl⟩,⟨ii,_,hii,hr⟩⟩ := two_blockers ha hp (lt_of_lt_of_eq hlt hj.symm) (by omega : d<a n) hu
    exact ⟨embed hi hl (by omega),embed hii hr (by omega)⟩
  have hin : left ∪ right ⊆ high.image a := by
    intro v hv
    rcases Finset.mem_union.mp hv with hl | hr
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hl
      exact (blocks hd).1
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hr
      exact (blocks hd).2
  have dis : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    rintro v hl hr
    obtain ⟨d,_,hd⟩ := Finset.mem_image.mp hl
    obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hr
    have := (hole he).1
    change a n-d=v at hd
    change a n+e=v at heq
    omega
  have hl : left.card=holes.card := by
    apply Finset.card_image_of_injOn
    intro d hd e he h
    have h1 : d<a n-k := (hole hd).2.1
    have h2 : e<a n-k := (hole he).2.1
    change a n-d=a n-e at h
    omega
  have hr : right.card=holes.card := Finset.card_image_of_injOn (fun _ _ _ _ eq => Nat.add_left_cancel eq)
  have hc := Finset.card_le_card hin
  rw [Finset.card_union_of_disjoint dis,hl,hr] at hc
  have highBound : (high.image a).card ≤ high.card := Finset.card_image_le
  have total := Finset.card_sdiff_add_card_eq_card (show low ⊆ Finset.range n from Finset.filter_subset _ _)
  change high.card+low.card=(Finset.range n).card at total
  rw [Finset.card_range] at total
  have cover : pool ⊆ holes ∪ used := by
    intro d hd
    by_cases h : d ∈ used
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd,h⟩)
  have bound := Finset.card_le_card cover
  have sumBound := Finset.card_union_le holes used
  have cup : pool.card=j-1 := Nat.card_Ico _ _
  have cu : used.card ≤ n := by
    simpa [used] using Finset.card_image_le (f:=jump a) (s:=Finset.range n)
  change 2*j+low.card ≤ 3*n+2
  omega

theorem jump_upper_with_room {a : ℕ → ℕ} (ha : IsA118201 a) {n : ℕ}
    (hroom : jump a n ≤ a n) : 2*jump a n ≤ 3*n+1 := by
  have hp := step_positive ha n
  change 0 < jump a n at hp
  have hn : 0<n := by
    by_contra! h
    have hz : n=0 := by omega
    subst n
    rw [ha.1] at hroom
    omega
  let k := a n-jump a n
  have hk : k<a n := by dsimp [k]; omega
  have hj : jump a n=a n-k := by dsimp [k]; omega
  have h := jump_upper_with_floor ha hk hj
  have hm : 0 ∈ (Finset.range n).filter (fun i => a i ≤ k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, by rw [ha.1]; omega⟩
  have := Finset.card_pos.mpr ⟨0,hm⟩
  omega

-- Every visit after index 2k comes from above and its predecessor lies in
-- an explicit linear band. This applies in particular to a late first visit.
theorem late_predecessor_bounds {a : ℕ → ℕ} (ha : IsA118201 a) {n k : ℕ}
    (hk : 0 < k) (hlate : 2*k ≤ n) (hhit : a (n+1) = k) :
    k < a n ∧ n+3 ≤ 2*(a n-k) ∧ 2*(a n-k) ≤ 3*n+1 ∧
      ∀ t, 5 ≤ t → t*(t-1) ≤ n → n+t+2 ≤ 2*(a n-k) := by
  have hd := strict_lower_bound ha (n := n) (by omega)
  have hx : jump a n = Nat.dist k (a n) := by
    change Nat.dist (a (n+1)) (a n) = _
    rw [hhit]
  have hhigh : k < a n := by
    rw [hx, Nat.dist] at hd
    omega
  have heq : jump a n = a n-k := by rw [hx, Nat.dist]; omega
  have hup := jump_upper_with_room ha (show jump a n ≤ a n by omega)
  refine ⟨hhigh, by omega, by omega, ?_⟩
  intro t ht hn
  simpa only [heq] using sharper_jump_slack ha ht hn

theorem first_gap_predecessor {a : ℕ → ℕ} (ha : IsA118201 a) {n k : ℕ}
    (hk : 0 < k) (hlate : 2*k ≤ n) (hit : a (n+1)=k)
    (smaller : ∀ x < k, ∃ i ≤ n, a i=x) :
    2*a n ≤ 3*n+k+2 := by
  classical
  have hx := (late_predecessor_bounds ha hk hlate hit).1
  let low := (Finset.range n).filter (fun i => a i ≤ k)
  have sub : Finset.range k ⊆ low.image a := by
    intro x h
    have hlt := Finset.mem_range.mp h
    obtain ⟨i,hi,he⟩ := smaller x hlt
    have hin : i<n := by
      rcases Nat.lt_or_eq_of_le hi with h | rfl
      · exact h
      · omega
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin,by omega⟩,he⟩
  have hs := Finset.card_le_card sub
  rw [Finset.card_range] at hs
  have hl : (low.image a).card ≤ low.card := Finset.card_image_le
  have hj : jump a n=a n-k := by
    change Nat.dist (a (n+1)) (a n)=_
    rw [hit,Nat.dist]
    omega
  have h := jump_upper_with_floor ha hx hj
  change 2*(a n-k)+low.card ≤ 3*n+2 at h
  omega

end OMA.S_oeis_a118201
