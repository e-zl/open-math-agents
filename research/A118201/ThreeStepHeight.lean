import Heights
import RecordSpacing
import DifferenceProfile

namespace OMA.S_oeis_a118201

private theorem extend_bound {a : ℕ → ℕ} {n B V : ℕ} (hb : ∀ i ≤ n, a i ≤ B)
    (h : a (n+1) ≤ V) (hle : B ≤ V) : ∀ i ≤ n+1, a i ≤ V := by
  intro i hi
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · exact le_trans (hb i (by omega)) hle
  · exact h

-- Three consecutive improvements to the maximum would have to be three
-- ascents. The gap between the last two jumps pays for the first gain.
theorem three_step_height {a : ℕ → ℕ} (ha : IsA118201 a) {n B : ℕ}
    (hb : ∀ i ≤ n, a i ≤ B) : ∀ i ≤ n+3, a i ≤ B+2*(n+3) := by
  have h1 := next_height_bound ha hb
  have hb1 := extend_bound hb h1 (by omega)
  have h2 := next_height_bound ha hb1
  have hb2 := extend_bound hb1 h2 (by omega)
  apply extend_bound hb2 _ (by omega)
  change a (n+3) ≤ B+2*(n+3)
  change a (n+2) ≤ (B+n+1)+(n+1)+1 at h2
  by_cases first : a (n+1) ≤ B
  · have hb1' := extend_bound hb first le_rfl
    have h2' := next_height_bound ha hb1'
    have hb2' := extend_bound hb1' h2' (by omega)
    have h3 := next_height_bound ha hb2'
    change a (n+3) ≤ _ at h3
    omega
  by_cases second : a (n+2) ≤ a (n+1)
  · have hb2' := extend_bound hb1 (le_trans second h1) le_rfl
    have h3 := next_height_bound ha hb2'
    change a (n+3) ≤ _ at h3
    omega
  by_cases third : a (n+3) ≤ a (n+2)
  · omega
  have rec1 : recordAt a (n+1) := extend_bound hb le_rfl (by omega)
  have rise1 : a (n+1)<a (n+2) := by omega
  have rise2 : a (n+2)<a (n+3) := by omega
  have spacing := record_height_gap ha (n:=n+1) (B:=B) (by omega) rec1
    (fun i hi => hb i (by omega)) rise1 rise2
  have last := record_bound ha (record_succ rec1 rise1)
  have inc := record_jump_lt_next ha rec1
  change jump a (n+2) ≤ n+3 at last
  change a (n+1)-B ≤ jump a (n+2)-jump a (n+1) at spacing
  change jump a (n+1)<jump a (n+2) at inc
  have d1 : jump a (n+1)=a (n+2)-a (n+1) := by
    change Nat.dist (a (n+2)) (a (n+1)) = _
    rw [Nat.dist]; omega
  have d2 : jump a (n+2)=a (n+3)-a (n+2) := by
    change Nat.dist (a (n+3)) (a (n+2)) = _
    rw [Nat.dist]; omega
  omega

theorem height_at_triples {a : ℕ → ℕ} (ha : IsA118201 a) (q : ℕ) :
    ∀ i ≤ 3*q, a i ≤ 3*q*(q+1) := by
  induction q with
  | zero =>
    intro i hi
    have h : i=0 := by omega
    simp [h, ha.1]
  | succ q ih =>
    intro i hi
    have h := three_step_height ha ih i (by omega)
    nlinarith

theorem quadratic_height {a : ℕ → ℕ} (ha : IsA118201 a) {n i : ℕ} (hi : i ≤ n) :
    3*a i ≤ (n+2)*(n+5) := by
  let q := (n+2)/3
  have hq : n ≤ 3*q ∧ 3*q ≤ n+2 := by dsimp [q]; omega
  have h := height_at_triples ha q i (by omega)
  have hm := Nat.mul_le_mul hq.2 (show 3*(q+1) ≤ n+5 by omega)
  nlinarith

theorem profile_at_triples {a : ℕ → ℕ} (ha : IsA118201 a) {n r q : ℕ}
    (hr : r ≤ n) (hg : (missingThrough a n r).Nonempty)
    (hq : 0 < q) (hn : 6*q*(q+1) ≤ n) :
    n+3*(missingThrough a n r).card+3*q ≤ 2*r := by
  classical
  have bound {e} (he : e ∈ missingThrough a n r) : n+2 ≤ 2*e := by
    obtain ⟨hi,hu⟩ := Finset.mem_filter.mp he
    have h := unused_difference_count ha (Finset.mem_Icc.mp hi).1 hu
    omega
  obtain ⟨g,hm⟩ := (show (missingThrough a n r).Nonempty from hg)
  have hgr := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  have hglo := bound hm
  have hlin : 12*q ≤ n := by nlinarith [Nat.mul_le_mul_left (6*q) (show 2 ≤ q+1 by omega)]
  have h := profile_with_prefix ha hr hg (k:=3*q+1) (by
    intro i hi
    have hs := step_bound ha i
    change jump a i ≤ 2*i+1 at hs
    refine ⟨by omega,by omega,?_⟩
    intro e he
    have helo := bound he
    have hheight := height_at_triples ha q i (by omega)
    nlinarith)
  omega

theorem jump_slack_at_triples {a : ℕ → ℕ} (ha : IsA118201 a) {n q : ℕ}
    (hq : 0 < q) (hn : 6*q*(q+1) ≤ n) : n+3*q+3 ≤ 2*jump a n := by
  classical
  let j := jump a n
  have hp : 0<j := step_positive ha n
  have hlin : 6*q ≤ n := by nlinarith [Nat.mul_le_mul_left (6*q) (show 1 ≤ q+1 by omega)]
  by_cases hr : j ≤ n
  · have hm : j ∈ missingThrough a n j := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp,le_rfl⟩,(step_isLeast ha n).1.2.1⟩
    have hg : (missingThrough a n j).Nonempty := ⟨j,hm⟩
    have h := profile_at_triples ha hr hg hq hn
    have := Finset.card_pos.mpr hg
    change n+3*q+3 ≤ 2*j
    omega
  · change n+3*q+3 ≤ 2*j
    omega

end OMA.S_oeis_a118201
