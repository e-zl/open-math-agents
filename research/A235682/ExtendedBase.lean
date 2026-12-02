import FiniteProof

namespace A235682Extended
open OMA.S_oeis_a235682 A235682Finite

def countSegment (first len : ℕ) := (List.range len).countP (fun i => primeB (first+i))

theorem count_step {start len tally extra : ℕ} (a : Nat.count Nat.Prime start=tally)
    (h : countSegment start len=extra) : Nat.count Nat.Prime (start+len)=tally+extra := by
  have eq : (fun i => primeB (start+i)) = fun i => decide (start+i).Prime := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [primeB_iff]
  unfold countSegment at h
  rw [eq] at h
  rw [Nat.count_add,a]
  exact congrArg (tally+·) h

def Good (q : ℕ) : Prop := q.Prime ∧ (pr q-q+1).Prime ∧ (q*(q+1)-pr q).Prime

theorem good_of_check {q r : ℕ} (rank : Nat.count Nat.Prime r=q-1)
    (checks : (primeB q && primeB r && primeB (r-q+1) && primeB (q*(q+1)-r))=true) : Good q := by
  simp only [Bool.and_eq_true,primeB_iff] at checks
  obtain ⟨⟨⟨hp,hr⟩,hs⟩,ht⟩ := checks
  have nth : pr q=r := by unfold pr; rw [← rank]; exact Nat.nth_count hr
  exact ⟨hp,nth ▸ hs,nth ▸ ht⟩

theorem good_of_proofs {q r : ℕ} (rank : Nat.count Nat.Prime r=q-1) (hp : q.Prime) (hr : r.Prime)
    (hs : (r-q+1).Prime) (ht : (q*(q+1)-r).Prime) : Good q := by
  have nth : pr q=r := by unfold pr; rw [← rank]; exact Nat.nth_count hr
  exact ⟨hp,nth ▸ hs,nth ▸ ht⟩

def checkWitness (allowed : List ℕ) (n k : ℕ) : Bool :=
  decide (0 < k ∧ k ≤ n ∧ 2 < n-k) && allowed.contains (fastPhi 20 k + fastPhi 20 (n-k)/2 + 1)

theorem witness_sound {s : List ℕ} (sound : ∀ q ∈ s, Good q) {n k : ℕ}
    (ok : checkWitness s n k=true) : 0 < a n := by
  obtain ⟨hb,hh⟩ := Bool.and_eq_true_iff.mp ok
  change decide (0 < k ∧ k ≤ n ∧ 2 < n-k)=true at hb
  obtain ⟨hk,hkn,hm⟩ := of_decide_eq_true hb
  change s.contains (fastPhi 20 k+fastPhi 20 (n-k)/2+1)=true at hh
  simp only [fastPhi_eq,List.contains_iff_mem] at hh
  have hw : P n k (n-k) := ⟨by omega,hk,hm,sound _ hh⟩
  have fin : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
    intro t ht
    have hsum : t.1+t.2=n := ht.1
    exact ⟨by change t.1 ≤ n; omega,by change t.2 ≤ n; omega⟩
  exact (Set.ncard_pos fin).mpr ⟨(k,n-k),hw⟩

def checkMany (s : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n,k::ks => checkWitness s n k && checkMany s (n+1) ks

theorem many_sound {s ks : List ℕ} (good : ∀ q ∈ s, Good q) {start n : ℕ}
    (h : checkMany s start ks=true) (lo : start ≤ n) (hi : n < start+ks.length) : 0 < a n := by
  induction ks generalizing start with
  | nil => simp at hi; omega
  | cons k ks ih =>
    obtain ⟨hv,hr⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.eq_or_lt_of_le lo with rfl | lt
    · exact witness_sound good hv
    · exact ih hr (by omega) (by simp only [List.length_cons] at hi; omega)
end A235682Extended
