import VertexGaps
import FirstHits

namespace OMA.S_oeis_a118201

theorem five_hundred_sixteen_gaps {a : ℕ → ℕ} (ha : IsA118201 a) {n : ℕ} (hn : 242258 ≤ n) :
    516 ≤ (vertexGaps a n).card := by
  have tail : ∀ i ≥ 121129, 516 ≤ a i := by
    intro i hi
    by_contra! small
    obtain ⟨j,hj,eq⟩ := A118201Certificate.covers_515 ha (show a i ≤ 515 by omega)
    have := sequence_injective ha eq
    omega
  obtain ⟨i,hi,hit⟩ := max_lower_after ha tail (by omega : 0 < n) (by omega)
  have bound : a i ≤ runningMax a n := Finset.le_sup (Finset.mem_range.mpr (by omega : i<n+1))
  have := vertex_gap_count ha n
  omega

end OMA.S_oeis_a118201
