import Small
import Case2
import Case3
import Case5
import Case7
import Case11
import Case13

namespace PrimeTriples

private theorem balanced_small {p q r z : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ps : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13) (pq : p<q) (qr : q<r) (bal : r<p*q)
    (hi : q≤10^100) : (p^5+1)*(q*r)^5+p^5*(q^5+r^5) ≠ z^5 := by
  rcases ps with h|h|h|h|h|h <;> subst p

  · intro eq
    exact bands_sound hp hq hr pq qr bal (short2_bound hp hq pq qr bal eq) hi long2 long2_ok eq

  · intro eq
    exact bands_sound hp hq hr pq qr bal (short3_bound hp hq pq qr bal eq) hi long3 long3_ok eq

  · intro eq
    exact bands_sound hp hq hr pq qr bal (short5_bound hp hq pq qr bal eq) hi long5 long5_ok eq

  · intro eq
    exact bands_sound hp hq hr pq qr bal (short7_bound hp hq pq qr bal eq) hi long7 long7_ok eq

  · intro eq
    exact bands_sound hp hq hr pq qr bal (short11_bound hp hq pq qr bal eq) hi long11 long11_ok eq

  · intro eq
    exact bands_sound hp hq hr pq qr bal (short13_bound hp hq pq qr bal eq) hi long13 long13_ok eq

/-- The largest prime r has no upper bound. The middle prime q reaches 10^100. -/
theorem no_triple {p q r t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p < q) (qr : q < r) (small : p ≤ 13) (bound : q ≤ 10^100) :
    OMA.S_oeis_a297844.a (r*(p*q)) ≠ 2*t^5 := by
  intro eq
  have hs : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 := by
    have table : ∀ x : Fin 14, x.val.Prime →
        x.val=2 ∨ x.val=3 ∨ x.val=5 ∨ x.val=7 ∨ x.val=11 ∨ x.val=13 := by decide +kernel
    exact table ⟨p,by omega⟩ hp
  rcases lt_trichotomy r (p*q) with h|h|h
  · rw [balanced_formula hp hq hr pq qr h] at eq
    exact balanced_small hp hq hr hs pq qr h bound (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) eq)
  · have d : p ∣ r := h ▸ Nat.dvd_mul_right p q
    exact (lt_trans pq qr).ne ((Nat.prime_dvd_prime_iff_eq hp hr).mp d)
  · obtain ⟨z,hz⟩ := (triple_iff hp hq hr pq h).mp ⟨t,eq⟩
    exact small_rectangle hp.two_le (by omega) pq.le bound hz

end PrimeTriples
