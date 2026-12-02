import Original
import Checked5
import Checked7

namespace ChebyshevFive

/-- The original Chebyshev sum cannot pass on a product of five distinct primes
when the least factor is 5 or 7. The other primes are unrestricted. -/
theorem exclude_smallest {p s t u v : ℕ}
    (hp : p.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime) (hv : v.Prime)
    (hmin : 5≤p) (hmax : p≤7) (hps : p<s) (hst : s<t) (htu : t<u) (huv : u<v) :
    ¬ Pass (p*s*t*u*v) := by
  have finite : ∀ k : Fin 8, k.val.Prime → 5≤k.val →
      k.val=5 ∨ k.val=7 := by decide +kernel
  rcases finite ⟨p,by omega⟩ hp hmin with h|h
  all_goals change p=_ at h; subst p
  · exact no_five checked_5 hp hs ht hu hv hmin hps hst htu huv
  · exact no_five checked_7 hp hs ht hu hv hmin hps hst htu huv

end ChebyshevFive
