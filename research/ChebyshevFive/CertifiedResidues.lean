import Residue5
import Residue7
import Residue11
import Residue13
import Residue17
import Residue19
import Residue23
import Residue29
import Residue31
import Residue37

namespace ChebyshevFive

set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
theorem exclude_by_residues {p s t u v : ℕ}
    (hp : p.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime) (hv : v.Prime)
    (hmin : 5≤p) (hmax : p≤37) (hps : p<s) (hst : s<t) (htu : t<u) (huv : u<v) :
    ¬ Pass (p*s*t*u*v) := by
  have finite : ∀ k : Fin 38, k.val.Prime → 5≤k.val → k.val=5 ∨ k.val=7 ∨ k.val=11 ∨ k.val=13 ∨ k.val=17 ∨ k.val=19 ∨ k.val=23 ∨ k.val=29 ∨ k.val=31 ∨ k.val=37 := by decide +kernel
  rcases finite ⟨p,by omega⟩ hp hmin with h|h|h|h|h|h|h|h|h|h
  all_goals change p=_ at h; subst p
  · exact no_five_residues residue_5 hp hs ht hu hv hmin hps hst htu huv
  · exact no_five_residues residue_7 hp hs ht hu hv hmin hps hst htu huv
  · exact no_five_residues residue_11 hp hs ht hu hv hmin hps hst htu huv
  · exact no_five_residues residue_13 hp hs ht hu hv hmin hps hst htu huv
  · exact no_five_residues residue_17 hp hs ht hu hv hmin hps hst htu huv
  · exact no_five_residues residue_19 hp hs ht hu hv hmin hps hst htu huv
  · exact no_five_residues residue_23 hp hs ht hu hv hmin hps hst htu huv
  · exact no_five_residues residue_29 hp hs ht hu hv hmin hps hst htu huv
  · exact no_five_residues residue_31 hp hs ht hu hv hmin hps hst htu huv
  · exact no_five_residues residue_37 hp hs ht hu hv hmin hps hst htu huv

end ChebyshevFive
