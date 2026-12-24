import Vrf.Ring.Statement.Listed
import Vrf.Ring.Statement.Headline
import Vrf.Ring.Proof.Tree.Paths
import Vrf.Nizk.Statement.Reductions
import Vrf.Vole.Statement.Complete
/-! Lists of keys as rings. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ideal

theorem Members.names {W : Ideal.World} {V : Type} (T : Members W V) {size path} (h : ∀ l, (∃ g, T.keys g = l) ↔ l.length = size)
    (p : T.Complete path) : T.Names size T.spelled path where
  all l := by
    rw [← h, spelled]; split
    · next c => exact iff_of_true rfl c
    · next c => exact iff_of_false nofun c
  keys l g e v := by
    rw [spelled] at e; split at e
    · next c => cases e; rw [c.choose_spec]
    · cases e
  paths := p
theorem named : Named := by
  refine fun W V N _ => Members.names _ (fun l => ⟨?_, ?_⟩) (paths W V N)
  · rintro ⟨g, rfl⟩; exact List.length_ofFn
  · rintro rfl; exact ⟨_, List.ofFn_getElem⟩
end Vrf.Ring
