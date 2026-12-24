import Vrf.Lattice.Statement
import Vrf.Lattice.Proof.Walk.Joint
import Vrf.Lattice.Proof.Walk.Short
import Vrf.Lattice.Proof.Walk.Survive
import Vrf.Lattice.Proof.Moves.Main
import Vrf.Lattice.Proof.Bytes.Small
/-! # The walk of the lattice VRF: theorems -/
namespace Vrf.Lattice.Walk.Main
theorem walkEnds : ∀ P, Fits P → WalkEnds P := fun _ => Walk.walkEnds
theorem shortKeys : Each ShortKeys 134.5 128.1 131 134.5 := ⟨shortKeys_cat1, shortKeys_cat3, shortKeys_cat5, shortKeys_tight⟩
theorem shortWhole : Each ShortKeys 134 128 128 134 := ⟨ShortKeys.mono shortKeys.1 (by norm_num), ShortKeys.mono shortKeys.2.1 (by norm_num),
  ShortKeys.mono shortKeys.2.2.1 (by norm_num), ShortKeys.mono shortKeys.2.2.2 (by norm_num)⟩
theorem precision : Lemma6 := precision_sets
theorem lemma5 : Lemma5 := ⟨Draw.Main.byWeight,
  ⟨walkEnds _ fits_sets.1, walkEnds _ fits_sets.2.1, walkEnds _ fits_sets.2.2.1, walkEnds _ fits_sets.2.2.2⟩, shortKeys⟩
theorem survival : Survival := survival_sets
theorem attempt : Attempt cat1 103.1 ∧ Attempt cat3 102.3 ∧ Attempt cat5 102 ∧ Attempt tight 135 :=
  ⟨attempt_of fits_sets.1 precision.1, attempt_of fits_sets.2.1 precision.2.1, attempt_of fits_sets.2.2.1 precision.2.2.1,
    attempt_of fits_sets.2.2.2 precision.2.2.2⟩
theorem ready : Ready cat1 103.1 ∧ Ready cat3 102.3 ∧ Ready cat5 102 ∧ Ready tight 135 :=
  ⟨ready_of Moves.Main.sameMessage allSized.1 (by decide) precision.1,
    ready_of Moves.Main.sameMessage allSized.2.1 (by decide) precision.2.1,
    ready_of Moves.Main.sameMessage allSized.2.2.1 (by decide) precision.2.2.1,
    ready_of Moves.Main.sameMessage allSized.2.2.2 (by decide) precision.2.2.2⟩
end Vrf.Lattice.Walk.Main
