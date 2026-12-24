import ThreeXors.Background.Probability.HybridOverSubspaces
import ThreeXors.Pads.Tree.DefinitionOfPads
import ThreeXors.ThinTables.Windows.SetSystems
import Foundations.Circuit.ClassW
import Foundations.Math.Growth

/-! # The truncated tree

Cutting the tree of a set system off at a given depth gives a mask system (`padTree`; Definition 18.10). Setting the
coordinates in a window to zero turns jointly pseudorandom tables into tables that look uniform among those blind to the
window (`indist_unifOn_Bl`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.System

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] (σ : System Nd C X)

/-- The nodes whose depth is less than `e`. -/
abbrev Inner (e : ℕ) : Type := {ν : Nd // σ.depth ν < e}

open Classical in
/-- The tree truncated at depth `e`. Each node of smaller depth has a key of `lam` bits and a product for each element
of `J`. The windows of the mask are the paths of the nodes of depth `e`. -/
noncomputable def padTree (J : Type) [Fintype J] (e lam : ℕ) : PadTree X where
  Node := σ.Inner e × J
  Leaf := {ν : Nd // σ.depth ν = e}
  keyLen := Fintype.card (σ.Inner e) * lam
  lam y := σ.la y.1
  leaf ν := σ.path ν

variable {σ} {J A₀ B₀ : Type} [Fintype J] [Fintype A₀] [Fintype B₀] {e lam idx size s : ℕ} {ε : ℝ}
  {f : A₀ → B₀ → (Fin lam → F2) → Table X}

/-- Reading a pseudorandom array at the points that vanish on `W` gives an array that looks uniform among the
arrays independent of `W`. -/
theorem indist_unifOn_Bl {Key I : Type} [Finite Key] [Nonempty Key] [Finite I] {G : Key → I → Table X}
    (h : Pseudorandom s ε G) (W : Finset X) :
    (law fun k i x => G k i (zeroOn W x)) ≈[s, ε] unifOn (.pi Set.univ fun _ => Bl W) := by
  rw [← law_eq_unifOn (V := .pi Set.univ fun _ => Bl W)
    (AddMonoidHom.mk' (fun (T : I → Table X) i x => T i (zeroOn W x)) fun _ _ => rfl) fun T =>
      ⟨fun hT => ⟨T, funext₂ fun i => Bl.apply_zeroOn (hT i trivial)⟩, fun ⟨T', e⟩ i _ => e ▸ by
        simpa using Bl.comp_zeroOn (f := T' i) (W := ∅) (by simp) W⟩]
  exact Indist.map_proj h (f := fun T i x => T i (zeroOn W x)) (by fun_prop)

end Pke.Keys.System
