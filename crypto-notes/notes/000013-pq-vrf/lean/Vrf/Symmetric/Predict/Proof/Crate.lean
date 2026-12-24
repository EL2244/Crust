import Vrf.Symmetric.Predict.Statement
import Vrf.Symmetric.Statement.CrateQuantum
/-! # The crate's game of prediction is a case -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Common Vrf.Core Symmetric.Ideal
theorem probed_eq (In : Type) [Fintype In] (u : Setting) (E g B) : (probed In u).chance E ((probed In u).predicts g) B =
    (probedBy (frameOf In u).keyed (padded (In := In) (Gp := Vole.Cipher.Padded.Group (params In u)))).chance E (System.predicts _ g) B := by
  have : (probed In u).host = (probedBy (frameOf In u).keyed (padded (In := In) (Gp := Vole.Cipher.Padded.Group (params In u)))).host :=
    funext₂ fun c s => by 
      rcases c with _ | _ | a | (_ | _) | _
      iterate 2 rfl
      · exact a.elim
      all_goals simp only [System.host, padded, Option.bind_some]
      all_goals congr!
  have w : (probed In u).predicts g = System.predicts (probedBy (frameOf In u).keyed (padded (In := In)
      (Gp := Vole.Cipher.Padded.Group (params In u)))) g := funext₂ fun l t => by
    simp [System.predicts, System.Fresh, System.Opened]
  simp only [System.chance, System.game, Quantum.Code.run]
  rw [this, w]
end Vrf.Symmetric.AsconVrf
