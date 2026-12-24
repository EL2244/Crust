import Foundations.PolyTime.Program.Fold

/-! Defines the code of a proposition as the code of its truth value. -/

noncomputable section

namespace Pke.UShort

open Unif

open Classical in
/-- The code of a proposition is that of its truth value. -/
noncomputable scoped instance : Coded Prop := .comap (fun p => decide p) fun _ _ h => propext (decide_eq_decide.1 h)

end Pke.UShort
