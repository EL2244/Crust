import ThreeXors.ThinTables.Tables.SubspacesAndPublicSeeds
import ThreeXors.ThinTables.Windows.Literals

/-! Every linear space of tables (`Keys.Sub X`) is nonempty, since it contains zero, and it is finite when the set
`X` of coordinates is finite. -/

open scoped Classical

noncomputable section

namespace Pke.Obf

open Finset Pke.Keys

variable {X : Type} [DecidableEq X]

instance [Finite X] (V : Keys.Sub X) : Finite V := Subtype.finite
instance (V : Keys.Sub X) : Nonempty V := ⟨0⟩

end Pke.Obf
