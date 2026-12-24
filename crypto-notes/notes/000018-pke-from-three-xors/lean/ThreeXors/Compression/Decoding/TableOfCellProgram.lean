import Foundations.Bits.Strings
import Foundations.Prob.Hiding
import Foundations.Extra

/-! # Cell programs

Definition 13.1, the form of the tables that are compressed. Here a program also has a set of columns, outside which its
polynomial is replaced by 0. It needs one because the coins of the formal proof are pseudorandom only on the columns
that a public seed selects. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

/-- A cell program with the rows `W` and the columns `I`. It consists of the maps (ω, d, e) for each of the five
arguments, the indicator of a set of columns, and the maps δ and τ, in this order. -/
abbrev Cellwise (W I Ω : Type) : Type :=
  (Fin 5 → (W → Ω) × (W → F2) × (I → F2)) × (I → F2) × (W → F2) × (I → F2)

/-- The polynomial γ, which computes one bit of a randomized encoding. -/
def cubic (v : Fin 5 → F2) : F2 := v 0 * v 1 * v 2 + v 3 + v 4

/-- The table of a cell program. A row with δ = 1 is the string τ. In the other rows, the entries in the chosen columns
are γ of five arguments, each the sum of a coin, a bit of the row and a bit of the column. -/
def Cellwise.table {W I Ω : Type} (coin : Ω → I → F2) (P : Cellwise W I Ω) (x : W × I) : F2 :=
  if P.2.2.1 x.1 = 1 then P.2.2.2 x.2
  else P.2.1 x.2 * cubic fun a => coin ((P.1 a).1 x.1) x.2 + (P.1 a).2.1 x.1 + (P.1 a).2.2 x.2

end Pke.Keys
