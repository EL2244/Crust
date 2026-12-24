import ThreeXors.ThinTables.Tables.BlindTables
import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.Prob.Hiding
import Foundations.Prob.Plant

/-! # Spaces of tables, and public sets with a uniform seed

A space of tables (`Sub`) is a linear code whose words are tables, and `scale` multiplies it by a fixed table
(Definition 12.44). A `Seed` is a public set (Definition 12.46) whose seed is a uniform string. -/

open scoped Classical

noncomputable section

namespace Pke.Keys

/-- A space of tables, that is, a linear code whose length is the number of points. -/
abbrev Sub (X : Type) : Type := Submodule F2 (Table X)

/-- The space mV of the products of the fixed table m with the elements of V. -/
def scale {X : Type} (m : Table X) (V : Sub X) : Sub X := V.map (LinearMap.mulLeft F2 m)

/-- A public set whose seed is uniform in the space of strings `K`. The table `ind k` is the indicator of the set for
the seed k. -/
structure Seed (X : Type) : Type 1 where
  /-- The seeds, which form a space of strings. -/
  K : Type
  [add : AddCommGroup K]
  [bits : Bits K]
  [lin : LinearBits K]
  [fin : Finite K]
  /-- The indicator of the set for each seed. -/
  ind : K → Table X

attribute [instance] Seed.add Seed.bits Seed.lin Seed.fin

/-- The trivial seed, whose set consists of all points. -/
def Seed.none (X : Type) : Seed X := { K := Empty → F2, ind := fun _ => 1 }

end Pke.Keys
