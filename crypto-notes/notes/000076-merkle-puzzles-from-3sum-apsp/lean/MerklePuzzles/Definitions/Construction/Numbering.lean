import Mathlib

/-!
# Numbering finite types

To write out a table, or to take the parity of a point, we need an order of the positions and of the points. Residues
are numbered by their values, and pairs and vectors as the digits of a number.
-/

namespace MerklePuzzles

/-- A finite type, with a fixed numbering of its elements. The instances of Mathlib's `FinEnum` find the number of an
element by searching a list of them all. The parties have no time for that, so each numbering here is a formula. -/
class Numbered (J : Type) where
  count : ℕ
  number : J ≃ Fin count

export Numbered (count number)

variable {I J : Type} [Numbered I] [Numbered J]

instance {m : ℕ} : Numbered (Fin m) := ⟨m, .refl _⟩
instance {q : ℕ} [NeZero q] : Numbered (ZMod q) := ⟨q, (ZMod.finEquiv q).toEquiv.symm⟩
instance : Numbered (I × J) := ⟨count I * count J, (Equiv.prodCongr number number).trans finProdFinEquiv⟩
instance : Numbered (Option J) := ⟨count J + 1, (Equiv.optionCongr number).trans (finSuccEquiv _).symm⟩
instance : Numbered (I → J) := ⟨count J ^ count I, (Equiv.arrowCongr number number).trans finFunctionFinEquiv⟩

end MerklePuzzles
