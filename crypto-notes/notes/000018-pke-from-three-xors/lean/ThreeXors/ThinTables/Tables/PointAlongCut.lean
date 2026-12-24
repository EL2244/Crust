import ThreeXors.Background.Library
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey

/-! A point is the sum of its parts on the two sides of a cut. This is how a point is split into a row and an address of
the lookup matrix in the proof of Proposition 18.26. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.LocalGenerators
open Filter Notions Pke.Keys Pke.IndependentFactors

/-- A point is the sum of its part outside Z and its part inside Z. -/
theorem zeroOn_add_zeroOn_compl {n : ℕ} (Z : Finset (Fin n)) (x : V n) : zeroOn Z x + zeroOn Zᶜ x = x := by
  funext c
  by_cases h : c ∈ Z <;> simp [zeroOn, h]

end Pke.LocalGenerators
