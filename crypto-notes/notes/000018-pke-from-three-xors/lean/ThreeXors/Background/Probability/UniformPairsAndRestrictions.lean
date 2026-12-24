import ThreeXors.ThreeObjects.HintProblem.HiddenBitsOfKey
import ThreeXors.ThreeObjects.InvertingToDistinguishing.BinaryPositionsAndSelection

/-! Two ways to see that a random variable is uniform: it is a pair of independent uniform variables, or it consists of
different entries of a uniform family. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace SampleTests
open Pke CellTable LocalSamples KeySearch

/-- A pair of independent uniform variables is uniform. -/
theorem so_pair {A A' C C' : Type} [Finite A] [Nonempty A] [Finite A'] [Nonempty A'] [Finite C] [Nonempty C] [Finite C']
    [Nonempty C'] {f : A → A'} {g : C → C'} (hf : law f = unif A') (hg : law g = unif C') :
    (law fun p : A × C => (f p.1, g p.2)) = unif (A' × C') :=
  law_pair_unif (X := f) (Y := fun _ => g) hf fun _ => hg

/-- The entries of a uniform family at different indices are uniform and independent. -/
theorem so_restrict {α β Ω : Type} [Finite α] [Finite β] [Finite Ω] [Nonempty Ω] {e : α → β}
    (h : Function.Injective e) : (law fun (g : β → Ω) a => g (e a)) = unif (α → Ω) :=
  law_restrict h

end SampleTests
