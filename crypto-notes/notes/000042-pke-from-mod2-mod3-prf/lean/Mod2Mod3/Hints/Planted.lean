import Mod2Mod3.Definitions
import Shared.Complexity.Circuit.Boolean

/-! # Random instances of the hint problem

Each hidden bit has two labels. The one that it selects is a function of all the hidden bits, and the other is uniform. -/

namespace Mod2Mod3
open Complexity Cryptography

/-- The table of labels of Definition 9.3, for the hidden bits v. The label that bit i selects is `selected i`, and its other
label is taken from the coins r. -/
def labelTable {I L : Type} (selected : I → L) (v : I → F2) (r : I → F2 → L) : I → F2 → L :=
  fun i b => if b = v i then selected i else r i b

/-- Definition 10.1(c), with any bound p on the probability of success. There are a random parameter ρ, N random hidden
bits and a map g of size T for the selected labels, whose bits are indexed by J. No circuit of size S finds the hidden bits
from the instance with probability above p. -/
def HardInstances (N : ℕ) (J : Type) [Finite J] (T S : ℕ) (p : ℝ) : Prop :=
  ∃ (Ω Param : Type) (_ : Finite Ω) (_ : Nonempty Ω) (_ : Bits Param) (_ : Finite Param)
    (ρ : Ω → Param) (hidden : Ω → Str N) (g : Param × Str N → Fin N → J → F2), len Param ≤ T ∧ HasCirc g T ∧
    ∀ A : Param × (Fin N → F2 → J → F2) → Str N, HasCirc A S →
      ((unif (Ω × (Fin N → F2 → J → F2))).pr fun ω =>
        A (ρ ω.1, labelTable (g (ρ ω.1, hidden ω.1)) (hidden ω.1) ω.2) = hidden ω.1) ≤ p

theorem HardInstances.mono {N T T' S S' : ℕ} {J : Type} [Finite J] {p p' : ℝ} (h : HardInstances N J T S p)
    (hT : T ≤ T') (hS : S' ≤ S) (hp : p ≤ p') : HardInstances N J T' S' p' := by
  obtain ⟨Ω, Param, _, _, _, _, ρ, hidden, g, short, small, hard⟩ := h
  exact ⟨Ω, Param, ‹_›, ‹_›, ‹_›, ‹_›, ρ, hidden, g, short.trans hT, small.mono hT,
    fun A size => (hard A (size.mono hS)).trans hp⟩

end Mod2Mod3
