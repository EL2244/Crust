import Mathlib
import BlockCiphers.Background.FormulaDepth
import BlockCiphers.Background.PowersOfTwo

/-! The two requirements of the scheme at one length, in the form in which the reductions meet them: a natural property,
which has to be excluded, and a hard distribution of instances of the hint problem. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers
open Pke Finset Function Classical

/-- A circuit of size Z accepts half of all truth tables on μ bits and rejects those of all functions of depth D. -/
def NaturalProperty (μ D Z : ℕ) : Prop :=
  ∃ A : (V μ → F2) → F2, HasCirc A Z ∧ 1 / 2 ≤ ((unif (V μ → F2)).pr fun T => A T = 1) ∧
    ∀ T : V μ → F2, HasDepth (ι := Fin μ) T D → A T = 0

/-- A hard distribution of instances of the hint problem. A public string c₀ and n hidden bits z are drawn jointly, and
a map f of size T takes them to n strings. The instance holds the i-th string at position (i, z i) and is uniform
elsewhere. Circuits of size s compute all of z from c₀ and the instance with probability at most q. -/
def HardHintDistribution (n : ℕ) (J : Type) [Finite J] (q : ℝ) (T s : ℕ) : Prop :=
  ∃ (Ω D : Type) (_ : Finite Ω) (_ : Nonempty Ω) (_ : Bits D) (_ : Finite D) (c₀ : Ω → D) (z : Ω → V n) (f : D × V n → Fin n → J → F2),
    len D ≤ T ∧ HasCirc f T ∧ ∀ A : D × (Fin n → F2 → J → F2) → V n, HasCirc A s →
      ((unif (Ω × (Fin n → F2 → J → F2))).pr fun ω => A (c₀ ω.1, plant₂ (f (c₀ ω.1, z ω.1)) (z ω.1) ω.2) = z ω.1) ≤ q

end BlockCiphers
