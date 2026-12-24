import DenseCNF.Lines
import Shared.Probability.Basic
/-!
# Closures and adversaries (Section 8.1)

An adversary has to deal only with the spaces of a family `𝓛` that is closed under sums and intersections. For Res(⊕)
this is `⊤`, the family of all spaces, and for resolution it is `variableSpaces`.
-/
namespace DenseCNF
open ProofSystems

section
variable {E : Type} [AddCommGroup E] [Module 𝔽₂ E]

/-- The spaces that have a closure. -/
structure Fits (𝓛 : Sublattice (Space E)) (L : ℝ) (X : Space E) : Prop where
  mem : X ∈ 𝓛
  dim_le : dim X ≤ L

/-- **Definition 8.1.** An `(L, β)`-closure. The adversary answers the forms of `cl X` whenever it answers those
of `X`. -/
structure Closure (𝓛 : Sublattice (Space E)) (L β : ℝ) where
  cl : Space E → Space E
  cl_mem : ∀ X, Fits 𝓛 L X → cl X ∈ 𝓛
  le_cl : ∀ X, Fits 𝓛 L X → X ≤ cl X
  dim_cl_le : ∀ X, Fits 𝓛 L X → dim (cl X) ≤ β * dim X
  cl_le_cl : ∀ X Y, Fits 𝓛 L X → Fits 𝓛 L Y → X ≤ cl Y → cl X ≤ cl Y

variable [Finite E] {𝓛 : Sublattice (Space E)} {L β : ℝ} (closure : Closure 𝓛 L β) {X Y : Space E}

theorem Closure.cl_mono (hX : Fits 𝓛 L X) (h : X ≤ Y) (hY : Fits 𝓛 L Y) : closure.cl X ≤ closure.cl Y :=
  closure.cl_le_cl X Y hX hY (h.trans (closure.le_cl Y hY))

theorem Closure.cl_bot (h : Fits 𝓛 L ⊥) : closure.cl ⊥ = ⊥ := dim_eq_zero.1 (by simpa using closure.dim_cl_le ⊥ h)

end

/-- **Definition 8.2.** An `(L, β, μ)`-adversary for `Φ`. It can hold answers to any `L` forms without being caught,
and each new independent answer has about `μ` bits of entropy. -/
structure Adversary {V : Type} [DecidableEq V] (𝓛 : Sublattice (Space (Form V))) (Φ : List (LinearClause V))
    (L β μ : ℝ) extends Closure 𝓛 L β where
  /-- `Good W x`: the answers that the point `x` gives to the closed space `W` are good. -/
  Good : Space (Form V) → Point (Form V) → Prop
  empty : ∀ x, Good ⊥ x
  restriction : ∀ X Y x, Fits 𝓛 L X → Fits 𝓛 L Y → cl X ≤ cl Y → Good (cl Y) x → Good (cl X) x
  consistency : ∀ X x, Fits 𝓛 L X → Good (cl X) x → ∀ C ∈ Φ, span C ≤ cl X → TrueAt x C
  extension : ∀ X Y x, Fits 𝓛 L X → Fits 𝓛 L Y → cl X ≤ cl Y → Good (cl X) x →
    ∃ answers : Law (Point (Form V)), (∀ y ∈ answers.support, Agree (cl X) x y ∧ Good (cl Y) y) ∧
      ∀ Q ∈ 𝓛, Q ≤ cl Y → ∀ guess, answers.pr (Agree Q guess) ≤ 4 * 2 ^ (-μ * dimOver Q (cl X))

end DenseCNF
