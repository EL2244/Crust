import CollisionMemory.Analysis.Taylor
import CollisionMemory.Analysis.Gram
import CollisionMemory.Model.QueryStates

/-!
# A dial (Sections 2.1 and 2.5)

A dial turns each function `g` of the input into vectors `g[α]`, one for each complex setting `α`, all in one Hilbert
space. It also turns each function `u` into an operator `u[θ]`, which is multiplication by `u` at the setting `θ`. We
describe a dial by its matrix elements, and list the few properties that the argument about segments uses. The dial for
collisions is built in the folder `Clusters`.
-/

noncomputable section
namespace CollisionMemory
open Matrix Shared.Quantum Finset ComplexConjugate

/-- A dial on the set `I` of inputs. -/
structure Dial (I : Type) where
  /-- The bilinear pairing `(v[β], g[α])`. The complex conjugate of `v[β]` is `(star v)[conj β]`. -/
  pair (β α : ℂ) : (I → ℂ) →ₗ[ℂ] (I → ℂ) →ₗ[ℂ] ℂ
  /-- The matrix element `(v[β], u[θ] g[α])`. -/
  triple (β θ α : ℂ) : (I → ℂ) →ₗ[ℂ] (I → ℂ) →ₗ[ℂ] (I → ℂ) →ₗ[ℂ] ℂ
  /-- Everything is analytic in the settings. -/
  entire : ∀ v u g, Entire fun z : ℂ × ℂ × ℂ => triple z.1 z.2.1 z.2.2 v u g
  /-- A state that ignores the input does not move. -/
  pair_one : ∀ β α, pair β α 1 1 = 1
  /-- The operator `1[θ]` is the identity. -/
  triple_one : ∀ β θ α v g, triple β θ α v 1 g = pair β α v g
  /-- `u[θ] g[θ] = (u g)[θ]`. -/
  triple_self : ∀ β θ v u g, triple β θ θ v u g = pair β θ v (u * g)
  /-- A real setting describes an experiment: the operator `|u|²[θ]` is positive. -/
  positive : ∀ (θ : ℝ) (u : I → ℂ),
    IsGram fun p q : ℂ × (I → ℂ) => triple (conj p.1) θ q.1 (star p.2) (star u * u) q.2

namespace Dial
variable {I L O E : Type} [Fintype L] [Fintype O] [Fintype E] (dial : Dial I)

/-- The inner product of the states `G'[conj β]` and `G[α]`. -/
def overlap (G' G : I → Ket E) (β α : ℂ) : ℂ := ∑ e, dial.pair β α (star fun f => G' f e) fun f => G f e

/-- The **size** `‖G[θ]‖` of a state. -/
def size (G : I → Ket E) (θ : ℂ) : ℝ := √(dial.overlap G G (conj θ) θ).re

/-- The matrix element `F(β, θ, α)` of the segment `U[θ]`, between the past `G[α]` and the state `G'[conj β]`. -/
def matrixElement (G' : I → Ket (O × E)) (U : I → Matrix O L ℂ) (G : I → Ket (L × E)) (β θ α : ℂ) : ℂ :=
  ∑ o, ∑ a, ∑ e, dial.triple β θ α (star fun f => G' f (o, e)) (fun f => U f o a) fun f => G f (a, e)

end Dial

open LinearMap (funLeft) in
/-- The dial for an input that is computed from another one. -/
def Dial.map {I J : Type} (dial : Dial I) (φ : I → J) : Dial J where
  pair β α := (dial.pair β α).compl₁₂ (funLeft ℂ ℂ φ) (funLeft ℂ ℂ φ)
  triple β θ α :=
    ((dial.triple β θ α).compl₁₂ (funLeft ℂ ℂ φ) (funLeft ℂ ℂ φ)).compr₂ (LinearMap.lcomp ℂ ℂ (funLeft ℂ ℂ φ))
  entire _ _ _ := dial.entire _ _ _
  pair_one := dial.pair_one
  triple_one β θ α _ _ := dial.triple_one β θ α _ _
  triple_self β θ _ _ _ := dial.triple_self β θ _ _ _
  positive θ u := (dial.positive θ (u ∘ φ)).comp fun p : ℂ × (J → ℂ) => (p.1, p.2 ∘ φ)

end CollisionMemory
