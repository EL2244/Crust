import CollisionMemory.Analysis.Exponential

/-!
# The contribution of the clusters with one value (Section 6.3)

In the paper a character becomes the vector `χ[α] = exp(c_α) e(b_α)` of a Fock space. So the pairing of two characters,
and the matrix element of a third between them, are exponentials. This file writes out their exponents. A character
enters through the set `A` of its exposed positions, with `σ = -|A|` and `w · w' = |A ∩ A'|`.
-/

noncomputable section
namespace CollisionMemory
open Finset Complex
variable {X : Type} [DecidableEq X]

/-- The mixed difference (e^{βP' + αP + βαQ} - e^{βP'} - e^{αP} + 1)/(βα), with its singularities removed. -/
def mixedSlope (β P' α P Q : ℂ) : ℂ := exp (β * P' + α * P) * expSlope (β * α) Q + expSlope β P' * expSlope α P

/-- The number `c_α`. For real `α` there are `α⁻²` clusters on average, and each misses `A` with probability `exp(-α²|A|)`.
So all of them miss it with probability `exp c_α`. -/
def meanExponent (α : ℂ) (A : Finset X) : ℂ := expSlope (α ^ 2) (-A.card)

/-- The pairing `(b'_β, b_α)`. -/
def link (β α : ℂ) (A' A : Finset X) : ℂ := mixedSlope β (-(β * A'.card)) α (-(α * A.card)) (A' ∩ A).card

/-- The exponent of `(χ'[β], χ[α])`. -/
def pairExponent (β α : ℂ) (A' A : Finset X) : ℂ := meanExponent β A' + meanExponent α A + link β α A' A

/-- The exponent of `(χ'[β], χ''[θ] χ[α])`, where `χ''` has the exposed set `U` (Lemma 6.9). -/
def tripleExponent (β θ α : ℂ) (A' U A : Finset X) : ℂ :=
  meanExponent β A' + meanExponent θ U + meanExponent α A + link β θ A' U + link θ α U A +
    exp (θ ^ 2 * -U.card) * mixedSlope β (θ * (A' ∩ U).card - β * A'.card) α (θ * (U ∩ A).card - α * A.card)
      ((A' ∩ A).card - (A' ∩ U ∩ A).card)

end CollisionMemory
