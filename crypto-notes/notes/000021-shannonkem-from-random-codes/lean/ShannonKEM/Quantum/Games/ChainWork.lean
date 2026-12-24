import ShannonKEM.Quantum.Games.Stages
/-!
# The work of a search through the chain, and the games with fixed messages
-/
noncomputable section
namespace ShannonKEM.KEM
open Params

/-- What takes the place of the number of queries for a value at the end of a chain of length `κ`: the
paper's Z_ch. A classical search is slowed by a factor κ, and a quantum search by κ². -/
def Resources.chainWork (r : Resources) (κ : ℕ) : ℝ :=
  (181 / 10 * (r.asked / hashGates) + 33 * r.queries) / κ +
    1400 * (min r.queries (r.depth / 194) * r.queries) / κ ^ 2

/-- Room for halting at a query, measuring its salt and comparing it with a constant. -/
def Resources.halted (r : Resources) : Resources :=
  { r with steps := r.steps + 1024, plainGates := r.plainGates + 256 }

namespace Params
variable {P : Params} {S : ℕ} (seed ζ : Seed) (x : Fin S → P.Point)

/-- `uniformKeyGame`, for a given seed, ζ, salts and messages. -/
def uniformKeyAt (φ : P.Stage S → ℝ) : ℝ :=
  (unif (Bits (Fin P.ℓA × Fin P.k))).ex fun y => (unif P.Hash).ex fun H =>
    φ (simulatedStage H (seed ⧺ y) ζ x)

/-- `plantedGame`, for a given seed, ζ, salts and messages. -/
def plantedAt (n : Fin S) (φ : P.Stage S → ℝ) : ℝ :=
  (unif (Bits (Fin P.ℓA × Fin P.k))).ex fun y => (unif P.Hash).ex fun H => P.slotVectors.ex fun e =>
    φ (simulatedStage (plant H (seed ⧺ y) (x n) fun s => syndrome (extendedMatrix H (seed ⧺ y)) (e s))
      (seed ⧺ y) ζ x)

end Params
end ShannonKEM.KEM
