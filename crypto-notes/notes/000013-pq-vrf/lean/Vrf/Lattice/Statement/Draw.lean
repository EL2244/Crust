import Vrf.Lattice.Statement.Streams
import Vrf.Math.TableGauss.Statement
/-! # The draw of an attempt against the exact draw (the sampler's part of Lemma 6) -/
noncomputable section
namespace Vrf.Lattice.Draw
open Classical Common Vrf.Streams Vrf.Lattice.Streams Real
variable (P : Params)

/-- A state with independent coefficients, of one law in each part. -/
def parts (c z m₁ m₂ : PMF ℤ) : PMF (State P) :=
  both (each _ fun _ => c) (both (vecLaw z _) (both (blocksLaw m₁ _ _) (blocksLaw m₂ _ _)))
/-- The draw of the exact prover. -/
def exact : PMF (State P) := parts P (given (gauss √(P.var / P.κ)) Even) (gauss √P.var)
  (gauss √(P.var * P.L1.Λ)) (gauss √(P.var * P.L2.Λ))
/-- The state and the walk's coins that a uniform stream gives. -/
def drawn : PMF (State P × (Fin P.T → ℕ)) := (unif P.Stream).map fun s => (drawState P s, fun j => coin P s (P.draws + j))
/-- They are within `ε` of an exact state and independent uniform coins. -/
def Close (ε : ℝ) : Prop := statDist (drawn P) (both (exact P) (each _ fun _ => anyWord P.coin)) ≤ ε
/-- The exact draw follows the weight ρ(y) = exp(-⟨y, y⟩/2S) on states with even c. -/
def ByWeight : Prop := ∀ P : Params, 0 < P.var → 0 < P.κ → ∃ K : ℝ, 0 < K ∧ ∀ y,
  exact P y = if ∀ j, Even (y.1 j) then .ofReal (exp (-(inner y y : ℤ) / (2 * P.S)) / K) else 0
end Vrf.Lattice.Draw
