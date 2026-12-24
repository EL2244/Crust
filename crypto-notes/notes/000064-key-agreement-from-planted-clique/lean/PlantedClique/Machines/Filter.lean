import PlantedClique.Filter
import PlantedClique.Machines.Probabilities

/-!
# The coins of the filter

The filter of Definition 9.1 gives a party a strength, which we treat as a real number. A machine cannot keep a real
number between two messages, so it keeps the coins from which the strength is computed.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Cryptography Finset

/-- The coins that say in which steps of the filter the strength is halved, and the sign τ. -/
def filterCoins (k D : ℕ) : Law ((Fin D → Bool) × Bool) :=
  (unif (Fin D → Bool)).bind fun halve =>
    (randomSign (∏ j, if halve j then 1 else -(1 / 2) ^ (k + j + 1))).map fun τ => (halve, τ)

/-- The strength that these coins give. -/
def filterStrength {D : ℕ} (r₀ : ℝ) (halve : Fin D → Bool) : ℝ := r₀ * ∏ j, if halve j then 1 / 2 else 1

/-- Together they make up the filter. -/
theorem filterLaw_eq (k D : ℕ) (r₀ : ℝ) :
    filterLaw k D r₀ = (filterCoins k D).map fun (halve, τ) => (filterStrength r₀ halve, τ) := rfl

variable {α : Type} {e : α → Tree} {k D : α → ℕ}

/-- A machine can draw these coins. -/
@[ptime] theorem papprox_filterCoins (hk : PTime e k) (hD : PTime e D) :
    PApprox e fun a => filterCoins (k a) (D a) := by
  unfold filterCoins
  polytime

end PlantedClique
