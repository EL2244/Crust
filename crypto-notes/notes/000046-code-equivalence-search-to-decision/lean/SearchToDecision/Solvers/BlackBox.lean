import SearchToDecision.Circuits.Polynomial

/-!
# From operations back to gates

The distinguisher becomes the oracle of a machine. If it is itself a circuit, each call is replaced by a copy of that circuit.
-/

noncomputable section
namespace SearchToDecision
open Complexity Cryptography
open Fintype (card)

variable {F : Type} [Field F] [Fintype F] [Bits F] {n k n' k' : ℕ} {S S' T T' s ε ε' p p' : ℝ}

theorem Solvable.mono (solvable : Solvable F n k S p) (size : S ≤ S') (chance : p' ≤ p) : Solvable F n k S' p' :=
  solvable.imp fun _ h => ⟨h.1.mono (Nat.floor_mono size), chance.trans h.2⟩

theorem Distinguishable.mono (test : Distinguishable F n k S ε) (size : S ≤ S') (gap : ε' ≤ ε) : Distinguishable F n k S' ε' :=
  test.imp fun _ h => ⟨h.1.mono (Nat.floor_mono size), gap.trans h.2⟩

theorem BlackBoxReduction.mono (reduction : BlackBoxReduction F n k ε n' k' T p) (size : T ≤ T') (chance : p' ≤ p) :
    BlackBoxReduction F n k ε n' k' T' p' := fun D gap =>
  (reduction D gap).imp fun _ h => ⟨h.1.mono (Nat.floor_mono size), chance.trans h.2⟩

/-- To give a reduction, it suffices to build a solver on a machine that can call the distinguisher. -/
theorem BlackBoxReduction.of_machine [Faithful F] (width : ℕ)
    (solver : ∀ (M : Machine F) (D : Input F n k → Bool), M.width = width → M.Computes D 1 → ε ≤ advantage D →
      ∃ A : Input F n' k' → MonomialMap F (Fin n'), M.Computes A s ∧ p ≤ success A) :
    BlackBoxReduction F n k ε n' k' (s * (width + card F + len F) ^ 40) p := fun D gap => by
  let M : Machine F := { Query := Input F n k, oracle := D, width, faithful := inferInstance }
  obtain ⟨_, ⟨A, gates, circuit, rfl, cost⟩, chance⟩ := solver M D rfl (Machine.Computes.oracle (M := M)) gap
  push_cast [M.unit_eq, Machine.size] at cost
  exact ⟨A, circuit.mono (Nat.le_floor cost), chance⟩

/-- Substituting a circuit for the oracle. -/
theorem BlackBoxReduction.solvable (reduction : BlackBoxReduction F n k ε n' k' T p) (test : Distinguishable F n k S ε)
    (hT : 0 ≤ T) (hS : 0 ≤ S) : Solvable F n' k' (T * (S + 1)) p := by
  obtain ⟨D, size, gap⟩ := test
  obtain ⟨A, circuit, chance⟩ := reduction D gap
  refine ⟨A D, (circuit.hasCirc_fixed size).mono (Nat.le_floor ?_), chance⟩
  push_cast
  grw [Nat.floor_le hT, Nat.floor_le hS]

end SearchToDecision
