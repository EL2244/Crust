import DeterminantPCP.Statements
import MinimumBisection.Background.Explicit
import MinimumBisection.Definitions

/-!
# The PCP that we start from (Section 6)

Evading directions, degree along a direction and quadratic constraints (Definitions 6.2 to 6.4) are defined with the
companion paper, and Theorem 6.5 is its statement `AlgebraicPCP`. Here we put that theorem in terms of distributions.
-/

noncomputable section

namespace MinimumBisection

open Complexity

export DeterminantPCP (Evading DegreeAlong QuadraticConstraint)

variable {F X : Type} [Field F] [AddCommGroup X] [Module F X] [Finite X]

/-- What Theorem 6.5 says of the directions `H` and the constraints `S` that it makes from a circuit. -/
structure IsPCP (η γ : ℝ) (H : Law X) (S : Law (QuadraticConstraint F X)) (satisfiable : Prop) : Prop where
  evading : Evading F H η
  uniform : ∀ i, S.map (·.point i) = unif X
  complete : satisfiable → ∃ f, (∀ h ∈ H.support, DegreeAlong F f 10 h) ∧ ∀ c ∈ S.support, c.Holds f
  sound : ¬satisfiable → ∀ f, γ ≤ S.pr fun c => ¬c.Holds f

variable (F) [Fintype F] [Coded F]

/-- Such a PCP over `F` can be computed from the circuit in polynomial time. -/
def HasPCP (η γ : ℝ) : Prop :=
  ∃ (m : BooleanCircuit → ℕ) (H : ∀ C, Law (Fin (m C) → F)) (S : ∀ C, Law (QuadraticConstraint F (Fin (m C) → F))),
    PolyTime m ∧ Explicit H ∧ Explicit S ∧ ∀ C, IsPCP η γ (H C) (S C) (C ∈ CircuitSAT)

theorem hasPCP (pcp : DeterminantPCP.AlgebraicPCP) {j : ℕ} (large : 23 ≤ j) (card : Fintype.card F = 4 ^ j) :
    HasPCP F (5 / 2 ^ j) (1 / 2 ^ 52) := by
  obtain ⟨S, _, time, spec⟩ := pcp F j large card
  refine ⟨fun C => (S C).dim, fun C => (S C).directions.random, fun C => (S C).constraints.random, by polytime,
    ⟨_, fun C => (S C).directions.item, by polytime, fun _ => rfl⟩,
    ⟨_, fun C => (S C).constraints.item, by polytime, fun _ => rfl⟩, fun C => ?_⟩
  obtain ⟨-, evading, uniform, complete, sound⟩ := spec C
  exact ⟨evading, uniform, by simpa [DeterminantPCP.Listing.random] using complete, sound⟩

end MinimumBisection
