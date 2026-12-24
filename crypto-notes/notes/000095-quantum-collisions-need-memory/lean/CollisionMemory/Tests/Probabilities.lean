import CollisionMemory.Model.Outputs
import Shared.Quantum.Queries.Basic

/-! # The definitions describe probabilities -/

noncomputable section
namespace CollisionMemory
open Shared.Quantum Finset
variable {X Y Out : Type} [Fintype X] [Fintype Out]

/-- On each input, the output of an algorithm has a probability distribution. -/
theorem Algorithm.exists_law (A : Algorithm X Y Out) (f : X → Y) : ∃ μ : Law Out, ∀ E, A.prob f E = μ.pr E := by
  have each (P : Program X Y Out) : ∃ μ : Law Out, ∀ E, P.prob f E = μ.pr E := by
    obtain ⟨_, _, G, out, state, prob⟩ := P.exists_queryState
    exact ⟨(state.isState f).law.map out, fun E => (prob f E).trans ((state.isState f).pr_law _).symm⟩
  choose μ prob using each
  exact ⟨Law.bind A μ, fun E => Law.ex_congr A fun P => prob P E⟩

/-- `plantedCollision` conditions on a possible event. -/
theorem distinct_pair_possible {M : ℕ} [NeZero M] (two_le : 2 ≤ M) :
    (0 : ℝ) < (unif (Fin M × Fin M)).pr fun (i, j) => i ≠ j :=
  pr_unif_pos ⟨(⟨0, by omega⟩, ⟨1, two_le⟩), Fin.ne_of_val_ne Nat.zero_ne_one⟩

/-- `randomTwoToOne` conditions on a possible event. -/
theorem twoToOne_possible {M : ℕ} [NeZero M] (even : Even M) : 0 < (unif (Fin M → Fin M)).pr IsTwoToOne := by
  obtain ⟨m, hm⟩ := even
  refine pr_unif_pos ⟨fun i => ⟨i / 2, by omega⟩, fun i => ⟨⟨i + 1 - 2 * (i % 2), by omega⟩, ?_, fun j => ?_⟩⟩
  · simp only [IsCollision, ne_eq, Fin.ext_iff]
    omega
  · simp only [IsCollision, ne_eq, Fin.ext_iff]
    omega

end CollisionMemory
