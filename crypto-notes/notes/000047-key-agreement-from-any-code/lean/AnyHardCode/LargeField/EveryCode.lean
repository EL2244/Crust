import AnyHardCode.LargeField.CrudeBounds
import AnyHardCode.LargeField.Reduction
import AnyHardCode.LargeField.Tests

/-! # Every code over a prime field larger than its length

The proof of the main theorem has four steps.

1. `staircase`: averaging a projector refutes the first line.
2. `exists_protocol_of_refutation`: a refutation can be run as a conversation, and whoever breaks it can read the first line.
3. `plant_splits`: whoever reads the first line can split a color, as long as no projector fits the colors.
4. `exists_solver_of_tests`: once a projector fits, graph isomorphism unmasks the copy. -/

set_option synthInstance.maxSize 1024

noncomputable section
namespace AnyHardCode
open Complexity LargeField LinearCode

/-- **Theorems 1.2 and 6.1.** -/
theorem every_code : Statements.EveryCode := by
  have field := Shape.pring_code
  -- Steps 1 and 2. The parties run the staircase of their code.
  obtain ⟨C, work⟩ := staircase_work
  obtain ⟨P, simulate, loss, parties, sends, error, simulation, polynomial, reads⟩ :=
    exists_protocol_of_refutation field (d := fun x => staircaseOf x) (t := fun x => x.1.precision) (by by_parts) work
      (by by_parts) (by by_parts)
  -- Step 3. A test plants its input at one edge of the first line, and simulates the rest of the session.
  have tests : GivesTests P := by
    refine ⟨fun x i => plant (ofGenerator x.2) (simulate x) i.1 i.2.1 i.2.2,
      fun x => loss x * (2 * Fintype.card (Edge (ZMod x.1.p) x.1.n)), by by_parts, by by_parts, fun x E ε nonneg breaks => ?_⟩
    have gap := lt_of_add_lt_add_left (breaks.trans_le (reads x E))
    rw [Nat.cast_mul, mul_assoc, Nat.cast_mul, Nat.cast_ofNat] at gap
    exact plant_splits nonneg (lt_of_mul_lt_mul_left gap (Nat.cast_nonneg _))
  -- Step 4. The solver splits colors until none is left to split, and asks for an isomorphism.
  have reduction := tests.machineReduction
  exact ⟨P, parties, fun x => (error x).trans (one_div_pow_le_one_div_pow_of_le one_le_two x.1.n_le_precision),
    reduction, reduction.circuitReduction, crudeBounds_of_sends sends⟩

end AnyHardCode
