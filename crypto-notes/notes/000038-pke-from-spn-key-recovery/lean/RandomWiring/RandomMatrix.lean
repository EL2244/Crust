import RandomWiring.Asymptotics
import RandomWiring.RandomMatrix.Hardness
import RandomWiring.RandomMatrix.Inversion
import RandomWiring.Scheme
import RandomWiring.Statements

/-!
# Rereading a random matrix

The cipher adds the key, applies S-boxes, multiplies by a random matrix `A`, and ends with any shallow rounds. The
attacker rereads `A` as `A' U`, where the intended matrix `A'` is uniform and the imaginary fault `U` acts right after
the S-boxes. Each of the two algorithms then finds the key (Sections 5 and 17).

* With a natural property (`broken_of_natural_property`), the fault absorbs the moves for the right guess at a key word.
  The moves for two guesses lead from a shallow table to a random one, so the property notices those for the wrong
  guess.
* With a solver (`broken_of_solver`), the fault hides one bit of each S-box output. Shares that are sent through the
  S-boxes can be read for the right guess and are lost for the wrong ones, which makes them hints for the key.

So neither algorithm exists, and the public-key scheme is secure.
-/

namespace RandomWiring
open Complexity Cryptography Filter

namespace RandomMatrix

/-- If neither algorithm exists, then the scheme is secure at all large security parameters. -/
theorem encryption_of_no_algorithms (none : ¬NaturalPropertiesExist) (hard : ∀ γ, ∀ᶠ y in atTop, ¬Easy γ y) (β : ℝ) :
    CCAEncryptionExists (AtSize (quasiPoly β)) := by
  obtain ⟨γ, E, scheme⟩ := scheme_secure_unless_easy none (le_max_right β 1)
  obtain ⟨y₀, hard⟩ := eventually_atTop.1 (hard γ)
  have room : ∀ᶠ t : ℕ in atTop, y₀ ≤ Real.logb 2 t ^ (2 / 3 : ℝ) := by growth
  refine ⟨_, _, _, E.scheme, E.efficient, ?_⟩
  filter_upwards [scheme, room, E.eventually_of_le (eventually_quasiPoly_le (le_max_left β 1))]
    with t ⟨correct, secure⟩ large weaken
  refine ⟨weaken.1 correct, weaken.2 (by_contra fun insecure => ?_)⟩
  obtain ⟨y, lower, -, easy⟩ := secure insecure
  exact hard y (Nat.cast_le.1 (large.trans lower)) easy

end RandomMatrix

/-- **Theorem 17.2.** -/
theorem encryption_from_random_columns : Statements.EncryptionFromRandomColumns := by
  intro F _ S c s ε three_le differ s_pos ε_pos gaps
  obtain ⟨C, hard⟩ := RandomMatrix.hardAtAllScales s_pos ε_pos gaps
  exact RandomMatrix.encryption_of_no_algorithms (RandomMatrix.no_natural_properties differ hard)
    (RandomMatrix.eventually_not_easy (by omega) differ hard)

/-- **Theorem 1.2.** -/
theorem encryption_from_random_matrix : Statements.EncryptionFromRandomMatrix := by
  intro F _ G c s three_le s_pos hard
  refine encryption_from_random_columns F (Equiv.inv F) c s (1 / 2) three_le
    (RandomMatrix.inversion_movesDiffer three_le) s_pos (by norm_num) ⟨2, ?_⟩
  filter_upwards [hard, eventually_ge_atTop (width F)] with m ⟨shallow, invert, hides⟩ large
  exact ⟨_, RandomMatrix.mem_hardLengths large shallow invert hides, Nat.le_mul_of_pos_right m width_pos, by nlinarith⟩

end RandomWiring
