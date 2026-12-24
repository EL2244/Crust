import PlainMinRank.Sanity.Broken
import PlainMinRank.Sanity.Primitives
import PlainMinRank.Sanity.Search
import PlainMinRank.Sanity.Support
import PlainMinRank.Rules.Monotone

/-!
# The definitions behave as they should

None of this is used in the proofs. It checks the map of Figure 1 against the definition of `Hard`.

* Hardness spreads upwards and to the right (`hardness_spreads`).
* It fails where the paper says that MinRank is easy (`easy_with_very_few_matrices`).
* It holds outright where the code fills the space (`hard_with_many_matrices`).
* In between it is a computational assumption (`instances_are_rare`) that no parity test refutes (`parities_are_unbiased`).
* There it implies that the secret is hard to find (`secret_is_hard_to_find`), so the two hypotheses are equivalent.

The other definitions are tested too.

* The noise may be uniform among the matrices of low rank (`hard_iff_hard_in_ball`), or among those with exactly one column
  space (`hard_iff_hard_on_subspace`).
* Too many noisy codewords reveal their common column space (`easy_with_many_codewords`).
* The scheme needs its public matrices (`insecure_without_public_matrices`).
* The primitives hold or fail at the extremes, and Ω meets all hypotheses of Theorem 24.1 but the generator (`Sanity/Primitives`).
-/

namespace PlainMinRank.Sanity
open Complexity Cryptography Filter Shared

variable {𝒞 : Circuits} {level : Growth} {x y x' y' : ℝ}

/-- The example after Theorem 1.2. The point of the hypothesis is not among the easy ones, and the conclusion has less noise. -/
theorem example_points : FewMatrices 0.15 0.9 ∧ (1 : ℝ) < 0.15 + 0.9 ∧ InRegion 1.9 0.1 := by
  norm_num [FewMatrices, InRegion]

/-- **Hardness spreads upwards and to the right,** since one can add matrices or noise to an instance. -/
theorem hardness_spreads (hard : Hard 𝒞 level (minRankAt x y)) (right : x ≤ x') (up : y ≤ y') :
    Hard 𝒞 level (minRankAt x' y') := by
  have short (x : ℝ) : PolyBounded fun n => len ((Fin (power n x) → Mat n n) × Mat n n) := by
    have := polyBounded_power x
    simp only [len_prod, len_fun, len_matrix, len_F2, Fintype.card_fin]
    fun_prop
  have factor := (PolyBounded.const 14).mul ((short x).add (.const 1))
  refine Level.of_reduces (L := level.holds) hard <| .linear (fun _ _ _ _ _ h => Circuits.Indist.mono h)
    (fun _ _ _ _ _ h => Circuits.Indist.mono h) factor (factor.mul (short x')) (.const 1) ?_
  filter_upwards [eventually_ge_atTop 1] with n one S ε pos hard
  have le {z z' : ℝ} (h : z ≤ z') : power n z ≤ power n z' :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 one) h)
  rw [Nat.cast_one, one_mul]
  exact ((Circuits.Indist.near hard pos.le (Nat.mul_add _ _ _).le).minRank_mono le_rfl le_rfl (le right) (le up)).indist
    (Nat.le_add_right _ _) (Nat.le_add_left _ _)

end PlainMinRank.Sanity
