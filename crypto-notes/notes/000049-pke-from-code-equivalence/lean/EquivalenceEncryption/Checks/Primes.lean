import EquivalenceEncryption.Implementation.Parameters
import EquivalenceEncryption.Statements
import Shared.Complexity.PolyTime.Binary.ZMod
import Shared.LinearAlgebra.GrowthTactic

/-! # There are primes that meet the hypothesis of the main theorem

By Bertrand's postulate, the largest prime up to `2 c n²` exceeds `c n²`. It is found by trial division. -/

noncomputable section
namespace EquivalenceEncryption
open Complexity Filter

/-- The largest odd prime up to `m`, or 3 if there is none. -/
def primeUpTo (m : ℕ) : OddPrime :=
  have spec := Nat.findGreatest_spec (P := fun q => q.Prime ∧ q ≠ 2) (le_max_left 3 m) ⟨Nat.prime_three, by decide⟩
  ⟨Nat.findGreatest (fun q => q.Prime ∧ q ≠ 2) (max 3 m), spec.1, spec.2⟩

theorem primeUpTo_le {m : ℕ} (large : 3 ≤ m) : (primeUpTo m).val ≤ m := (Nat.findGreatest_le _).trans (max_le large le_rfl)

theorem lt_primeUpTo {m : ℕ} (large : 2 ≤ m) : m < (primeUpTo (2 * m)).val := by
  obtain ⟨q, prime, above, below⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  exact above.trans_le (Nat.le_findGreatest (le_max_of_le_right below) ⟨prime, by omega⟩)

theorem large_primes_exist : LargePrimesExist := fun c positive => by
  have square (k : ℕ) : (4 * k) ^ 2 ≤ c * (4 * k) ^ 2 := Nat.le_mul_of_pos_left _ positive
  have two {k : ℕ} (pos : 0 < k) : 2 ≤ c * (4 * k) ^ 2 :=
    ((show 2 ≤ 4 * k by omega).trans (Nat.le_self_pow two_ne_zero _)).trans (square k)
  have computable : BTime enc fun k : ℕ => (primeUpTo (2 * (c * (4 * k) ^ 2))).val :=
    PTime.btime (by simp only [primeUpTo]; polytime)
  refine ⟨fun k => primeUpTo (2 * (c * (4 * k) ^ 2)), ⟨PTime.polyTime computable, 1, one_pos, ?_⟩,
    fun k pos => ⟨lt_primeUpTo (two pos), primeUpTo_le (by linarith [two pos])⟩⟩
  have slower : ∀ᶠ k : ℕ in atTop, 1 * (4 * k / Real.log (4 * k)) ^ 2 ≤ (4 * k : ℝ) ^ 2 := by growth
  filter_upwards [slower, eventually_gt_atTop 0] with k slower pos
  exact slower.trans (by exact_mod_cast (square k).trans (lt_primeUpTo (two pos)).le)

theorem parameters_are_allowed : ParametersAreAllowed := by
  refine ⟨fun p n large => ⟨⟨entryBound_le p n, ?_⟩, fun B h => le_entryBound h.1 h.2⟩, fun p hp => ?_⟩
  · by_cases zero : entryBound p n = 0
    exacts [zero ▸ large, entryBound_spec zero]
  · filter_upwards [hp.four_le_entryBound] with k wide
    exact ⟨⟨p k, 4 * k, _, tableCount (4 * k) (entryBound (p k) (4 * k)), wide, two_mul_entryBound_lt _ _⟩, rfl, rfl, rfl, rfl⟩

end EquivalenceEncryption
