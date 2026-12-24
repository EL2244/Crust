import Superlinear.DataMovement
import Superlinear.Predictors
import Superlinear.Quantum
import Superlinear.Quantum.Dilation
import Superlinear.Language
import Superlinear.Sorting
import Superlinear.LinearSystems

/-! # P does not have circuits of linear size

The proof is one chain. Each link has a file of its own, whose opening comment tells its story.

1. If signed sums could move data cheaply, every repetitive sum could be halved, which diagonalization forbids
   (`DataMovement.lean`, Part II of the paper).
2. A signed sum that predicted a parity of permuted words, however weakly, could be built up into such cheap data
   movement (`Predictors.lean`, Sections 16 to 19).
3. The expected output of a quantum circuit is as good as a signed sum over its paths (`Quantum.lean`, Section 20).
4. A small circuit for any of the three hard problems would be a predictor (`Language.lean`, `Sorting.lean`,
   `LinearSystems.lean`). -/

namespace Superlinear

/-- **Theorem 16.2**, from Theorem 7.8. Small signed sums cannot predict the parity. -/
theorem signed_predictor_bound : SignedPredictorBound := no_cheap_data_movement.signedPredictorBound

/-- **Theorem 20.1.** Nor can small quantum circuits. -/
theorem quantum_predictor_bound : QuantumPredictorBound := quantumPredictorBound_of_signed signed_predictor_bound

/-- **Theorem 7.4.** A uniform permutation is a butterfly of one layer, and a Boolean circuit is a quantum circuit. -/
theorem guessing_is_hard : GuessingIsHard := guessingIsHard_of_quantum quantum_predictor_bound

/-- **Theorem 1.1.** A circuit for the language would compute the parity. -/
theorem lookupParity_is_hard : LookupParityIsHard := guessing_is_hard.lookupParity

/-- **The theorem of the front page.** -/
theorem superlinear_bound : SuperlinearBound := lookupParity_is_hard.superlinear

/-- **The title.** -/
theorem no_linear_circuits : NoLinearCircuits := superlinear_bound.not_linear

/-- **Theorem 1.2.** A sorting circuit would compute the parity too. -/
theorem sorting_is_hard : SortingIsHard := guessing_is_hard.sorting

open Filter in
/-- There are infinitely many lengths at which sorting a list and guessing a parity of it are both hard. -/
theorem sorting_and_guessing_are_hard : ∃ c > (0 : ℝ), ∀ k, ∃ᶠ w : ℕ in atTop,
    NeedsMoreThan k (Sorts w) ((w : ℝ) ^ (1 + c) * 2 ^ w) ∧
      ∀ κ : ℕ, κ ≤ (w : ℝ) ^ c → NoPredictor k 1 w κ (2 ^ (-(2 ^ w / w) : ℝ)) := by
  obtain ⟨δ, hδ, hard⟩ := guessing_is_hard 1
  refine ⟨δ / 2, by linarith, fun k => frequently_atTop.2 fun w₀ => ?_⟩
  have large : ∀ᶠ p : ℕ in atTop, (w₀ : ℝ) ≤ (p : ℝ) ^ δ ∧ (p : ℝ) ^ (δ / 2) + 9 ≤ (p : ℝ) ^ δ := by growth
  obtain ⟨p, ⟨d, w, hd, hw, le_d, d_le, w_le, none⟩, w₀_le, room⟩ := ((hard (max k 3)).and large).exists
  replace none := none 1 ⟨0, rfl⟩
  replace hd := Nat.pos_of_isPowerOfTwo hd
  replace hw := Nat.pos_of_isPowerOfTwo hw
  have root : (w : ℝ) ^ (δ / 2) + 9 ≤ d := le_trans (by gcongr) (room.trans le_d)
  have weaker : (2 : ℝ) ^ (-((1 : ℕ) * 2 ^ w / d) : ℝ) ≤ 2 ^ (-(2 ^ w / w) : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_)
    rw [Nat.cast_one, one_mul]
    gcongr
  refine ⟨w, by exact_mod_cast (w₀_le.trans le_d).trans (Nat.cast_le.2 d_le),
    (none.sorting (threshold_le_third one_pos hd d_le) hw).mono ?_, fun κ small => ?_⟩
  · rw [Real.rpow_add (by exact_mod_cast hw), Real.rpow_one, mul_comm (w : ℝ), mul_assoc, pow_one]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have fewer : κ * (1 * w * 2 ^ w) ≤ d ^ 1 * (1 * w * 2 ^ w) :=
      Nat.mul_le_mul_right _ (by rw [pow_one]; exact_mod_cast (by linarith : (κ : ℝ) ≤ d))
    exact ⟨fun labels guess circuit => (none.boolean labels guess (circuit.mono fewer)).trans_le weaker,
      fun labels guess circuit =>
        (none.quantum labels guess ((circuit.mono fewer).mono_arity (le_max_left k 3))).trans_le weaker⟩

/-- **Theorem 1.3.** A solver correlates with a bilinear form of high rank in the permuted words, and a change of basis
makes it a predictor. -/
theorem solving_is_hard : SolvingIsHard := solvingIsHard_of_quantumPredictorBound quantum_predictor_bound

/-- Stinespring's dilation, gate by gate (`Quantum/Dilation.lean`). -/
theorem channels_add_nothing : ChannelsAddNothing := fun _ _ _ _ _ _ _ => HasChannelCirc.hasQuantumCirc

/-- So each bound holds for circuits of channels with mixed advice. Here, for example, is Theorem 1.1. -/
theorem lookupParity_is_hard_for_channels : ∃ c > (0 : ℝ), ∀ k, ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (f : (Fin n → Bool) → Law Bool) (s : ℕ), HasChannelCirc k f s →
      (∀ x, 2 / 3 ≤ (f x).pr (· = Complexity.atLength lookupParity n x)) → n * Real.logb 2 n ^ c < s := by
  obtain ⟨-, c, pos, hard⟩ := lookupParity_is_hard
  exact ⟨c, pos, fun k => (hard (3 * k)).mono fun n needs f s circuit => needs.quantum f s circuit.hasQuantumCirc⟩

end Superlinear
