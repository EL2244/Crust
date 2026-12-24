import OwnKey.Background.Lengths
import OwnKey.Ideal.AllAdversaries
import OwnKey.Ideal.AllCircuits
import OwnKey.Ideal.Existence
import OwnKey.Ideal.HashFunction
import Shared.Probability.Measure.Distance

/-! # Ideal primitives (Section 10)

The counter mode of an ideal cipher is circular secure, even against adversaries that depend on the cipher. The proof
has the three steps of the paper.

1. `OneGame`: a fixed adversary has a small advantage on average, even if some of the permutations are fixed.
2. `ManyGames`: so it cannot win many games in a row, and hence it has a small advantage for nearly every cipher.
3. `AllAdversaries`: there are so few adversaries that nearly every cipher resists them all.

Proposition 10.2 is in `Ideal.MixedCipher`, and `AllCircuits` extends it in the same way to circuits that depend on P.
Finally, `Existence` and `HashFunction` use the second step again to test the other definitions of security. -/

namespace OwnKey
open Complexity Cryptography Filter MeasureTheory
open ProbabilityTheory (HasLaw)

/-- **An ideal cipher is circular secure.** -/
theorem ideal_cipher_is_circular_secure : Statements.IdealCipherIsCircularSecure := by
  intro m polynomial pos
  -- Measure everything in powers of M = 2^(n/63).
  have sizes : ∀ᶠ n : ℕ in atTop, m n ≤ 2 ^ (n / 63) ∧ n ≤ 2 ^ (n / 63) ∧
      ⌈(2 : ℝ) ^ (n / 7 : ℝ)⌉₊ ≤ (2 ^ (n / 63)) ^ 10 ∧ (2 ^ (n / 63)) ^ 60 ≤ 2 ^ n := by growth
  filter_upwards [sizes, pos, eventually_ge_atTop 8] with n ⟨m_le, n_le, size, room⟩ pos large
  refine le_trans (Law.pr_mono _ fun O => mt fun secure => secure.mono (Nat.floor_le_ceil _) ?_)
    (all_adversaries pos (by omega) (Nat.ceil_pos.2 (by positivity)) (large.trans n_le) m_le n_le size room)
  rw [neg_div, Real.rpow_neg zero_le_two, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (Nat.le_ceil _)

/-- **Proposition 10.1.** The probabilities of failure have a finite sum, so the Borel–Cantelli lemma applies. -/
theorem ideal_cipher_is_almost_surely_circular_secure : Statements.IdealCipherIsAlmostSurelyCircularSecure := by
  intro m polynomial pos Ω _ Pr O ideal
  let Broken (n : ℕ) (O : CipherOracle (m n) n) : Prop :=
    ¬CircularSecureWithGates O ⌊(2 : ℝ) ^ (n / 7 : ℝ)⌋₊ (2 ^ (-n / 7 : ℝ))
  have probability (n : ℕ) : Pr {ω | Broken n (O n ω)} = .ofReal ((idealCipher _ _).pr (Broken n)) := by
    rw [(ideal n).measure_eq .of_discrete, ← ofReal_measureReal, Law.toMeasure_real _ .of_discrete]
    rfl
  have summable : Summable fun n => (idealCipher _ _).pr (Broken n) :=
    summable_geometric_two.of_norm_bounded_eventually_nat <| (ideal_cipher_is_circular_secure m polynomial pos).mono
      fun n rare => by rwa [Real.norm_of_nonneg (Law.pr_nonneg ..), one_div_pow]
  have finite : ∑' n, Pr {ω | Broken n (O n ω)} ≠ ⊤ := by simpa only [probability] using summable.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem finite] with ω unbroken using unbroken.mono fun _ => not_not.1

/-- Independent ciphers meet the hypothesis of that statement. -/
theorem independent_ideal_ciphers (m : ℕ → ℕ) (n : ℕ) : HasLaw (· n) (idealCipher (Key (m n) n) (Str n)).toMeasure
    (.infinitePi fun n => (idealCipher (Key (m n) n) (Str n)).toMeasure) :=
  (measurePreserving_eval_infinitePi (fun n => (idealCipher (Key (m n) n) (Str n)).toMeasure) n).hasLaw

/-- For large n, all but a fraction 2^-n of all P resist the circuits of size 2^(n/8) that depend on them. -/
theorem most_permutations_resist_circuits : ∀ᶠ n : ℕ in atTop, ((unif (Equiv.Perm (Str n))).pr fun P =>
    ¬MixedCipherIsSecureWithGates P ⌊(2 : ℝ) ^ (n / 8 : ℝ)⌋₊ (2 ^ (-n / 8 : ℝ))) ≤ 1 / 2 ^ n := by
  have sizes : ∀ᶠ n : ℕ in atTop, n ≤ 2 ^ (n / 81) ∧ ⌈(2 : ℝ) ^ (n / 8 : ℝ)⌉₊ ≤ (2 ^ (n / 81)) ^ 11 ∧
      (2 ^ (n / 81)) ^ 80 ≤ 2 ^ n := by growth
  filter_upwards [sizes, eventually_ge_atTop 8] with n ⟨n_le, size, room⟩ large
  refine le_trans (Law.pr_mono _ fun P => mt fun secure => secure.mono (Nat.floor_le_ceil _) ?_)
    (all_circuits (Nat.ceil_pos.2 (by positivity)) (large.trans n_le) n_le size room)
  rw [neg_div, Real.rpow_neg zero_le_two, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (Nat.le_ceil _)

/-- **The end of Section 10.** -/
theorem mixed_cipher_resists_circuits_that_depend_on_P : Statements.MixedCipherResistsCircuitsThatDependOnP := by
  intro Ω _ Pr P ideal
  let Broken (n : ℕ) (P : Equiv.Perm (Str n)) : Prop :=
    ¬MixedCipherIsSecureWithGates P ⌊(2 : ℝ) ^ (n / 8 : ℝ)⌋₊ (2 ^ (-n / 8 : ℝ))
  have oracle (n : ℕ) (P : Equiv.Perm (Str n)) : (∃ P', bothWays P' = bothWays P ∧ Broken n P') ↔ Broken n P :=
    ⟨fun ⟨P', same, broken⟩ => (Equiv.ext fun x => congrFun same (true, x) : P' = P) ▸ broken, fun h => ⟨P, rfl, h⟩⟩
  have probability (n : ℕ) : Pr {ω | Broken n (P n ω)} = .ofReal ((unif _).pr (Broken n)) := by
    have measured := (ideal n).measure_eq (p := fun O => ∃ P', bothWays P' = O ∧ Broken n P') .of_discrete
    rw [← ofReal_measureReal (μ := Law.toMeasure _), Law.toMeasure_real _ .of_discrete] at measured
    simp only [oracle] at measured
    exact measured.trans (congrArg _ (Law.pr_congr (unif _) (oracle n)))
  have summable : Summable fun n => (unif _).pr (Broken n) :=
    summable_geometric_two.of_norm_bounded_eventually_nat <| most_permutations_resist_circuits.mono
      fun n rare => by rwa [Real.norm_of_nonneg (Law.pr_nonneg ..), one_div_pow]
  have finite : ∑' n, Pr {ω | Broken n (P n ω)} ≠ ⊤ := by simpa only [probability] using summable.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem finite] with ω unbroken using unbroken.mono fun _ => not_not.1

/-- Independent permutations meet the hypothesis of that statement. -/
theorem independent_ideal_permutations : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Pr : Measure Ω)
    (P : (n : ℕ) → Ω → Equiv.Perm (Str n)),
    ∀ n, HasLaw (fun ω => bothWays (P n ω)) (idealPermutation (Str n)).toMeasure Pr := by
  letI (n : ℕ) : MeasurableSpace (Equiv.Perm (Str n)) := ⊤
  have (n : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Str n)) := ⟨fun _ => trivial⟩
  refine ⟨_, inferInstance, .infinitePi fun n => (unif (Equiv.Perm (Str n))).toMeasure, fun n ω => ω n, fun n => ?_⟩
  have oracle : HasLaw bothWays (idealPermutation (Str n)).toMeasure (unif (Equiv.Perm (Str n))).toMeasure :=
    ⟨Measurable.of_discrete.aemeasurable, Measure.ext fun s measurable => by
      rw [Measure.map_apply .of_discrete measurable, ← ofReal_measureReal, ← ofReal_measureReal (s := s),
        Law.toMeasure_real _ .of_discrete, Law.toMeasure_real _ measurable]
      rfl⟩
  exact oracle.fun_comp (measurePreserving_eval_infinitePi (fun n => (unif (Equiv.Perm (Str n))).toMeasure) n).hasLaw

/-- For every exponent below 1, some keyed function is circular secure. -/
theorem exists_circularSecure {s : ℝ} (pos : 0 < s) (below : s < 1) :
    ∀ᶠ n in atTop, ∃ E : Key 1 n → Str n → Str n, ∀ Z ≤ subexponential s n, CircularSecure E Z (1 / 3) := by
  have weaker : ∀ᶠ n : ℕ in atTop, subexponential s n ≤ ⌊(2 : ℝ) ^ (n / 7 : ℝ)⌋₊ ∧ (2 : ℝ) ^ (-n / 7 : ℝ) ≤ 1 / 3 ∧
      (1 / 2 ^ n : ℝ) < 1 := by growth
  have ideal := ideal_cipher_is_circular_secure _ (.const 1) (.of_forall fun _ => one_pos)
  filter_upwards [ideal, weaker, eventually_gt_atTop 0] with n rare ⟨size, advantage, possible⟩ n_pos
  obtain ⟨O, -, secure⟩ := Law.exists_not_of_pr_lt_one _ (rare.trans_lt possible)
  exact ⟨_, fun Z small => ((not_not.1 secure).mono (small.trans size) advantage).circularSecure n_pos⟩

/-- None of the four assumed kinds of security is impossible. -/
theorem assumptions_hold_without_efficiency : Statements.AssumptionsHoldWithoutEfficiency := by
  intro s below
  obtain ⟨s', above, below⟩ := exists_between (max_lt below one_pos)
  obtain ⟨above, pos⟩ := max_lt_iff.1 above
  have room : ∀ᶠ n : ℕ in atTop, n ≤ subexponential s' n ∧ subexponential s' n ^ 48 ≤ 2 ^ n := by growth
  filter_upwards [exists_circularSecure pos below, room, eventually_ge_atTop 8] with n ⟨E, circular⟩ ⟨n_le, room⟩ large
  have smaller := subexponential_mono (n := n) (by omega) above.le
  have size_pos : 0 < subexponential s n := Nat.floor_pos.2 (Real.one_le_rpow one_le_two (by positivity))
  obtain ⟨P, hash, mixed⟩ := exists_secure_permutation size_pos (large.trans n_le) n_le smaller room
  exact ⟨⟨E, circular _ smaller⟩, ⟨P, hash⟩, P, mixed⟩

/-- Nearly every H is robust against circuits that have gates for it. -/
theorem random_function_is_robust : Statements.RandomFunctionIsRobust := by
  have sizes : ∀ᶠ n : ℕ in atTop, n ≤ 2 ^ (n / 81) ∧ ⌈(2 : ℝ) ^ (n / 8 : ℝ)⌉₊ ≤ (2 ^ (n / 81)) ^ 11 ∧
      (2 ^ (n / 81)) ^ 80 ≤ 2 ^ n := by growth
  filter_upwards [sizes, eventually_ge_atTop 8] with n ⟨n_le, size, room⟩ large
  exact all_tests_of_function (Nat.floor_pos.2 (Real.one_le_rpow one_le_two (by positivity))) (large.trans n_le) n_le
    ((Nat.floor_le_ceil _).trans size) room

end OwnKey
