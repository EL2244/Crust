import MerkleOptimal.Statements
import MerkleOptimal.Views.OneQueryAtATime
import MerkleOptimal.Oracles.Cipher
import MerkleOptimal.Sequential.Potential
import MerkleOptimal.LowerBound.Analysis
import MerkleOptimal.Batches.Attack
import MerkleOptimal.Forward.Oracle

/-!
# The four theorems

Eve asks every query that a party is likely to have asked. She computes these likelihoods in an idealized distribution,
in which the two views are nearly independent. An execution may *fail* when the views overlap: a common entry counts as
1, and two different entries of one key count as `2 / N_κ` of a common query. The attacks need three facts about the
oracle.

* There is a *sandwich*. The idealized weight of two views lies between their probability without a failure and their
  real probability.
* The overlaps of one entry with all the others add up to at most a constant, which gives `β`. This is where the size of
  a key's table cancels.
* The sandwich needs Eve to finish each table that she has half read, and that multiplies her queries by a constant.

The folders follow the paper. Their files are best read in this order.

* `Views` (Section 8): `Entries`, `Executions`, `Cells`, `Idealized`, `Failure`, `Estimates`. The bookkeeping in
  `Phases` and `OneQueryAtATime` can be skipped.
* `Oracles` (Sections 3 and 8): `RandomOracle`, `OnePermutation`, `Permutations`, `Finishing`, `Cipher`.
* `Sequential` (Section 9): `Attack`, `FeasibleSequences`, `Moves`, `Potential`.
* `LowerBound` (Section 10): `Protocol`, `Analysis`, `Cipher`. `HashChain` belongs to Section 5, and `Permutation` to
  the tests in `Sanity`.
* `Batches` (Section 11): `Families`, `Progress`, `Rules`, `Cost`, `Gain`, `Iteration`, `Attack`.
* `Forward` (Section 12): `Planting`, `Domination`, `Weights`, `Oracle`.

In the code, `Q`, `E`, `C`, `M` and `K` are the types of queries, entries, coins, messages and secrets. Formulas in the
comments use the paper's letters.
-/

namespace MerkleOptimal
open Finset

/-! ## The two attacks, for any oracle with nearly independent entries -/

section
variable {Q E : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] {O : Oracle Q E} {c QA QB : ℕ}

/-- **The sequential attack.** Suppose that the oracle has the two properties of Section 3.2, and that `N` heavy queries
make Eve read at most `c N` entries. Then `42 c β QA QB / γ` queries break every protocol with loss `γ`. -/
theorem sequential_attack (atLeast : O.AtLeastIndependent) (atMost : O.OverlapBoundsCorrelation)
    (reads : ∀ X h, #(O.read X h) ≤ c * #X) (hA : 1 ≤ QA) (hB : 1 ≤ QB) {γ : ℝ} (pos : 0 < γ) (le_one : γ ≤ 1) :
    AllBroken O.world QA QB γ (queries := c * 42 * O.β * QA * QB / γ) := by
  -- Run the protocol one query at a time.
  refine allBroken_of_stepwise hA hB fun S pairs => ?_
  -- Lemma 8.3: the idealized weight of two views lies between two real probabilities.
  have sandwich := S.sandwich atLeast atMost
  -- Lemma 9.2: a sequence of `N ≤ 42 β QA QB / γ` rising thresholds needs initial reserves of at most `γ`.
  obtain ⟨s, V, N, feasible, reserves, short, -⟩ := feasible_sequence S.one_le_β_mul_pairs pos le_one
  -- Lemma 9.1: with these thresholds, Eve loses at most the initial reserves.
  refine sandwich.broken feasible (by simpa using reserves) fun X h few => ?_
  calc (#(O.read X h) : ℝ) ≤ c * N := mod_cast (reads X h).trans (Nat.mul_le_mul_left c few)
    _ ≤ c * (42 * (O.β * S.pairs) / γ) := by gcongr
    _ = c * 42 * O.β * QA * QB / γ := by rw [pairs]; ring

/-- **The attack in batches,** for the same oracles. Here an entry answers at most `J` queries, and finishing the tables
enlarges a set of queries by a factor of at most `c`. -/
theorem attack_in_batches (atLeast : O.AtLeastIndependent) (atMost : O.OverlapBoundsCorrelation)
    (closure : ∀ X, #(O.cl X) ≤ c * #X) (hA : 1 ≤ QA) (hB : 1 ≤ QB) {L k : ℕ} (hL : 1 ≤ L)
    (enough : (O.J + O.β) * (QA + QB) * L ≤ 2 * 2 ^ k) :
    AllBrokenInBatches O.world QA QB (γ := 11 / L) (batches := 8 * (O.J + O.β) * (QA + QB) * L)
      (queries := c * 16 * O.J * (O.J + O.β) * k * L ^ 2 * QA * QB) := by
  refine allBrokenInBatches_of_stepwise hA hB fun S => ?_
  rintro rfl rfl
  -- The sandwich of Lemma 8.3 gives Lemmas 11.1 and 11.2. By those, while Eve's loss is large, some batch is worth its
  -- cost.
  exact (S.sandwich atLeast atMost).brokenInBatches ⟨L, k, hL, enough⟩ closure

end

open scoped Classical
attribute [local instance] Fintype.ofFinite

/-! ## Ideal ciphers, where `J = 2` and `β = 5` -/

section
open cipherOracle

/-- **Theorem 1.1.** Finishing the tables doubles the queries, so the constant is `2 · 42 · 5`. -/
theorem ideal_ciphers : Statements.IdealCiphers := by
  intro X Y _ _ answer Key _ Block _ QA QB γ hA hB pos le_one
  have attack := sequential_attack (atLeastIndependent Block answer) (overlapBoundsCorrelation Block answer)
    (card_read_le Block answer) hA hB pos le_one
  -- The attack sees each answer as an entry of a table, which is only a change of names.
  exact (relabeling Block answer).allBroken (attack.mono (by norm_num))

/-- **Theorem 5.1(b).** -/
theorem few_batches_for_ciphers : Statements.FewBatchesForCiphers := by
  intro X Y _ _ answer Key _ Block _ QA QB L k hA hB hL enough
  have attack := attack_in_batches (atLeastIndependent Block answer) (overlapBoundsCorrelation Block answer)
    (card_cl_le Block answer) hA hB hL (k := k) (by rw [J_eq, β_eq]; nlinarith)
  exact (relabeling Block answer).allBrokenInBatches (attack.mono le_rfl (by norm_num) (by norm_num))

end

/-! ## Random oracles, where `J = β = 1` -/

section
open hashOracle

/-- **Theorem 4.1(a).** -/
theorem random_oracles : Statements.RandomOracles := by
  intro X Y _ _ answer QA QB γ hA hB pos le_one
  have attack := sequential_attack (atLeastIndependent answer) (overlapBoundsCorrelation answer)
    (card_read_le answer) hA hB pos le_one
  exact (relabeling answer).allBroken (attack.mono (by norm_num))

/-- **Theorem 4.1(b).** -/
theorem lower_bound : Statements.LowerBound := by
  rintro QA QB j _ hA hB hj rfl
  have : NeZero QA := ⟨by omega⟩
  have : NeZero QB := ⟨by omega⟩
  have : NeZero j := ⟨by omega⟩
  exact ⟨_, _, _, _, _, (rare_meetings hj le_rfl).mono le_rfl
    (le_of_eq (by rw [mul_one_div, div_div_eq_mul_div]; ring))⟩

/-- **Theorem 5.1(a).** -/
theorem few_batches : Statements.FewBatches := by
  intro X Y _ _ answer QA QB L k hA hB hL enough
  have attack := attack_in_batches (atLeastIndependent answer) (overlapBoundsCorrelation answer)
    (card_cl_le answer) hA hB hL (k := k) (by rw [J_eq, β_eq]; linarith)
  exact (relabeling answer).allBrokenInBatches (attack.mono le_rfl (by norm_num) (by norm_num))

end

/-! ## Permutations with forward queries only -/

/-- Eve first reads every permutation that has fewer than `32 QA QB / γ` points, and then runs the sequential attack. -/
theorem attack_on_permutations {X Y Key : Type} [Finite X] [Finite Y] [Finite Key] (answer : X → Law Y)
    (Block : Key → Type) [∀ κ, Finite (Block κ)] {QA QB : ℕ} {γ : ℝ} (hA : 1 ≤ QA) (hB : 1 ≤ QB) (pos : 0 < γ)
    (le_one : γ ≤ 1) (small : Finset Key) (large : ∀ κ ∉ small, 32 * QA * QB / γ ≤ Nat.card (Block κ)) :
    AllBroken (together (Law.pi answer) (forwardOnly Block)) QA QB γ
      (queries := ∑ κ ∈ small, (Nat.card (Block κ) : ℝ) + 112 * QA * QB / γ) := by
  simp only [Nat.card_eq_fintype_card] at large ⊢
  refine (forwardOracle.relabeling Block answer small).allBroken <| allBroken_of_stepwise hA hB fun S pairs => ?_
  -- Lemma 12.1: with planted collisions there is a sandwich again, which has a little slack.
  obtain ⟨lower, upper, sandwich, slack⟩ :=
    forwardOracle.exists_sandwich answer large S pos le_one (by rw [pairs, mul_assoc])
  -- The thresholds for loss `3 γ / 4` leave room for it.
  obtain ⟨s, V, N, feasible, reserves, short, smallV⟩ :=
    feasible_sequence (γ := 3 * γ / 4) S.one_le_β_mul_pairs (by linarith) (by linarith)
  refine sandwich.broken feasible ?_ fun Z h few => ?_
  · have : max (1 / 20) (3 * γ / 4 / 8) ≤ 3 / 32 := max_le (by norm_num) (by linarith)
    have factor : 1 + V ≤ 25 / 16 := by linarith
    linarith [mul_le_mul factor slack (sum_nonneg fun e _ => sub_nonneg.2 (sandwich.lower_le_upper e)) (by norm_num)]
  · have heavy : 2 * N ≤ 112 * QA * QB / γ :=
      (mul_le_mul_of_nonneg_left short zero_le_two).trans_eq (by rw [pairs, forwardOracle.β_eq, Nat.cast_one]; ring)
    refine le_trans ?_ (add_le_add le_rfl heavy)
    exact_mod_cast (forwardOracle.card_read_le Block answer small Z h).trans (by omega)

/-- **Theorem 6.1, first case.** No permutation is small. -/
theorem large_permutations : Statements.LargePermutations := by
  intro X Y _ _ answer Key _ Block _ QA QB γ hA hB pos le_one large
  simpa using attack_on_permutations answer Block hA hB pos le_one ∅ fun κ _ => large κ

/-- The powers of two below `x` add up to at most `2 x`. -/
theorem sum_two_pow_le {x : ℝ} (nonneg : 0 ≤ x) (n : ℕ) :
    ∑ ℓ ∈ range n, (if 2 ^ ℓ < x then 2 ^ ℓ else 0) ≤ min (2 ^ n) (2 * x) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [le_min_iff] at ih
    rw [sum_range_succ, pow_succ, le_min_iff]
    split_ifs <;> constructor <;> linarith [show (0 : ℝ) < 2 ^ n by positivity]

/-- **Theorem 6.1, second case.** The small permutations have at most `64 QA QB / γ` points in all. -/
theorem one_permutation_per_length : Statements.OnePermutationPerLength := by
  intro X Y _ _ answer bound QA QB γ hA hB pos le_one
  have size (ℓ : ℕ) : (Nat.card (Fin ℓ → Bool) : ℝ) = 2 ^ ℓ := by simp
  refine (attack_on_permutations answer _ hA hB pos le_one {ℓ : Fin bound | (2 : ℝ) ^ ℓ.1 < 32 * QA * QB / γ}
    fun ℓ large => by rw [size]; simpa using large).mono ?_
  have total := (sum_two_pow_le (x := 32 * QA * QB / γ) (by positivity) bound).trans (min_le_right _ _)
  rw [sum_range] at total
  simp only [size, sum_filter, div_eq_mul_inv] at total ⊢
  linarith

end MerkleOptimal
