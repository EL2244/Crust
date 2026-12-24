import PlainMinRank.Scheme.Correctness
import PlainMinRank.Scheme.Efficiency
import PlainMinRank.Scheme.Security
import PlainMinRank.Attackers.Primitives
import Shared.Cryptography.Basic
import Shared.LinearAlgebra.GrowthTactic

/-!
# The scheme, at every rank (Theorem 2.2)

With about `n² / 2` public matrices, support learning is hard for almost `nr` noisy codewords. The scheme needs only `8r²`, so the
rank can be any power of `n` below the first.
-/

namespace PlainMinRank
open Complexity Cryptography Filter Shared

variable {𝒞 : Circuits} {level : Growth} {y : ℝ}

/-- With a constant fraction of `n²` public matrices, `8r²` noisy codewords are among the hard shapes. -/
theorem Scheme.supportLearning_is_hard (hard : ∀ C e, 0 < e → level.holds (𝒞.AllShapesAreHard C e)) (pos : 0 < y) (lt : y < 1)
    {K : ℕ → ℕ} (many : ∀ᶠ n in atTop, n ^ 2 ≤ 8 * K n ∧ K n ≤ n ^ 2) :
    Hard 𝒞 level fun n => supportLearning n n (K n) (power n y) (8 * power n y ^ 2) := by
  obtain ⟨e, he, below, above⟩ : ∃ e : ℝ, 0 < e ∧ e < y ∧ e + y < 1 :=
    ⟨y * (1 - y) / 2, by nlinarith, by nlinarith, by nlinarith⟩
  have sizes : ∀ᶠ n : ℕ in atTop, n ≤ n ^ 2 ∧ 8 * power n y ^ 2 ≤ n ^ 2 ∧ (n : ℝ) ^ e ≤ power n y ∧ 2 * power n y ≤ n ∧
      (n : ℝ) ^ e * n * (8 * power n y ^ 2 : ℕ) ≤ (n : ℝ) ^ 2 / 8 * power n y ∧
      (n : ℝ) ^ e * n * (n / power n y) ≤ (n : ℝ) ^ 2 / 8 * power n y := by
    unfold power
    growth
  refine Level.imp (L := level.holds) (hard 2 e he) (𝒞.monotonic_allShapesAreHard 2 e) ?_
  filter_upwards [sizes, many] with n ⟨side, words, low, high, few_words, few_columns⟩ many S ε hard
  have hK : (n : ℝ) ^ 2 / 8 ≤ K n := by linarith [show (n : ℝ) ^ 2 ≤ 8 * K n by exact_mod_cast many.1]
  refine hard.support _ _ _ _ _ side side many.2 words low high ?_
  rw [mul_max_of_nonneg _ _ (by positivity)]
  exact (max_le few_words few_columns).trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))

/-- Statement (c) of Theorem 7.1 implies statement (f). -/
theorem secure_of_all_shapes (hard : ∀ C e, 0 < e → level.holds (𝒞.AllShapesAreHard C e)) (pos : 0 < y) (lt : y < 1) :
    level.holds fun n => 𝒞.Secure (scheme n (power n y)) := by
  have thin : ∀ᶠ n : ℕ in atTop, 64 * power n y ^ 2 + 16 * n + 16 ≤ n ^ 2 := by
    unfold power
    growth
  have rank := polyBounded_power y
  exact Scheme.secure_of_supportLearning (K := fun n => (n ^ 2 - 8 * power n y ^ 2) / 2) (K' := fun n => n ^ 2 / 4)
    rank (PolyBounded.id.pow 2).sub.div (PolyBounded.id.pow 2).div ((PolyBounded.const 8).mul (rank.pow 2))
    (thin.mono fun n h => by omega)
    (Scheme.supportLearning_is_hard hard pos lt (thin.mono fun n h => by omega))
    (Scheme.supportLearning_is_hard hard pos lt (thin.mono fun n h => by omega))

/-- For one bit, it is enough to compare the messages 0 and 1. -/
theorem Circuits.Secure.hides {PK SK C : Type} [Bits PK] [Bits C] {E : Encryption PK SK F2 C} {S : ℕ} {ε : ℝ}
    (secure : Circuits.classical.Secure E S ε) (nonneg : 0 ≤ ε) : E.Hides S ε := fun m m' => by
  rcases F2.eq_zero_or_one m with rfl | rfl <;> rcases F2.eq_zero_or_one m' with rfl | rfl
  exacts [fun _ _ => by simpa using nonneg, secure, Cryptography.Indist.symm secure, fun _ _ => by simpa using nonneg]

/-- If the scheme is secure at a rank that can be computed, and that makes errors rare, then it is textbook encryption. -/
theorem Scheme.encryptionExists {r : ℕ → ℕ} (hr : PTime enc r) (large : ∀ᶠ n in atTop, 2 + n ≤ 49 * r n ^ 4)
    (secure : level.holds fun n => Circuits.classical.Secure (scheme n (r n))) : EncryptionExists level.holds := by
  have rare : level.holds fun n _ ε => 4 / 2 ^ (49 * r n ^ 4) ≤ ε := Level.of_le_inv_two_pow <| large.mono fun n large => by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ one_le_two large
  exact .of_scheme (isEfficient hr) <| Level.imp (Level.and rare secure (monotonic_le _) Alike.monotone)
    ((monotonic_le _).and Alike.monotone) <| .of_forall fun n S ε ⟨rare, secure⟩ =>
      ⟨fun m => (scheme_is_correct _ _ m).trans rare, Circuits.Secure.hides secure (le_trans (by positivity) rare)⟩

/-- Statement (c) gives public-key encryption, for instance at the rank `√n`. -/
theorem encryption_of_all_shapes (hard : ∀ C e, 0 < e → level.holds (Circuits.classical.AllShapesAreHard C e)) :
    EncryptionExists level.holds := by
  refine Scheme.encryptionExists (Scheme.ptime_power (y := 1 / 2) (by norm_num)) ?_
    (secure_of_all_shapes hard (by norm_num) (by norm_num))
  rw [show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num]
  unfold power
  growth

end PlainMinRank
