import EitherKEM.Companions.Statements
import ShannonKEM.Bridge.Security
import ShannonKEM.Correctness.Levels
/-!
# From ShannonKEM: security against classical attackers

The combiner doubles the advantage, so ShannonKEM's main theorem falls one bit short. As in Section 12, we evaluate its
general bound, which holds for any assumed cost, at the costs of Table 3.
-/
noncomputable section
namespace EitherKEM.Companions
open ShannonKEM.KEM ShannonKEM.KEM.Bridge ShannonKEM.KEM.Correctness ShannonKEM.MainTheorems
open ShannonKEM (ParameterSet)
open ShannonKEM.Scheme (Weights)
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 2000
variable {P : Params} {Y : ParameterSet}

/-- At the assumed cost `2 ^ W`, each step gains at most 0.4 times as much as a step of key search, and the overheads
are below 2^58. -/
abbrev Suffices (P : Params) (Y : ParameterSet) (shares : Weights) (lam d most W : ℕ) : Prop :=
  QueryFits P Y d ∧ W ≤ Y.constants.lgWmax ∧ most ≤ 2 ^ 20 ∧ lam ≤ 300 ∧
  2 ^ Y.constants.lgG + most * (2 ^ Y.constants.s + (P.digestGates + 2) + 2 ^ 14) + 2 ^ Y.constants.u < 2 ^ 58 ∧
  (dimensions P).advantagePerStep Y.constants shares (2 ^ W) (2 ^ W) 1 1 most (2 ^ 14) ≤ 2 / 5 / 2 ^ lam

theorem advantage_le (theorems : (withParams Y P).Theorems) {δ δ' : ℝ} (fits : Fits P) (rates : KeyRates P δ δ')
    (shares : Weights) {lam d most W : ℕ} (numbers : Suffices P Y shares lam d most W)
    (hard : SD.IsHard ⟨Y.n, Y.r, P.t⟩ (2 ^ W)) (X : P.Implementation) (J : ℕ) (few : J ≤ most)
    (B : ClassicalProgram (P.attackerQueries (2 ^ 14) d) (P.Challenge J) Unit) :
    X.advantage B.accepts ≤ 0.45 * ((B.cost + 2 ^ 58 : ℕ) / 2 ^ lam) := by
  obtain ⟨query, range, million, level, overheads, perStep⟩ := numbers
  -- The general bound is for a key that is not derived from a master seed, which changes little.
  have general := (expandedGame_le theorems query shares ⟨Nat.two_pow_pos W, Nat.pow_le_pow_right two_pos range⟩
    (decodingIsHard hard (by simp)) X (by omega) B).trans (Rat.cast_le.2 (add_le_add (mul_le_mul_of_nonneg_left
      ((advantagePerStep_mono _ _ shares _ _ few).trans perStep) (Nat.cast_nonneg _)) le_rfl))
  simp only [ShannonKEM.Scheme.Constants.totalCost, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_natCast, Rat.cast_ofNat, abs_le] at general
  have seed (real) := abs_le.1 (MasterSeedStep.game_near_expandedGame X B real fits rates (by decide))
  have part (n k : ℕ) {a : ℕ} (h : n ≤ B.cost + 2 ^ 58 ∧ lam + k ≤ a) :
      (n : ℝ) / 2 ^ a ≤ (B.cost + 2 ^ 58 : ℕ) / 2 ^ lam / 2 ^ k := by
    rw [div_div, ← pow_add]
    exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 h.1) (by positivity) (pow_le_pow_right₀ one_le_two h.2)
  have ciphertexts := Nat.mul_le_mul_right (2 ^ Y.constants.s + (P.digestGates + 2) + 2 ^ 14) few
  have pairs := Nat.mul_le_mul_left J (few.trans million)
  have main := part (B.cost + 1 + 2 ^ Y.constants.lgG + J * (2 ^ Y.constants.s + (P.digestGates + 2) + 2 ^ 14) +
    1 * 2 ^ Y.constants.u) 0 (a := lam) (by omega)
  have collisions := part (J * J) 10 (a := 318) (by omega)
  have guesses := part (1 + B.cost) 10 (a := 384) (by omega)
  rw [Nat.cast_mul] at collisions
  rw [Nat.cast_add 1, Nat.cast_one] at guesses
  rw [mul_div_left_comm] at general
  exact abs_le.2 ⟨by linarith [(seed true).1, (seed false).2], by linarith [(seed true).2, (seed false).1]⟩

theorem classical_bound : ClassicalBound := by
  -- The shares of the advantage for decoding the key, decoding a ciphertext and guessing a message, and `√J`.
  let one : Weights := ⟨52 / 100, 47 / 100, 1 / 100, 1, by decide +kernel⟩
  let many : Weights := ⟨1 / 100, 91 / 100, 8 / 100, 1024, by decide +kernel⟩
  have bound₁ := @advantage_le shannonKEM1 ShannonKEM.level1 level1_theorems _ _ fits1 rates1
  have bound₃ := @advantage_le shannonKEM3 ShannonKEM.level3 level3_theorems _ _ fits3 rates3
  have bound₅ := @advantage_le shannonKEM5 ShannonKEM.level5 level5_theorems _ _ fits5 rates5
  intro L listed W assumed
  simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl <;> rcases List.mem_pair.1 assumed with rfl | rfl
  exacts [bound₁ one (by decide +kernel), bound₁ many (by decide +kernel), bound₃ one (by decide +kernel),
    bound₃ many (by decide +kernel), bound₅ one (by decide +kernel), bound₅ many (by decide +kernel)]

end EitherKEM.Companions
