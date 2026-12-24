import Shared.Probability.Entropy.Fano

/-! # Guessing which of two laws a sample came from

A fair bit chooses one of two laws at distance `Δ`, and an observer sees a sample. The best guess of the bit is wrong with
probability `(1 - Δ) / 2`. So the entropy of the bit, given the sample, lies between `1 - Δ` and the binary entropy of
`(1 - Δ) / 2`. -/

noncomputable section
namespace Cryptography
open Real

variable {Y : Type*} (μ : ZMod 2 → Law Y)

/-- A fair bit `b`, together with a sample of `μ b`. -/
def labelledSample : Law (ZMod 2 × Y) := (unif (ZMod 2)).bind fun b => (μ b).map (b, ·)

/-- The entropy of the bit, given the sample. -/
def equivocation : ℝ := (labelledSample μ).condEntropy Prod.fst Prod.snd

/-- The probability that `g` guesses the bit wrongly. -/
def guessError (g : Y → ZMod 2) : ℝ := (labelledSample μ).pr fun w => g w.2 ≠ w.1

theorem guessError_eq_mean (g : Y → ZMod 2) : guessError μ g = ((μ 0).pr (g · ≠ 0) + (μ 1).pr (g · ≠ 1)) / 2 :=
  ex_unif_F2 fun b => (μ b).pr (g · ≠ b)

theorem guessError_eq (g : Y → ZMod 2) : guessError μ g = (1 - ((μ 0).pr (g · = 0) - (μ 1).pr (g · = 0))) / 2 := by
  rw [guessError_eq_mean, (μ 0).pr_not (g · = 0), (μ 1).pr_congr fun y => (by decide : ∀ b : ZMod 2, b ≠ 1 ↔ b = 0) (g y)]
  ring

theorem le_guessError (g : Y → ZMod 2) : (1 - statDist (μ 0) (μ 1)) / 2 ≤ guessError μ g := by
  linarith [guessError_eq μ g, (close_statDist (μ 0) (μ 1)).pr_le (g · = 0)]

theorem exists_guessError_eq : ∃ g, guessError μ g = (1 - statDist (μ 0) (μ 1)) / 2 := by
  refine ⟨fun y => if (μ 1).mass y < (μ 0).mass y then 0 else 1, ?_⟩
  rw [guessError_eq, statDist_eq_pr_sub_pr]
  simp

/-- Fano's inequality, for the best guess. -/
theorem equivocation_le : equivocation μ ≤ binaryEntropy ((1 - statDist (μ 0) (μ 1)) / 2) :=
  let ⟨g, best⟩ := exists_guessError_eq μ
  best ▸ (labelledSample μ).fano_bit Prod.fst Prod.snd (ZMod.card 2) g

/-- The entropy of a bit is at least twice the probability of its rarer value. -/
theorem exists_two_mul_pr_ne_le_entropy (ρ : Law (ZMod 2)) : ∃ b, 2 * ρ.pr (b ≠ ·) ≤ ρ.entropy := by
  obtain ⟨b, rare⟩ : ∃ b, ρ.pr (b ≠ ·) ≤ 1 / 2 := by
    have total : ρ.pr (1 ≠ ·) = 1 - ρ.pr (0 ≠ ·) := (ρ.pr_congr (by decide)).trans (ρ.pr_not (0 ≠ ·))
    rcases le_total (ρ.pr (0 ≠ ·)) (1 / 2) with h | h
    exacts [⟨0, h⟩, ⟨1, by linarith⟩]
  exact ⟨b, (two_mul_le_binaryEntropy (ρ.pr_nonneg _) rare).trans ((ρ.entropy_indicator (b ≠ ·)).ge.trans (ρ.entropy_map_le _))⟩

theorem le_equivocation : 1 - statDist (μ 0) (μ 1) ≤ equivocation μ := by
  choose g le using fun y => exists_two_mul_pr_ne_le_entropy (((labelledSample μ).cond (·.2 = y)).map Prod.fst)
  have total : guessError μ g =
      ((labelledSample μ).map Prod.snd).ex fun y => (((labelledSample μ).cond (·.2 = y)).map Prod.fst).pr (g y ≠ ·) := by
    simp only [guessError, Law.pr_eq]
    exact ((labelledSample μ).ex_ex_cond Prod.snd fun y w => if g y ≠ w.1 then 1 else 0).symm
  have twice : 2 * guessError μ g ≤ equivocation μ := by
    rw [equivocation, Law.condEntropy_eq_ex, total, ← Law.ex_const_mul]
    exact Law.ex_mono _ le
  linarith [le_guessError μ g]

/-- This is why the entropy can tell a distance of 2/3 from a distance of 1/3. It comes down to `6 ^ 6 < 16 * 5 ^ 5`. -/
theorem binaryEntropy_sixth_lt : binaryEntropy (1 / 6) < 2 / 3 := by
  have lt : logb 2 ((2 ^ 4)⁻¹) < logb 2 (1 / 6 * (1 - 1 / 6) ^ 5) := logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  rw [logb_inv, logb_mul (by norm_num) (by norm_num), logb_pow, logb_pow, logb_self_eq_one one_lt_two] at lt
  push_cast at lt
  rw [binaryEntropy]
  linarith

end Cryptography
