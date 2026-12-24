import MaxCutOneWay.Background.Enlarge
import MaxCutOneWay.Cliques.Parameters
import MaxCutOneWay.Reduction
import MerklePuzzles.Models.Solvable
import MerklePuzzles.Sanity.Ranges

/-!
# The reduction for cliques of a constant size

Counting costs `n ^ (k (2 σ + ω (1 - σ) / 3))`, and listing costs `n ^ (k (1 - σ))` times the attacker's cost divided by
its success. Above the threshold, some `σ` brings both exponents below `γ k`. The attacker adds to the exponent only a
constant that does not depend on `k`.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Filter

/-- With a share `σ` of the bits left free, the count and the number of pieces are both below `n ^ (γ k)`. -/
structure Balances (σ : ℚ) (γ : ℝ) : Prop where
  lt_one : γ < 1
  counting : 2 * σ + ω * (1 - σ) / 3 < γ
  pieces : 1 - σ < γ

variable {σ : ℚ} {γ : ℝ}

theorem exists_balances (hard : 6 / (9 - ω) < γ) (lt_one : γ < 1) : ∃ σ, Balances σ γ := by
  have three : ω < 3 := omega_range.2
  have six : 0 < 6 - ω := by linarith
  rw [div_lt_iff₀ (by linarith)] at hard
  obtain ⟨σ, pieces, counting⟩ := exists_rat_btwn ((lt_div_iff₀ six).2 (by linarith : (1 - γ) * (6 - ω) < 3 * γ - ω))
  rw [lt_div_iff₀ six] at counting
  exact ⟨σ, lt_one, by linarith, by linarith⟩

namespace Balances
variable (balances : Balances σ γ)
include balances

theorem nonneg : (0 : ℝ) ≤ σ := by linarith [balances.lt_one, balances.pieces]

/-- A table has fewer than `n` entries. -/
theorem short : 2 * (σ : ℝ) < 1 := by
  obtain ⟨one, counting, -⟩ := balances
  obtain ⟨two, three⟩ : 2 ≤ ω ∧ ω < 3 := omega_range
  rcases le_total (σ : ℝ) 1 with le | ge
  · linarith [mul_nonneg (sub_nonneg.2 two) (sub_nonneg.2 le)]
  · linarith [mul_nonneg (sub_nonneg.2 three.le) (sub_nonneg.2 ge)]

theorem le_one : (σ : ℝ) ≤ 1 := by linarith [balances.short]

theorem γ_pos : 0 < γ := by linarith [balances.pieces, balances.short]

/-- The count can afford a slightly slower algorithm for matrix products. -/
theorem exists_slower : ∃ w, ω < w ∧ 6 * σ + w * (1 - σ) = 3 * γ := by
  have rest : (0 : ℝ) < 1 - σ := by linarith [balances.short]
  refine ⟨(3 * γ - 6 * σ) / (1 - σ), (lt_div_iff₀ rest).2 (by linarith [balances.counting]), ?_⟩
  rw [div_mul_cancel₀ _ rest.ne', add_sub_cancel]

attribute [local instance] Scale.polynomial

variable [Model] {good : Filter ℕ} {e x : ℝ} (large : good ≤ atTop) (two : 2 ≤ e) (success : 0 ≤ x)
include large two success

/-- An attacker on the function for `k = 3 (h + 1)` finds `k`-cliques of weight zero. However large the weights are,
there are at most `n` guesses of the carries. -/
theorem decides {h : ℕ} (broken : Broken (fun n => (cliqueParameters σ h n).f) good e x) (c₀ : ℕ) :
    Computes good (1 + (γ * (3 * (h + 1)) + x + e))
      fun n (graph : Weights (3 * (h + 1)) ((cliqueParameters σ h n).a * (cliqueParameters σ h n).b) (n ^ c₀)) =>
        decide (∃ v, cliqueWeight graph v = 0) := by
  have := cliqueParameters.tame h balances.nonneg balances.le_one
  have sizes := cliqueParameters.sizes h balances.nonneg balances.le_one (θ := (c₀ + 1)⁻¹) (by positivity) (x + 1)
  have weights : Grows (fun n => n ^ c₀) (c₀ + 1) := (Grows.length.pow c₀).mono
  obtain ⟨w, slower, product⟩ := balances.exists_slower
  have counting := congrArg ((h + 1 : ℝ) * ·) product
  have listing := mul_le_mul_of_nonneg_left balances.pieces.le (by positivity : (0 : ℝ) ≤ h + 1)
  have solver := broken.zeroWeightClique (t := γ * (3 * (h + 1)) + x + e) (ξ := c₀ + 1) large sizes
    (tables := by linarith only [balances.short, two]) (copies := lt_add_one x) (omega_range.1.trans slower.le) slower
    (counting := by linarith only [counting, two, success]) (listing := by linarith only [listing])
    _ (fun n => n ^ c₀) fun _ => rfl
  rwa [inv_mul_cancel₀ (by positivity)] at solver

/-- It therefore solves Zero-Weight `k`-Clique for every `k` up to this size. -/
theorem solvable {h k : ℕ} (broken : Broken (fun n => (cliqueParameters σ h n).f) good e x) (parts : k ≤ 3 * (h + 1))
    (c₀ : ℕ) {t : ℝ} (time : 1 + (γ * (3 * (h + 1)) + x + e) ≤ t) : Solvable good t (zeroWeightClique k c₀) := by
  have := cliqueParameters.tame h balances.nonneg balances.le_one
  have := Grows.length
  have input : 2 ≤ t := by
    linarith only [two, success, time, mul_pos balances.γ_pos (by positivity : (0 : ℝ) < 3 * (h + 1))]
  have sized : Sized (fun n => Weights k n (n ^ c₀)) 2 := .infer (by norm_num)
  have : Readable (fun n => Weights k n (n ^ c₀)) 2 := .infer (by norm_num)
  -- Add parts whose edges weigh nothing, and fill up the parts with copies.
  have enlarging := local_enlarge (fun _ => k) (fun n => n) (fun n => n ^ c₀) (fun _ => 3 * (h + 1))
    (fun n => (cliqueParameters σ h n).a * (cliqueParameters σ h n).b) fun n => n ^ c₀
  have solver := (balances.decides large two success broken c₀).mono time
  refine .of_computes (solver.comp (enlarging.fast (sized.mono input) solver.input).computes) ?_
    (max_le input (zero_le_two.trans input))
  filter_upwards [eventually_gt_atTop 0] with n pos graph _
  exact decide_eq_true_iff.trans (exists_clique_enlarge parts pos (cliqueParameters.covers h n) le_rfl graph)

end Balances
end MaxCutOneWay
