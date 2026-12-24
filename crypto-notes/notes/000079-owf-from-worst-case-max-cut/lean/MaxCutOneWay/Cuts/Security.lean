import MaxCutOneWay.Cuts.Parameters
import MaxCutOneWay.Cuts.ToCliques
import MaxCutOneWay.Function.Lengths
import MaxCutOneWay.Reduction
import MerklePuzzles.Sanity.Ranges

/-!
# An attacker on `f_N` solves Max-Cut

Counting costs `2 ^ (2 σ N) · 2 ^ (ω (1 - σ) N / 3)`. Listing costs `2 ^ ((1 - σ) N)` times the attacker's cost divided
by its success, times `2 ^ (N / C)` for the retries. Both are paid for each of the `2 ^ (2 N / C)` guesses of the
carries.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Filter Exponential

theorem ω_range : 2 ≤ ω ∧ ω < 3 := omega_range

/-- With the constants `σ` and `C`, both counting and listing cost less than `2 ^ (γ N)`, if the attacker's cost divided
by its success is at most `2 ^ (c N)`. These are the two inequalities that open the proof of Theorem 7.2. -/
structure Admissible (γ c : ℝ) (σ : ℚ) (C : ℕ) : Prop where
  lt_one : γ < 1
  pos : 0 < c
  C_pos : 0 < C
  counting : 2 * σ + ω * (1 - σ) / 3 + 2 / C < γ
  listing : 1 - σ + c + 3 / C < γ

/-! ## Choosing the constants -/

/-- There are admissible constants for every `c` below the paper's `c*(γ)`. -/
theorem exists_admissible {γ c : ℝ} (lt_one : γ < 1) (pos : 0 < c) (bound : c < ((9 - ω) * γ - 6) / (6 - ω)) :
    ∃ σ C, Admissible γ c σ C := by
  have six : 0 < 6 - ω := by linarith [ω_range.2]
  rw [lt_div_iff₀ six] at bound
  -- Enough vertices are left free for the listing, and few enough for the count.
  obtain ⟨σ, listing, counting⟩ :=
    exists_rat_btwn (show 1 + c - γ < (3 * γ - ω) / (6 - ω) by rw [lt_div_iff₀ six]; linarith)
  rw [lt_div_iff₀ six] at counting
  -- For large `C`, the carries and the retries fit into the room that is left.
  have room (r s : ℝ) (lt : s < γ) : ∀ᶠ C : ℕ in atTop, s + r / C < γ :=
    ((tendsto_const_div_atTop_nhds_zero_nat r).const_add s).eventually_lt_const (by rwa [add_zero])
  refine ⟨σ, Eventually.exists (f := atTop) ?_⟩
  filter_upwards [eventually_gt_atTop 0, room 2 (2 * σ + ω * (1 - σ) / 3) (by linarith),
    room 3 (1 - σ + c) (by linarith)] with C using .mk lt_one pos

/-- Every exponent above the threshold leaves room for some attackers. -/
theorem exists_admissible_of_threshold {γ : ℝ} (hard : 6 / (9 - ω) < γ) (lt_one : γ < 1) :
    ∃ c σ C, Admissible γ c σ C := by
  have := ω_range.2
  rw [div_lt_iff₀ (by linarith)] at hard
  obtain ⟨c, pos, bound⟩ := exists_between (div_pos (show 0 < (9 - ω) * γ - 6 by linarith) (show 0 < 6 - ω by linarith))
  exact ⟨c, exists_admissible lt_one pos bound⟩

namespace Admissible
variable {γ c : ℝ} {σ : ℚ} {C : ℕ} (h : Admissible γ c σ C)
include h

theorem share : c < σ ∧ (σ : ℝ) < 1 / 4 := by
  obtain ⟨one, -, -, counting, listing⟩ := h
  obtain ⟨two, three⟩ := ω_range
  have : (0 : ℝ) ≤ 2 / C := by positivity
  have : (0 : ℝ) ≤ 3 / C := by positivity
  refine ⟨by linarith, ?_⟩
  rcases le_total (σ : ℝ) 1 with le | ge
  · linarith [mul_nonneg (sub_nonneg.2 two) (sub_nonneg.2 le)]
  · linarith [mul_nonneg (sub_nonneg.2 three.le) (sub_nonneg.2 ge)]

theorem constants : CutConstants σ C :=
  ⟨by exact_mod_cast (h.pos.trans h.share.1).le, by exact_mod_cast (show (σ : ℝ) ≤ 1 by linarith [h.share.2]), h.C_pos⟩

/-- The inequalities are strict, so there is room for a slightly weaker attacker. -/
theorem exists_room : ∃ η > 0, Admissible γ (c + η) σ C :=
  have := h.listing
  ⟨(γ - (1 - σ + c + 3 / C)) / 2, by linarith, h.lt_one, by linarith [h.pos], h.C_pos, h.counting, by linarith⟩

/-! ## The reduction -/

/-- **In any model, an attacker on `f_N` solves the problems on cuts with an exponent `t < γ`.** -/
theorem solvable : ∃ t, 0 ≤ t ∧ t < γ ∧ ∀ [Model] {e x : ℝ} {good : Filter ℕ}, 0 ≤ e → e + x ≤ c → good ≤ atTop →
    Broken (cutFunction σ C) good e x → ∀ P, ReducesToExactWeight P → Solvable good t P := by
  have := h.constants
  obtain ⟨above, below⟩ := h.share
  obtain ⟨t, costs, faster⟩ := exists_between (max_lt h.counting h.listing)
  obtain ⟨counting, listing⟩ := max_lt_iff.1 costs
  have retries : (0 : ℝ) ≤ 1 / C := by positivity
  have carries : (2 : ℝ) / C = 2 * (1 / C) := by ring
  have both : (3 : ℝ) / C = 3 * (1 / C) := by ring
  -- The count can afford to multiply matrices with some exponent `w > ω`.
  obtain ⟨w, slack, product⟩ : ∃ w, ω < w ∧ w * ((1 - σ) / 3) = t - 2 / C - 2 * σ :=
    have pos : (0 : ℝ) < (1 - σ) / 3 := by linarith
    ⟨_, (lt_div_iff₀ pos).2 (by linarith), div_mul_cancel₀ (t - 2 / C - 2 * σ) pos.ne'⟩
  have nonneg : 0 ≤ t := by linarith [h.pos]
  refine ⟨t, nonneg, faster, fun {_ e x good} cost ratio large broken P problem => ?_⟩
  -- The attacker finds cliques of weight zero (Lemmas 9.1 and 9.2),
  have cliques : DecidesCliques good t (fun N => (cutParameters σ C N).k) (setSize C) := fun W _ _ =>
    Computes.mono (le := by linarith) <|
      Broken.zeroWeightClique (P := cutParameters σ C) (t := t - 2 / C) (ξ := 1) broken large (cutParameters.sizes σ C)
        (tables := by linarith) (copies := by linarith) (ω_range.1.trans slack.le) slack
        (counting := by linarith) (listing := by linarith) _ W (cutParameters.a_mul_b σ C)
  -- and cuts are cliques (Lemma 9.3).
  have : Param fun N => 2 ^ setSize C N := Parameters.Tame.param_B (P := cutParameters σ C)
  have : Small fun N => 2 ^ setSize C N := cutParameters.small_B σ C
  exact cliques.solvable (ρ := 0) (fun _ => Fact.out) (fun N => (le_max_left ..).trans (cutParameters.covers σ C N).1)
    (by linarith) large problem

/-- Circuits and programs of cost `2 ^ (e N)` and success `2 ^ (-x N)` solve the problem at the cost `2 ^ (γ N)`,
whenever `e + x ≤ c`. -/
theorem secure {P : ℕ → Problem} (problem : ReducesToExactWeight P) {e x : ℝ} (cost : 0 ≤ e) (success : 0 ≤ x)
    (ratio : e + x ≤ c) :
    (∀ᶠ N in atTop, ¬ (P N).SolvedWithoutCoins (exponential γ N) →
      ∀ A, InSize A (exponential e N) → inversion (cutFunction σ C N) A < exponential (-x) N) ∧
    InvertersGiveSolvers (2 ^ ·) (cutFunction σ C) (exponential e) (exponential (-x)) P (exponential γ) := by
  have := h.constants
  obtain ⟨η, pos, room⟩ := h.exists_room
  obtain ⟨t, nonneg, faster, solvable⟩ := room.solvable
  have tables : 2 * 0 ≤ e + η / 2 := by linarith
  have secure := secure_of_reduction (f := cutFunction σ C) (e' := e + η / 2) (x' := x + η / 2) (τ := γ)
    problem.unique problem.short.grows ⟨cost, by linarith⟩ ⟨success, by linarith⟩
    ⟨nonneg, by linarith⟩ fun _ _ =>
      ⟨Parameters.passable_input _ (cutParameters.sizes σ C).vertices tables,
        Parameters.passable_output _ (cutParameters.sizes σ C).vertices tables,
        fun good large broken => solvable (by linarith) (by linarith) large broken P problem⟩
  simp only [scale_rpow] at secure
  exact secure

/-- If the problem is hard at all large lengths, then `f_N` is one-way against the cost `2 ^ (c N / 2)`, in the same
model. -/
theorem oneWay {P : ℕ → Problem} (problem : ReducesToExactWeight P) :
    (HardForCircuits P (exponential γ) → OneWayForCircuits (cutFunction σ C) (exponential (c / 2))) ∧
    (HardForPrograms (2 ^ ·) P (exponential γ) →
      OneWayForPrograms (2 ^ ·) (cutFunction σ C) (exponential (c / 2))) := by
  obtain ⟨circuits, programs⟩ := h.secure problem (half_pos h.pos).le (half_pos h.pos).le (add_halves c).le
  refine ⟨fun hard => ?_, fun hard A fast => ?_⟩
  · filter_upwards [circuits, hard] with N secure hard A small
    exact (secure hard A small).trans_eq (exponential_neg _ N)
  · obtain ⟨solver, fast, solves⟩ := programs A fast
    filter_upwards [solves, hard solver fast] with N solves fails
    exact (not_le.1 (mt solves fails)).trans_eq (exponential_neg _ N)

end Admissible
end MaxCutOneWay
