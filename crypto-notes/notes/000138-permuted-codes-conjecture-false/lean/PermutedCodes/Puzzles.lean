import PermutedCodes.HeavyNoise
import PermutedCodes.Puzzles.Distinguisher

/-!
# Permuted puzzles (Corollary 10.2)

Puzzle samples can be turned into disguised codewords in which a constant fraction of the symbols survives. The test for
heavy noise recognizes these, so the codes of Theorem 9.1 also refute the general permuted puzzles conjecture.
-/

noncomputable section

namespace PermutedCodes

open Complexity Cryptography Filter Topology HeavyNoise

namespace Puzzles

theorem tendsto_puzzleError (q : ℕ) : Tendsto (puzzleError q) atTop (𝓝 0) := by
  unfold puzzleError totalError
  growth

theorem polyBounded_samplesNeeded {k : ℕ} (hk : 2 ≤ k) (q : ℕ) : Shared.PolyBounded (samplesNeeded k q) :=
  Shared.PolyBounded.mul (by fun_prop) (.add (by fun_prop) (polyBounded_rows (by omega)))

theorem advantage_le_one {X : Type} (D : X → Law F2) (μ ν : Law X) : advantage D μ ν ≤ 1 :=
  abs_sub_le_of_nonneg_of_le (Law.pr_nonneg ..) (Law.pr_le_one ..) (Law.pr_nonneg ..) (Law.pr_le_one ..)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {k : ℕ} {δ : ℝ}

/-- For the codes of Theorem 9.1, the advantage tends to 1 in both forms of the puzzle. -/
theorem tendsto_advantage (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hk : 72 / δ ^ 2 ≤ k)
    {C : CodeFamily K} (tower : ∀ n, IsTowerCode (ell k) (C.code n)) (length : ∀ n, n ≤ C.N n)
    (dual : ∀ n : ℕ, n < dualDistance (C.code n)) {w Q : ℕ → ℕ} (hw : ∀ᶠ n in atTop, δ * C.N n ≤ w n ∧ w n ≤ C.N n)
    (hQ : ∀ᶠ n in atTop, samplesNeeded k (Fintype.card K) (C.N n) ≤ Q n) :
    Tendsto (fun n => advantage (distinguisher k) (puzzle (C.code n) (w n) (Q n)) (puzzle ⊤ (w n) (Q n))) atTop (𝓝 1) ∧
    Tendsto (fun n => advantage (fun Y => distinguisher k fun t => (Y t).2)
      (hintedPuzzle (C.code n) (w n) (Q n)) (hintedPuzzle ⊤ (w n) (Q n))) atTop (𝓝 1) := by
  have long : Tendsto C.N atTop atTop := tendsto_atTop_mono length tendsto_id
  have wide : ∀ᶠ N : ℕ in atTop, 2 ≤ δ * N := by have := hδ.1; growth
  have either (hint : ∀ n, Law (Option (Fin (C.N n)))) (spread : ∀ n i, (hint n).pr (· = some i) ≤ 1 / C.N n) :
      Tendsto (fun n => advantage (distinguisher k) (puzzleOf (words (C.code n) (hint n)) (w n) (Q n))
        (puzzleOf (words ⊤ (hint n)) (w n) (Q n))) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => 1 - puzzleError (Fintype.card K) (C.N n))
      (by simpa using ((tendsto_puzzleError _).comp long).const_sub 1) tendsto_const_nhds ?_
      (.of_forall fun _ => advantage_le_one ..)
    filter_upwards [hw, hQ, long.eventually wide, long.eventually (eventually_large k (Fintype.card K)),
      eventually_ge_atTop 2] with n hw hQ wide large two
    exact le_advantage hδ hk large (tower n) (lt_of_le_of_lt (mod_cast two) (dual n)) (spread n)
      (mod_cast wide.trans hw.1) hw hQ
  constructor
  · simpa only [puzzle_eq] using either (fun _ => .pure none) fun n i => by simp [Law.pr]
  · have hinted := either (fun _ => law some) fun n i => by simp [pr_law, pr_unif_eq]
    simp only [← hintedPuzzle_map] at hinted
    exact hinted

end Puzzles

open Puzzles

/-- **Corollary 10.2.** -/
theorem puzzle_distinguisher : PuzzleDistinguisher := by
  classical
  intro δ hδ k hk K _ _ _ card
  have two := two_le_of_rate hδ hk
  obtain ⟨b, -, field⟩ := exists_ell_sq_eq two
  obtain ⟨C, explicit, tower, size⟩ := exists_family two card
  obtain ⟨d, enough⟩ := exists_power_ge (fun n => (size n).2.1) (polyBounded_samplesNeeded two (Fintype.card K))
  refine ⟨C, explicit, fun n hn => by simpa only [max_eq_left hn] using size n,
    fun w hw => ⟨d, fun Y => distinguisher k Y.2.2.2, ?_, ?_⟩⟩
  · efficient [psample_distinguisher (card.trans field.symm) k]
  · exact tendsto_advantage hδ hk tower (fun n => (size n).1) (fun n => (size n).2.2) (eventually_atTop.2 ⟨1, hw⟩) enough

/-- **The general permuted puzzles conjecture is false.** We take `δ = 1 / 3`, since `N / 2` is rounded down. -/
theorem puzzles_conjecture_is_false : PuzzlesConjectureIsFalse := by
  classical
  obtain ⟨k, two, hk⟩ : ∃ k : ℕ, 2 ≤ k ∧ 72 / (1 / 3 : ℝ) ^ 2 ≤ k := ⟨648, by norm_num⟩
  obtain ⟨b, hb, field⟩ := exists_ell_sq_eq two
  refine ⟨b, hb, fun K _ _ _ card => ?_⟩
  obtain ⟨C, explicit, tower, size⟩ := exists_family two (card.trans field)
  obtain ⟨d, enough⟩ := exists_power_ge (fun n => (size n).2.1) (polyBounded_samplesNeeded two (Fintype.card K))
  have half : ∀ᶠ n in atTop, (1 / 3 : ℝ) * C.N n ≤ (C.N n / 2 : ℕ) ∧ C.N n / 2 ≤ C.N n := by
    filter_upwards [eventually_ge_atTop 2] with n two
    have : (C.N n : ℝ) ≤ 3 * (C.N n / 2 : ℕ) := by have := (size n).1; norm_cast; omega
    exact ⟨by linarith, by omega⟩
  obtain ⟨plain, hinted⟩ :=
    tendsto_advantage (by norm_num) hk tower (fun n => (size n).1) (fun n => (size n).2.2) half enough
  have length := explicit.1.ptime
  refine ⟨fun conjecture => not_negligible plain (conjecture C explicit (fun n => (size n).2.2.le) d _ ?_),
    fun conjecture => not_negligible hinted (conjecture C explicit (fun n => (size n).2.2.le) d _ ?_)⟩
  all_goals efficient [psample_distinguisher card k]

end PermutedCodes
