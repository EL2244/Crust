import MaxCutOneWay.Statements
import MaxCutOneWay.Cuts.Finding
import MaxCutOneWay.Cuts.Length
import MaxCutOneWay.Cuts.PolyTime
import MaxCutOneWay.Cuts.Security
import MerklePuzzles.Weakening

/-! # A one-way function from cuts (Theorems 7.2 and 1.1) -/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Filter

/-- Every size `S ≥ 1` has an exponent. -/
theorem exists_exponential_eq {S : ℝ} (one : 1 ≤ S) {N : ℕ} (pos : 0 < N) : ∃ s, 0 ≤ s ∧ exponential s N = S := by
  refine ⟨Real.logb 2 S / N, div_nonneg (Real.logb_nonneg one_lt_two one) N.cast_nonneg, ?_⟩
  rw [exponential, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 pos.ne'), Real.rpow_logb two_pos (by norm_num) (by linarith)]

namespace Admissible
variable {γ c : ℝ} {σ : ℚ} {C : ℕ} (h : Admissible γ c σ C)
include h

theorem isPolynomial {e : ℕ} (lt : 5 + 2 * (σ * C) < e) : IsPolynomial σ C e :=
  have := h.constants
  ⟨cutParameters.inputLength_le σ C (h.pos.trans h.share.1) lt, efficient_cutFunction σ C⟩

/-- **Theorem 7.2 (a)** is about circuits of all sizes at once. It is enough to consider the sizes `2 ^ (i η N)`, for a
small step `η` and finitely many `i`. -/
theorem all_sizes {P : ℕ → Problem} (problem : ReducesToExactWeight P) :
    ∀ᶠ N in atTop, ¬ (P N).SolvedWithoutCoins (exponential γ N) →
      ∀ S ≥ (1 : ℝ), ∀ A, InSize A S → inversion (cutFunction σ C N) A < S * exponential (-c) N := by
  obtain ⟨η, pos, room⟩ := h.exists_room
  have grid (i : Fin (⌊c / η⌋₊ + 1)) :=
    have below : i.val * η ≤ c := (le_div_iff₀ pos).1 ((Nat.le_floor_iff (div_pos h.pos pos).le).1 i.is_le)
    (room.secure problem (e := (i.val + 1) * η) (by positivity) (sub_nonneg.2 below) (by linarith)).1
  filter_upwards [eventually_all.2 grid, eventually_gt_atTop 0] with N grid N_pos hard S one A small
  obtain ⟨s, nonneg, rfl⟩ := exists_exponential_eq one N_pos
  rw [← exponential_add]
  rcases le_or_gt s c with le | gt
  · -- Round the exponent `s` up to the next multiple of `η`.
    have lower := (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg nonneg pos.le))
    have upper := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one (s / η))
    have fails := grid ⟨⌊s / η⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right le pos.le))⟩ hard A
      (small.of_le (exponential_mono upper.le N))
    exact fails.trans_le (exponential_mono (by dsimp only; linarith only [lower]) N)
  · -- For larger circuits the bound exceeds 1.
    exact (Law.ex_le_const _ fun _ => Law.pr_le_one ..).trans_lt
      (Real.one_lt_rpow one_lt_two (mul_pos (by linarith only [gt]) (Nat.cast_pos.2 N_pos)))

theorem oneWayIfMaxCutNeeds : OneWayIfMaxCutNeeds γ σ C := by
  refine ⟨c / 2, half_pos h.pos, fun c₀ P mem => ?_⟩
  have problem : P ∈ cutProblems ∪ Set.range findMaxCut := by aesop (add simp cutProblems)
  obtain ⟨P', reduces, forCircuits, forPrograms⟩ := exists_as_hard problem (2 ^ ·) (exponential γ)
  exact (h.oneWay reduces).imp (· ∘ forCircuits) (· ∘ forPrograms)

end Admissible

/-- **Theorem 7.2.** -/
theorem one_way_from_cuts : OneWayFromCuts := by
  intro γ c _ lt_one pos bound
  obtain ⟨σ, C, h⟩ := exists_admissible lt_one pos bound
  obtain ⟨e, length⟩ := exists_nat_gt (5 + 2 * (σ * C))
  exact ⟨σ, C, e, h.isPolynomial length, fun P problem => ⟨h.all_sizes (.of_mem problem),
    fun c' pos' lt => (h.secure (.of_mem problem) (sub_pos.2 lt).le pos'.le (sub_add_cancel c c').le).2⟩⟩

/-- Nearly all the excess over the threshold goes into keeping `C` small, so `c` is tiny. -/
theorem admissible_headline (fast : ω ≤ 2.372) : Admissible 0.906 (1 / 10 ^ 7) 0.0948826 3400 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num at fast ⊢; linarith, by norm_num⟩

theorem admissible_shorter (fast : ω ≤ 2.372) : Admissible 0.95 (1 / 10 ^ 5) 0.1027 57 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num at fast ⊢; linarith, by norm_num⟩

/-- **Theorem 1.1.** -/
theorem headline : Headline := fun fast =>
  ⟨(admissible_headline fast).isPolynomial (by norm_num), (admissible_headline fast).oneWayIfMaxCutNeeds⟩

theorem shorter_inputs : ShorterInputs := fun fast =>
  ⟨(admissible_shorter fast).isPolynomial (by norm_num), (admissible_shorter fast).oneWayIfMaxCutNeeds⟩

end MaxCutOneWay
