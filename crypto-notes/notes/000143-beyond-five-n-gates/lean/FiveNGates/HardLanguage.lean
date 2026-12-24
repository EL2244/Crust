import FiveNGates.Decompositions
import FiveNGates.Statements
import Shared.Complexity.Circuit.Bridge

/-!
# A language in P that needs 5.23 n gates

For large `n`, the extractor of Chattopadhyay and Liao needs far less entropy than Theorem 1.1 allows, and the term
`2 ^ (-√n)` disappears into its error. So no small circuit predicts it, and in particular none computes it.
-/

namespace FiveNGates

open Filter Real
open Complexity (Lang SIZE io atLength InSize IsProj)

variable {n : ℕ}

/-- Polylogarithmic entropy is eventually less than `ε n`. -/
theorem eventually_logb_pow_le (C : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop, logb 2 x ^ C ≤ ε * x := by
  filter_upwards [(isLittleO_pow_logb_id_atTop (b := 2) (n := C)).def hε, eventually_ge_atTop 0] with x small nonneg
  exact (le_norm_self _).trans (small.trans_eq (by rw [id, norm_of_nonneg nonneg]))

/-- A polynomially small error stays so when `2 ^ (-√n)` is added to it. -/
theorem eventually_error_le {c : ℝ} (hc : 0 < c) : ∀ᶠ x : ℝ in atTop, x ^ (-c) + 2 ^ (-√x) ≤ x ^ (-(c / 2)) := by
  filter_upwards [(isLittleO_log_rpow_atTop one_half_pos).def (div_pos (log_pos one_lt_two) hc),
    (tendsto_rpow_neg_atTop (half_pos hc)).eventually (gt_mem_nhds one_half_pos), eventually_gt_atTop 0]
    with x logarithm half pos
  rw [← sqrt_eq_rpow, norm_eq_abs, norm_eq_abs, abs_of_nonneg (sqrt_nonneg x), div_mul_eq_mul_div,
    le_div_iff₀ hc] at logarithm
  have smaller : 2 ^ (-√x) ≤ x ^ (-c) := by
    rw [rpow_def_of_pos two_pos, rpow_def_of_pos pos, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self (log x)) hc.le]
  have square : x ^ (-c) = x ^ (-(c / 2)) * x ^ (-(c / 2)) := by rw [← rpow_add pos, ← neg_add, add_halves]
  linarith [mul_le_mul_of_nonneg_left half.le (rpow_nonneg pos.le (-(c / 2)))]

/-- It makes no difference to a circuit whether its bits are called `Bool` or `F2`. -/
theorem hasCirc_slice {L : Lang} {s : ℕ} (h : InSize .binary (atLength L n) s) : HasCirc (slice L n) s :=
  IsProj.id.ofBool.comp_circ (h.hasCirc.comp_proj (.pi fun i => (IsProj.apply i).toBool))

/-- A language that small circuits cannot predict is not computed by them at any large length. -/
theorem not_mem_io_size {L : Lang} {s : ℕ → ℕ}
    (hard : ∀ᶠ n in atTop, ∀ f : BitString n → F2, HasCirc f (s n) → agreement f (slice L n) < 1) :
    L ∉ io (SIZE s) := by
  rintro ⟨L', small, same⟩
  obtain ⟨n, same, small, hard⟩ := (same.and_eventually (Eventually.and small hard)).exists
  simpa [agreement] using hard _ (hasCirc_slice (L := L) (same ▸ small))

/-- If circuits of `c n` gates have sumset decompositions of a positive rate, then the extractor is hard for them. -/
theorem IsExtractorLanguage.isHard {L : Lang} (h : IsExtractorLanguage L) {c ε : ℝ} (rate : 0 < ε)
    (decompose : ∀ᶠ n : ℕ in atTop, ∀ f : BitString n → F2, HasCirc f ⌊c * n⌋₊ → HasSumsetDecomposition f ε) :
    IsHard L c := by
  obtain ⟨C, γ, pos, extractor⟩ := h
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have average : ∀ᶠ n : ℕ in atTop, ∀ f : BitString n → F2, HasCirc f ⌊c * n⌋₊ →
      agreement f (slice L n) ≤ 1 / 2 + n ^ (-(γ / 2)) := by
    filter_upwards [extractor, decompose, eventually_gt_atTop 0, cast.eventually (eventually_logb_pow_le C rate),
      cast.eventually (eventually_error_le pos)] with n extractor decompose large entropy error f small
    linarith [(decompose f small).agreement_le (extractor.mono entropy le_rfl) large]
  refine ⟨not_mem_io_size ?_, γ / 2, half_pos pos, average⟩
  filter_upwards [average,
    cast.eventually ((tendsto_rpow_neg_atTop (half_pos pos)).eventually (gt_mem_nhds one_half_pos))]
    with n average half f small
  linarith [average f small]

theorem SmallCircuitsDecompose.extractorLanguagesAreHard (h : SmallCircuitsDecompose) : ExtractorLanguagesAreHard :=
  fun _ extractor => extractor.isHard (by norm_num) ((eventually_ge_atTop _).mono h)

theorem ExtractorLanguagesAreHard.hardLanguageInP (h : ExtractorLanguagesAreHard) : HardLanguageInP :=
  fun ⟨L, inP, extractor⟩ => ⟨L, inP, h L extractor⟩

/-- The plain cut gives the same conclusion, for any constant that it reaches. -/
theorem Reaches.isHard {c : ℝ} (h : Reaches c) {L : Lang} (extractor : IsExtractorLanguage L) : IsHard L c :=
  let ⟨_, rate, rectangles⟩ := h
  extractor.isHard rate (rectangles.mono fun _ h f small => (h f small).hasSumsetDecomposition)

end FiveNGates
