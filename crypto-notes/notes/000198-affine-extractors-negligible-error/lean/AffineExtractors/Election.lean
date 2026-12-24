import AffineExtractors.Election.Time
import AffineExtractors.Election.Winner
import AffineExtractors.Parameters
import AffineExtractors.Time

/-!
# Polylogarithmic dimension

Theorem 9.1. The source elects a short seed for itself, and the output is extracted from the same source with that seed.
The extractor is defined in `Election/Construction.lean`. Three facts make it work:

* the output for a good seed ignores everything of lower degree (`B_ignores`, Lemma 9.4);
* the winner of the election is almost always a good seed (`winner_good`, Lemma 9.7), because any few good candidates
  jump almost independently (`bias_jumps_le`, Lemma 9.6);
* the winner is given, almost exactly, by equations of lower degree (`winner_lowDegree`, Lemma 9.8).

So the output is as good as if the seed had come from elsewhere (`LowDegreeChoice.close_unif`).
-/

namespace AffineExtractors

open Filter Complexity

namespace Election.Fits

variable {E : Election} {n : ℕ} (fits : E.Fits n)
include fits

theorem total_error : E.η ^ 5 + (E.η ^ 5 + 3 * 0.671 ^ E.L + E.η ^ 8) ≤ 2 ^ (-(E.L / 2 : ℝ)) := by
  have large : 50 ≤ E.L := by have := fits.large; have := fits.large_bins; omega
  have small : E.η ≤ 0.671 ^ E.L := fits.η_le.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  calc _ ≤ 6 * (0.671 : ℝ) ^ E.L := by linarith [fits.three_mul_η_pow_le 5 1, fits.three_mul_η_pow_le 8 1, E.η_pos]
    _ ≤ 1.05 ^ E.L * 0.671 ^ E.L :=
        mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) large)) (by positivity)
    _ ≤ (2 ^ (-1 / 2 : ℝ)) ^ E.L := by rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by numerical) _
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring

theorem isAffineExtractor : IsAffineExtractor (E.m ^ 28) (2 ^ (-(E.L / 2 : ℝ))) (E.extractor (n := n)) := by
  intro x₀ U large
  let X := affineSource x₀ U
  -- Replace the winner by a choice of low degree. This almost never changes the output.
  obtain ⟨Part, part, members, choice, same⟩ := fits.winner_lowDegree X
  let output (Z : Part) : BitString n → BitString E.m := E.B E.m (E.m ^ 5) (E.list (members Z))
  have replaced : Close (E.η ^ 5) (X.map E.extractor) (X.map fun x => output (part x) x) :=
    (close_map_map _ _ _).mono ((X.pr_mono fun x => mt fun h => by rw [extractor, h]).trans same)
  -- The new seed is almost always good, as the winner is.
  have good : (X.pr fun x => ¬E.GoodSeed U (E.list (members (part x)))) ≤ E.η ^ 5 + 3 * 0.671 ^ E.L :=
    (X.pr_le_add fun x bad => imp_iff_not_or.1 fun h => h ▸ bad).trans (add_le_add same (fits.winner_good large x₀))
  -- The output for a good seed has higher degree than the choice, and ignores it.
  have uniform := (choice.mono (by omega) le_rfl).close_unif (F := output) (by positivity)
    fun Z h => fits.B_ignores (U := U) le_rfl (le_self_add.trans fits.R₁_le) le_rfl h x₀
  have price := fits.price (t := 1) (by simpa using fits.absorb 2 0 2)
  rw [mul_one] at price
  exact (replaced.trans (uniform.mono (add_le_add good price))).mono fits.total_error

end Election.Fits

/-- The extractor of Construction 9.5, for inputs of `n` bits and bins of size `L`. -/
noncomputable def electionExtractor (n L : ℕ) : BitString n → BitString (8 * L * chi n) := Election.extractor ⟨chi n, L⟩

theorem explicit_electionExtractor : Explicit electionExtractor :=
  (Election.ptime_extractor (E := fun a : Σ n, ℕ × BitString n => ⟨chi a.1, a.2.1⟩) (by polytime) (by polytime)
    (ptime_two_pow_chi (by polytime)).pbound (by polytime)).polyTime

/-- **Theorem 9.1,** for the extractor of Construction 9.5. -/
theorem electionExtractor_extracts (n L : ℕ) (hn : 2 ^ 1000 ≤ n) (power_of_two : ∃ l, L = 2 ^ l)
    (large_bins : 8 * chi n ≤ L) (dimension : (8 * L * chi n) ^ 28 ≤ n) :
    IsAffineExtractor ((8 * L * chi n) ^ 28) (2 ^ (-(L / 2 : ℝ))) (electionExtractor n L) := by
  have large : 6000 ≤ chi n := Nat.mul_le_mul_left 6 (le_clog hn)
  have many : n ^ 6 ≤ 2 ^ chi n := (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two n) 6).trans (pow_mul' ..).ge
  exact Election.Fits.isAffineExtractor (E := ⟨chi n, L⟩) ⟨large, many, power_of_two, large_bins, dimension⟩

theorem polylogarithmic_dimension : PolylogarithmicDimension :=
  ⟨electionExtractor, explicit_electionExtractor, electionExtractor_extracts⟩

end AffineExtractors
