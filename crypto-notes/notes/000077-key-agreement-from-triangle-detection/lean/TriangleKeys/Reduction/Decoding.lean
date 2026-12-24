import TriangleKeys.Definitions.Algorithms
import Shared.Complexity.Math.F2
import Shared.Probability.Concentration.Hoeffding
import Shared.Probability.Fourier.Binary

/-!
# From a guessed bit to the index (Theorem 8.9, Step 2)

This is the easy case of the Goldreich–Levin theorem, in which all indices can be tried. Someone guesses `r ⬝ᵥ i` from `r`,
with a correlation of `ε = 1 / D`. By Parseval's identity only `O(D ^ 2)` indices can be correlated with the guesses, and `i`
is among them.

The paper collects these indices by sorting. Here they are thrown into `O(D ^ 2)` buckets at random, so that `i` is likely
to have a bucket to itself.
-/

noncomputable section
namespace TriangleKeys.Decoding
open Finset

variable {ℓ R N D : ℕ} (guess : Str ℓ → Law F2)

/-- A uniform string together with a guess. -/
def sample : Law (Str ℓ × F2) := (unif (Str ℓ)).bind fun r => (guess r).map fun a => (r, a)

/-- The *score* of an index: how well it explains the guesses. -/
def score (samples : Fin R → Str ℓ × F2) (i : Str ℓ) : ℝ := (∑ t, bitSign ((samples t).2 + (samples t).1 ⬝ᵥ i)) / R

/-- The expected score. -/
def correlation (i : Str ℓ) : ℝ := (sample guess).ex fun s => bitSign (s.2 + s.1 ⬝ᵥ i)

/-- The score has absolute value at least `3 ε / 4`. -/
def High (D : ℕ) (samples : Fin R → Str ℓ × F2) (i : Str ℓ) : Prop := 3 / 4 * (1 / D) ≤ |score samples i|

open Classical in
/-- The *candidate* of a bucket is the sum of the indices of high score that are in it. -/
def candidate (high : Str ℓ → Prop) (bucket : Str ℓ → Fin N) (j : Fin N) : Str ℓ :=
  ∑ i, if high i ∧ bucket i = j then i else 0

/-- The number of samples. -/
def passes (ℓ D : ℕ) : ℕ := 32 * (D * D) * (ℓ + 3)

/-- The number of buckets. -/
def buckets (D : ℕ) : ℕ := 16 * (D * D) + 1

instance : NeZero (buckets D) := ⟨Nat.succ_ne_zero _⟩

/-- A high score in terms of the number of wrong guesses, as an algorithm tests it. -/
theorem high_iff (pos : 0 < D) (samples : Fin (passes ℓ D) → Str ℓ × F2) (i : Str ℓ) : High D samples i ↔
    let R := passes ℓ D
    let wrong := ∑ t, ((samples t).2 + (samples t).1 ⬝ᵥ i).val
    3 * R + 8 * D * wrong ≤ 4 * D * R ∨ 3 * R + 4 * D * R ≤ 8 * D * wrong := by
  have some : 0 < passes ℓ D := by rw [passes]; positivity
  have sign (c : F2) : bitSign c = 1 - 2 * (c.val : ℝ) := by
    rcases Complexity.F2.eq_zero_or_one c with rfl | rfl <;> norm_num [ZMod.val_one]
  rw [High, score, abs_div, Nat.abs_cast, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity),
    ← abs_of_pos (a := (4 * D : ℝ)) (by positivity), ← abs_mul, le_abs]
  simp only [sign, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_le (α := ℝ),
    Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> intro le <;> linarith

theorem correlation_eq (i : Str ℓ) :
    correlation guess i = 2 * ((unif (Str ℓ)).ex fun r => (guess r).pr (· = r ⬝ᵥ i)) - 1 := by
  simp only [correlation, bitSign_add]
  exact Law.ex_bitSign_mul ..

/-- The correlations are the Fourier coefficients of the mean guess. -/
theorem correlation_eq_coeffAt (i : Str ℓ) : correlation guess i = Cube.coeffAt (fun r => (guess r).ex bitSign) i := by
  simp only [correlation, sample, Cube.coeffAt, Law.ex_bind, Law.ex_map, bitSign_add, Law.ex_mul_const, dotProduct_comm i]

/-- The indices whose correlation has absolute value at least `ε / 2`. -/
def correlated (D : ℕ) : Finset (Str ℓ) := {i | 1 / D / 2 ≤ |correlation guess i|}

/-- By Parseval's identity, there are few of them. -/
theorem card_correlated_le (pos : 0 < D) : (#(correlated guess D) : ℝ) ≤ 4 * D ^ 2 := by
  have bound : (#(correlated guess D) : ℝ) * (1 / D / 2) ^ 2 ≤ 1 := by
    simp only [correlated, correlation_eq_coeffAt]
    refine (Cube.card_large_coeffAt_mul_sq_le _ (by positivity)).trans (Law.ex_le_const _ fun r => ?_)
    exact (sq_le_one_iff_abs_le_one _).2 (Law.abs_ex_le_const _ fun a => (abs_bitSign a).le)
  rwa [show (1 / D / 2 : ℝ) ^ 2 = 1 / (4 * D ^ 2) by ring, mul_one_div, div_le_one (by positivity)] at bound

/-- By Hoeffding's inequality, all scores are likely to be within `ε / 4` of their expectations. -/
theorem pr_inaccurate_le (pos : 0 < D) :
    (((sample guess).iid (Fin (passes ℓ D))).pr fun samples => ∃ i, 1 / D / 4 ≤ |score samples i - correlation guess i|) ≤
      1 / 4 := by
  have each (i) := (sample guess).hoeffding_mean_of_abs_le_one (ι := Fin (passes ℓ D)) (ε := 1 / D / 4)
    (fun s => bitSign (s.2 + s.1 ⬝ᵥ i)) (fun _ => (abs_bitSign _).le) (by positivity)
  have exponent : (passes ℓ D : ℝ) * (1 / D / 4) ^ 2 / 2 = (ℓ + 3 : ℕ) * 1 := by
    have : (D : ℝ) ≠ 0 := by positivity
    rw [passes]
    push_cast
    field_simp
    ring
  simp only [Fintype.card_fin, exponent, Real.exp_neg, Real.exp_nat_mul] at each
  refine (Law.pr_exists_le_card_mul_const _ each).trans ?_
  calc _ = 2 ^ ℓ * (2 * (Real.exp 1 ^ (ℓ + 3))⁻¹) := by simp
    _ ≤ 2 ^ ℓ * (2 * (2 ^ (ℓ + 3))⁻¹) := by gcongr; linarith [Real.add_one_le_exp 1]
    _ = 1 / 4 := by rw [pow_add]; field_simp; norm_num

/-- An index is unlikely to share its bucket with any of a few others. -/
theorem pr_shares_le [NeZero N] (i : Str ℓ) (others : Finset (Str ℓ)) :
    (((unif (Fin N)).iid (Str ℓ)).pr fun bucket => ∃ j ∈ others, j ≠ i ∧ bucket j = bucket i) ≤ #others * (1 / N) := by
  refine Law.pr_exists_mem_le_card_mul _ _ fun j _ => ?_
  by_cases same : j = i
  · simp [same]
  · rw [Law.pr_pi_update _ j]
    simp [same, Ne.symm same, pr_unif_eq]

/-- **Step 2.** An index that is correlated with the guesses is a candidate, with probability at least 1/2. -/
theorem half_le_pr_candidate (pos : 0 < D) {i : Str ℓ} (good : 1 / D ≤ |correlation guess i|) :
    (1 / 2 : ℝ) ≤ (((sample guess).iid (Fin (passes ℓ D))).prod ((unif (Fin (buckets D))).iid (Str ℓ))).pr
      fun (samples, bucket) => ∃ j, candidate (High D samples) bucket j = i := by
  have alone : #(correlated guess D) * (1 / buckets D : ℝ) ≤ 1 / 4 := by
    rw [mul_one_div, buckets, div_le_iff₀ (by positivity)]
    push_cast
    linarith [card_correlated_le guess pos]
  have accurate := sub_le_sub_left (pr_inaccurate_le guess pos) 1
  replace alone := sub_le_sub_left ((pr_shares_le i (correlated guess D)).trans alone) 1
  rw [← Law.pr_not] at accurate alone
  have both := mul_le_mul accurate alone (by norm_num) (Law.pr_nonneg ..)
  rw [← Law.pr_prod_and] at both
  refine le_trans (by norm_num) (both.trans (Law.pr_mono _ fun (samples, bucket) ⟨accurate, alone⟩ => ⟨bucket i, ?_⟩))
  have near (j) := abs_lt.1 ((abs_abs_sub_abs_le_abs_sub ..).trans_lt (not_le.1 (not_exists.1 accurate j)))
  have high : High D samples i := by rw [High]; linarith [(near i).1]
  refine (sum_eq_single i (fun j _ other => ite_eq_right fun ⟨high, same⟩ => alone ⟨j, ?_, other, same⟩) (by simp)).trans
    (ite_eq_left ⟨high, rfl⟩)
  rw [High] at high
  exact mem_filter.2 ⟨mem_univ _, by linarith [(near j).2]⟩

end TriangleKeys.Decoding
