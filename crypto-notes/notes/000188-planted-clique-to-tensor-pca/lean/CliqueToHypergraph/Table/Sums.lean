import CliqueToHypergraph.Prediction.Rows
import CliqueToHypergraph.Signs.Uncorrelated

/-!
# Summing turns uncorrelated entries into independent ones (Section 2.3)

Each entry of the new table is a coin toss, biased by the sum of a row of the old table. The uncorrelated signs in the
row contribute an almost constant signal to the sum, and the independent fair signs contribute the noise.
-/

noncomputable section

namespace CliqueToHypergraph

open Finset

variable {S F : Type} [Fintype S] [Fintype F]

/-- A sign for each row of the table, whose mean is the sum of the row divided by `L` (and clipped). -/
def sumUp (L : ℝ) (table : S × F → Bool) : Law (S → Bool) := signs fun σ => (∑ j, sgn (table (σ, j))) / L

/-- The bias that results from a constant `signal` and from one fair sign for each element of `F`. -/
def biasThroughNoise (F : Type) [Fintype F] (L signal : ℝ) : ℝ :=
  (signs fun _ : F => 0).ex fun z => clip (signal + (∑ j, sgn (z j)) / L)

/-- The noise is symmetric. -/
theorem two_mul_biasThroughNoise (L signal : ℝ) : 2 * biasThroughNoise F L signal =
    (signs fun _ : F => 0).ex fun z => clip (signal + (∑ j, sgn (z j)) / L) + clip (signal - (∑ j, sgn (z j)) / L) := by
  rw [Law.ex_add, two_mul]
  refine congrArg (biasThroughNoise F L signal + ·) ?_
  have flip : Function.Involutive fun (z : F → Bool) j => !z j := fun z => by simp
  rw [biasThroughNoise, signs_zero, ← ex_unif_comp (law_bijective flip.bijective)]
  simp only [sgn_not, sum_neg_distrib, neg_div, sub_eq_add_neg]

theorem biasThroughNoise_zero (L : ℝ) : biasThroughNoise F L 0 = 0 := by
  simpa using two_mul_biasThroughNoise (F := F) L 0

/-- If the noise is seldom clipped, then half of the signal survives. -/
theorem le_biasThroughNoise {L a signal : ℝ} (hL : 0 < L) (quiet : 8 * Fintype.card F ≤ L ^ 2) (nonneg : 0 ≤ a)
    (small : a ≤ 1 / 2) (le : a ≤ signal) : a / 2 ≤ biasThroughNoise F L signal := by
  have pointwise (x : ℝ) : 2 * a - 8 * a * x ^ 2 ≤ clip (signal + x) + clip (signal - x) := by
    rcases le_total |x| (1 / 2) with h | h
    · obtain ⟨_, _⟩ := abs_le.1 h
      have up := clip_mono (show a + x ≤ signal + x by linarith)
      have down := clip_mono (show a - x ≤ signal - x by linarith)
      rw [clip_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)] at up down
      linarith [mul_nonneg nonneg (sq_nonneg x)]
    · have odd := clip_mono (show -(signal - x) ≤ signal + x by linarith)
      have large := pow_le_pow_left₀ (by norm_num) h 2
      rw [clip_neg] at odd
      rw [sq_abs] at large
      linarith [mul_le_mul_of_nonneg_left large nonneg]
  have variance : ((signs fun _ : F => 0).ex fun z => ((∑ j, sgn (z j)) / L) ^ 2) ≤ 1 / 8 := by
    have := uncorrelated_sum_sq_le (signs fun _ : F => 0) univ (fun j z => z j) (b := clip 0)
      (fun j _ => ex_signs_sgn _ j) fun _ _ _ _ ne => signs_uncorrelated _ ne
    simp only [clip_zero, mul_zero, sub_zero, card_univ] at this
    simp only [div_pow, Law.ex_div_const]
    exact (div_le_iff₀ (pow_pos hL 2)).2 (by linarith)
  have := (signs fun _ : F => 0).ex_mono fun z => pointwise ((∑ j, sgn (z j)) / L)
  rw [← two_mul_biasThroughNoise, Law.ex_sub, Law.ex_const, Law.ex_const_mul] at this
  linarith [mul_le_mul_of_nonneg_left variance nonneg]

/-- Given the means of the old table, the new signs are independent. -/
theorem signs_bind_sumUp (L : ℝ) (m : S × F → ℝ) : (signs m).bind (sumUp L) =
    signs fun σ => (signs fun j => m (σ, j)).ex fun z => clip ((∑ j, sgn (z j)) / L) := by
  rw [← pi_bind_signs _ fun _ _ _ => abs_clip_le _, signs, Law.pi_uncurry, Law.map_bind]
  simp only [sumUp, signs, randomSign_clip]

/-- The signs on `B` act like a constant signal, to the extent that their sum is constant. -/
theorem abs_sub_biasThroughNoise_le [DecidableEq F] {L : ℝ} (hL : 0 < L) {B : Finset F} {m : F → ℝ}
    (fair : ∀ j ∉ B, m j = 0) (c : ℝ) :
    |((signs m).ex fun z => clip ((∑ j, sgn (z j)) / L)) - biasThroughNoise (Bᶜ : Finset F) L (c / L)|
      ≤ ((signs m).ex fun z => |∑ j ∈ B, sgn (z j) - c|) / L := by
  have noise : (signs fun _ : (Bᶜ : Finset F) => 0) = (signs m).map fun z j => z j.1 := by
    rw [signs_map_comp m Subtype.val_injective]
    exact congrArg _ (funext fun j => (fair j.1 (mem_compl.1 j.2)).symm)
  rw [biasThroughNoise, noise, Law.ex_map, ← Law.ex_div_const]
  refine Law.abs_ex_sub_le _ fun z => (abs_clip_sub_clip_le _ _).trans_eq ?_
  rw [sum_coe_sort Bᶜ fun j => sgn (z j), ← sum_add_sum_compl B, ← add_div, ← sub_div, add_sub_add_right_eq_sub,
    abs_div, abs_of_pos hL]

/-- If the biased entries of the old table are uncorrelated and form a block `inside × B`, then the new table is close
to one with independent signs that have some bias `b` inside. -/
theorem close_sumUp {inside : S → Prop} {B : Finset F} {μ : ℝ} {means : Law (S × F → ℝ)}
    (h : PairwiseBiased (fun J => inside J.1 ∧ J.2 ∈ B) μ means) {L a : ℝ} (hL : 0 < L)
    (quiet : 8 * Fintype.card F ≤ L ^ 2) (nonneg : 0 ≤ a) (small : a ≤ 1 / 2) (le : a ≤ B.card * μ / L) :
    ∃ b, a / 2 ≤ b ∧ b ≤ 1 ∧
      Close (Fintype.card S * (√B.card / L / 2)) ((means.bind signs).bind (sumUp L)) (planted b inside) := by
  classical
  have fewer : (Fintype.card (Bᶜ : Finset F) : ℝ) ≤ Fintype.card F := Nat.cast_le.2 (Fintype.card_subtype_le _)
  refine ⟨biasThroughNoise (Bᶜ : Finset F) L (B.card * μ / L), le_biasThroughNoise hL (by linarith) nonneg small le,
    Law.ex_le_const _ fun _ => (abs_le.1 (abs_clip_le _)).2, ?_⟩
  rw [Law.bind_bind, ← means.bind_const (planted _ _)]
  simp only [signs_bind_sumUp]
  refine (Close.bind_ex means fun m => close_signs _ _).mono ?_
  rw [Law.ex_sum, ← card_univ, ← nsmul_eq_mul univ.card, ← sum_const]
  refine sum_le_sum fun σ _ => ?_
  rw [Law.ex_div_const]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  split_ifs with hσ
  · refine (means.ex_mono_support fun m hm =>
      abs_sub_biasThroughNoise_le hL (fun j hj => h.outside m hm (σ, j) fun h => hj h.2) _).trans ?_
    rw [Law.ex_div_const]
    refine div_le_div_of_nonneg_right (uncorrelated_sum_abs_le (means.bind fun m => signs fun j => m (σ, j)) B
      (fun j z => z j) (fun j hj => ?_) fun i hi j hj ne => ?_) hL.le
    · exact (means.ex_congr_support fun m hm => by rw [ex_signs_sgn, clip_of_abs_le (h.bounded m hm _)]).trans
        (h.bias (σ, j) ⟨hσ, hj⟩)
    · rw [← pow_two, ← h.uncorrelated (σ, i) (σ, j) ⟨hσ, hi⟩ ⟨hσ, hj⟩ (by simpa using ne)]
      exact means.ex_congr_support fun m hm => by
        rw [signs_uncorrelated _ ne, clip_of_abs_le (h.bounded m hm _), clip_of_abs_le (h.bounded m hm _)]
  · refine means.ex_le_const_support fun m hm => ?_
    have fair := biasThroughNoise_zero (F := F) L
    simp only [biasThroughNoise, zero_add] at fair
    simp only [fun j => h.outside m hm (σ, j) fun h => hσ h.1, fair, sub_self, abs_zero]
    positivity

end CliqueToHypergraph
