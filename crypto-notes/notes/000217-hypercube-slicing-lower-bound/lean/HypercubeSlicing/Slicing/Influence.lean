import HypercubeSlicing.Background.Hyperplanes
import Shared.Probability.Fourier.Noise

/-!
# A polynomial chooses the vertex (Section 2.1)

Pick a vertex with probability proportional to `P(x)²`. If `P` has low degree, it changes sign along few of the edges
there: a change of sign in direction `i` contributes to the `i`th influence, and the influences have a small sum.
-/

noncomputable section

namespace HypercubeSlicing

open Finset Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Vertex ι → ℝ}

/-- The squared norm `‖P‖²`. -/
def normSq (P : Vertex ι → ℝ) : ℝ := ∑ x, P x ^ 2

/-- The influence of the `i`th coordinate on `P`, normalized as in the paper. -/
def Inf (i : ι) (P : Vertex ι → ℝ) : ℝ := (∑ x, (P x - P (flipAt i x)) ^ 2) / normSq P

/-- `P` changes sign along the edge at `x` in direction `i`. -/
def ChangesSign (P : Vertex ι → ℝ) (x : Vertex ι) (i : ι) : Prop := P x * P (flipAt i x) < 0

/-- The distribution `μ_P`, which picks `x` with probability proportional to `P(x)²`. It is not used for `P = 0`. -/
def weightedBy (P : Vertex ι → ℝ) : Law (Vertex ι) :=
  if h : 0 < normSq P then
    .ofMass (fun x => P x ^ 2 / normSq P) (fun _ => div_nonneg (sq_nonneg _) h.le)
      (by rw [← sum_div]; exact div_self h.ne')
  else unif _

theorem normSq_nonneg (P : Vertex ι → ℝ) : 0 ≤ normSq P := sum_nonneg fun _ _ => sq_nonneg _

theorem normSq_pos (hP : ∀ x, P x ≠ 0) : 0 < normSq P := sum_pos (fun x _ => sq_pos_of_ne_zero (hP x)) univ_nonempty

theorem Inf_nonneg (i : ι) (P : Vertex ι → ℝ) : 0 ≤ Inf i P :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (normSq_nonneg P)

theorem mass_weightedBy (hP : ∀ x, P x ≠ 0) (x : Vertex ι) : (weightedBy P).mass x = P x ^ 2 / normSq P := by
  rw [weightedBy, dite_eq_left (normSq_pos hP), Law.mass_ofMass]

/-- **Inequality (3.1).** By Parseval's identity, the influences sum to at most four times the degree. -/
theorem sum_Inf_le {d : ℕ} (degree : DegreeLE P d) : ∑ i, Inf i P ≤ 4 * d := by
  have parseval : ∑ i, influence P i ≤ d * (unif (Vertex ι)).ex (P · ^ 2) :=
    degree.sum_influence_le.trans <| mul_le_mul_of_nonneg_left
      (by rw [Law.variance_eq]; exact sub_le_self _ (sq_nonneg _)) d.cast_nonneg
  simp only [influence, ex_unif, div_pow, ← sum_div, ← mul_div_assoc] at parseval
  rw [div_le_div_iff_of_pos_right (Nat.cast_pos.2 Fintype.card_pos)] at parseval
  simp only [Inf, ← sum_div]
  exact div_le_of_le_mul₀ (normSq_nonneg P) (by positivity) (by rw [normSq]; linarith)

/-- A change of sign in direction `i` has probability at most half the influence. -/
theorem pr_changesSign_le (hP : ∀ x, P x ≠ 0) (i : ι) : (weightedBy P).pr (ChangesSign P · i) ≤ Inf i P / 2 := by
  classical
  rw [Law.pr_eq_sum, Inf, div_right_comm]
  simp only [mass_weightedBy hP]
  rw [← sum_div, div_le_div_iff_of_pos_right (normSq_pos hP), sum_filter, sum_div]
  refine sum_le_sum_of_edges i fun x => ?_
  have symm : ChangesSign P (flipAt i x) i ↔ ChangesSign P x i := by
    rw [ChangesSign, ChangesSign, flipAt_flipAt, mul_comm]
  simp only [symm, flipAt_flipAt]
  split_ifs with changes
  · rw [ChangesSign] at changes
    linarith
  · linarith [sq_nonneg (P x - P (flipAt i x))]

open Classical in
/-- **Inequality (2.1).** On average, `P` changes sign along at most `2 deg P` of the edges at the chosen vertex. -/
theorem ex_signChanges_le {d : ℕ} (hP : ∀ x, P x ≠ 0) (degree : DegreeLE P d) :
    (weightedBy P).ex (fun x => #{i | ChangesSign P x i}) ≤ 2 * d := by
  rw [Law.ex_card_filter (E := fun i x => ChangesSign P x i)]
  calc _ ≤ ∑ i, Inf i P / 2 := sum_le_sum fun i _ => pr_changesSign_le hP i
    _ ≤ 2 * d := by rw [← sum_div]; linarith [sum_Inf_le degree]

end HypercubeSlicing
