import UnconditionalEncryption.Degree.Planting
import UnconditionalEncryption.Degree.Rows
import Shared.LinearAlgebra.Estimates

/-!
# One level on top of another (Section 12.2)

Draw a column `η` of hidden bits from a density `P`, and then each row `u` from a density `p u (η u)`. Two facts about the
resulting density of the table are needed: it changes little when the ingredients do, and degrees multiply.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Finset Cube

variable {ι κ : Type}

theorem abs_mul_sub_mul_le {p q p' q' e : ℝ} (nonneg : 0 ≤ p) (nonneg' : 0 ≤ p') (close : |p' - q'| ≤ e - p') :
    |p * p' - q * q'| ≤ (p + |p - q|) * e - p * p' := by
  have q'_le : |q'| ≤ e := by linarith [abs_sub_abs_le_abs_sub q' p', abs_sub_comm q' p', abs_of_nonneg nonneg']
  calc |p * p' - q * q'| = |p * (p' - q') + (p - q) * q'| := congrArg _ (by ring)
    _ ≤ p * |p' - q'| + |p - q| * |q'| := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg nonneg])
    _ ≤ p * (e - p') + |p - q| * e := by gcongr
    _ = (p + |p - q|) * e - p * p' := by ring

theorem abs_prod_sub_prod_le (s : Finset ι) {p : ι → ℝ} (q : ι → ℝ) (nonneg : ∀ i, 0 ≤ p i) :
    |∏ i ∈ s, p i - ∏ i ∈ s, q i| ≤ ∏ i ∈ s, (p i + |p i - q i|) - ∏ i ∈ s, p i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s new ih =>
    simp only [prod_insert new]
    exact abs_mul_sub_mul_le (nonneg i) (prod_nonneg fun i _ => nonneg i) ih

variable [Fintype ι] [Fintype κ]

/-- The right side of (12.1). -/
def twoLevels (P : (ι → F2) → ℝ) (p : ι → F2 → (κ → F2) → ℝ) (b : ι × κ → F2) : ℝ :=
  (unif (ι → F2)).ex fun η => P η * ∏ u, p u (η u) fun c => b (u, c)

/-- The errors of the column and of all the rows compound. -/
theorem twoLevels_close {P Q : (ι → F2) → ℝ} {p q : ι → F2 → (κ → F2) → ℝ} {ε ε' : ℝ}
    (column : IsDensity P) (rows : ∀ u η, IsDensity (p u η))
    (columnClose : ((unif (ι → F2)).ex fun η => |P η - Q η|) ≤ ε) (nonneg : 0 ≤ ε')
    (rowsClose : ∀ u η, ((unif (κ → F2)).ex fun c => |p u η c - q u η c|) ≤ ε') :
    ((unif (ι × κ → F2)).ex fun b => |twoLevels P p b - twoLevels Q q b|) ≤ (1 + ε) * (1 + ε') ^ Fintype.card ι - 1 := by
  let upper (u : ι) (η : F2) (c : κ → F2) : ℝ := p u η c + |p u η c - q u η c|
  have mean_upper (η : ι → F2) :
      ((unif (ι × κ → F2)).ex fun b => ∏ u, upper u (η u) fun c => b (u, c)) ≤ (1 + ε') ^ Fintype.card ι := by
    rw [ex_prod_rows fun u => upper u (η u), ← card_univ, ← prod_const]
    refine prod_le_prod₀ (fun u _ => Law.ex_nonneg _ _ fun c => add_nonneg ((rows _ _).nonneg c) (abs_nonneg _)) fun u _ => ?_
    rw [Law.ex_add, (rows u (η u)).mean]
    linarith [rowsClose u (η u)]
  have mean (η : ι → F2) : ((unif (ι × κ → F2)).ex fun b => ∏ u, p u (η u) fun c => b (u, c)) = 1 :=
    (ex_prod_rows fun u => p u (η u)).trans (prod_eq_one fun u _ => (rows _ _).mean)
  calc ((unif (ι × κ → F2)).ex fun b => |twoLevels P p b - twoLevels Q q b|)
      ≤ (unif (ι × κ → F2)).ex fun b => (unif (ι → F2)).ex fun η =>
          (P η + |P η - Q η|) * (∏ u, upper u (η u) fun c => b (u, c)) - P η * ∏ u, p u (η u) fun c => b (u, c) :=
        Law.ex_mono _ fun b => Law.abs_ex_sub_le _ fun η => abs_mul_sub_mul_le (column.nonneg η)
          (prod_nonneg fun u _ => (rows _ _).nonneg _) (abs_prod_sub_prod_le univ _ fun u => (rows _ _).nonneg _)
    _ ≤ (unif (ι → F2)).ex fun η => (P η + |P η - Q η|) * (1 + ε') ^ Fintype.card ι - P η := by
        rw [Law.ex_comm]
        refine Law.ex_mono _ fun η => ?_
        rw [Law.ex_sub, Law.ex_const_mul, Law.ex_const_mul, mean, mul_one]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left (mean_upper η) (add_nonneg (column.nonneg η) (abs_nonneg _))) _
    _ ≤ (1 + ε) * (1 + ε') ^ Fintype.card ι - 1 := by
        rw [Law.ex_sub, Law.ex_mul_const, Law.ex_add, column.mean]
        gcongr

/-- **Degrees multiply.** A parity of less than 1/256 of the table is heavy in less than 1/16 of the rows. In the other rows it
cannot see the hidden bit, and it sees too few hidden bits to notice the density of the column. -/
theorem coeffAt_twoLevels {Q : (ι → F2) → ℝ} {q : ι → F2 → (κ → F2) → ℝ} (column : LooksUniform Q)
    (rows : ∀ u η, LooksUniform (q u η)) {ξ : ι × κ → F2}
    (low : hammingNorm ξ < (Fintype.card ι * Fintype.card κ / 256 : ℝ)) :
    coeffAt (twoLevels Q q) ξ = coeffAt (twoLevels (fun _ => 1) q) ξ := by
  classical
  let factor (u : ι) (η : F2) : ℝ := coeffAt (q u η) fun c => ξ (u, c)
  have parseval (P : (ι → F2) → ℝ) :
      coeffAt (twoLevels P q) ξ = ∑ ζ, coeffAt P ζ * coeffAt (fun η => ∏ u, factor u (η u)) ζ := by
    rw [plancherel_coeffAt]
    refine (coeffAt_ex _ _ ξ).trans (Law.ex_congr _ fun η => ?_)
    rw [coeffAt_const_mul, coeffAt_prod_rows fun u => q u (η u)]
  rw [parseval, parseval]
  refine sum_congr rfl fun ζ _ => ?_
  rcases lt_or_ge (16 * hammingNorm ζ) (Fintype.card ι) with few | many
  · rw [column ζ few]
  obtain ⟨u, involved, light⟩ : ∃ u, ζ u ≠ 0 ∧ 16 * (hammingNorm fun c => ξ (u, c)) < Fintype.card κ := by
    by_contra none
    have heavy : (hammingNorm ζ : ℝ) * (Fintype.card κ / 16) ≤ hammingNorm ξ := le_hammingNorm_of_rows fun u mem => by
      rw [div_le_iff₀' (by norm_num)]
      exact_mod_cast not_lt.1 fun light => none ⟨u, (mem_filter.1 mem).2, light⟩
    have many' : (Fintype.card ι : ℝ) ≤ 16 * hammingNorm ζ := by exact_mod_cast many
    linarith [mul_le_mul_of_nonneg_right many' (Nat.cast_nonneg (α := ℝ) (Fintype.card κ))]
  have blind : factor u 0 = factor u 1 := (rows u 0 _ light).trans (rows u 1 _ light).symm
  have zero : coeffAt (fun η => ∏ u, factor u (η u)) ζ = 0 := by
    rw [coeffAt]
    simp only [dotProduct, bitSign_sum, ← prod_mul_distrib]
    rw [ex_unif_prod fun u (η : F2) => factor u η * bitSign (ζ u * η)]
    refine prod_eq_zero (mem_univ u) ?_
    rw [ex_unif_F2, (by decide : ∀ x : F2, x ≠ 0 → x = 1) _ involved, blind]
    simp
  rw [zero, mul_zero, mul_zero]

end UnconditionalEncryption
