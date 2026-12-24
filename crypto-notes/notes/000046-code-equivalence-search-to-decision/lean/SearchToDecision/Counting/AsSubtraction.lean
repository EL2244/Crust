import SearchToDecision.Counting.Terms
import SearchToDecision.Codes.Shortening
import SearchToDecision.Labels.Correlation

/-!
# The terms are subtracted codes

The neighbor in a term can also be obtained by subtraction. Take the longer matrix `Z = (V; Y)` with the new columns
`a = (G; D)`, for a uniform corner `G`, and keep the words whose entries in `a` equal the chosen multiples of their entries in
the chosen columns. Codes that are subtracted at different columns are almost uncorrelated, and this carries over to the terms.
See part (b) of the proof of Lemma 11.12.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

variable {F E ρ ι : Type} [Field F] [Fintype E] [DecidableEq E] [Fintype ρ] [DecidableEq ρ] {u : Matrix ρ ι F → ℝ}

theorem neighborMean_eq_shortened [Fintype F] (hu : RowInvariant u) (Y : Matrix ρ ι F) {D : Matrix ρ E F} (full : D.rank = card E)
    (V : Matrix E ι F) : neighborMean u Y D V = 𝔼 G : Matrix E E F, shortened u (fromRows G D) (fromRows V Y) := by
  rw [← mean_of_leftInverse (-1 - ·) (-1 - ·) (sub_sub_cancel _) fun G => shortened u (fromRows G D) (fromRows V Y),
    ← mean_mul_independent full]
  refine Law.ex_congr _ fun Ξ => ?_
  have top : -1 * (-1 - Ξ * D) + -Ξ * D = 1 := by simp
  have bottom : D * (-1 - Ξ * D) + (1 + D * Ξ) * D = 0 := by
    simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_neg, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    abel
  have reduces : RowReduces (fromBlocks (-1) (-Ξ) D (1 + D * Ξ)) (fromRows (-1 - Ξ * D) D) :=
    ⟨.of_mul_eq_one (fromBlocks (-1 - Ξ * D) (-Ξ) D 1) (by rw [fromBlocks_multiply, top, bottom]; simp),
      by rw [fromBlocks_mul_fromRows, top, bottom]⟩
  rw [shortened_eq hu reduces, fromBlocks_mul_fromRows, toRows₂_fromRows, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_assoc, add_left_comm]

variable [Fintype ι] [DecidableEq ι] {B : Finset ι} {ν ν' : Index F E ι} {d : ℕ}

/-- The value of `u` on the code `Z`, after the columns chosen by `ν` are subtracted from `a` and altered by the columns `δ`. -/
def subtractedTerm (u : Matrix ρ ι F → ℝ) (ν : Index F E ι) (δ a : Matrix (E ⊕ ρ) E F) (Z : Matrix (E ⊕ ρ) ι F) : ℝ :=
  shortened u (a - Z * ν.select) (Z - δ * ν.place)

omit [DecidableEq E] [Fintype ι] in
theorem Index.Valid.far_iff (valid : ν'.Valid B) :
    Index.Far d ν ν' ↔ d ≤ (Finset.univ.filter fun i => (ν' i).1 ∉ ν.columns).card := by
  have same : ν'.columns \ ν.columns = (Finset.univ.filter fun i => (ν' i).1 ∉ ν.columns).image fun i => (ν' i).1 := by
    rw [Finset.sdiff_eq_filter]
    exact Finset.filter_image
  rw [Index.Far, same, Finset.card_image_of_injective _ valid.distinct]

omit [Fintype E] in
theorem Index.Valid.place_mul_select (valid : ν.Valid B) : ν.place * ν.select = 1 := by
  ext i j
  rw [Index.mul_select_apply]
  obtain rfl | ne := eq_or_ne i j
  · simp [Index.place]
  · simp [Index.place, ne, valid.distinct.ne ne.symm]

variable [Fintype F]

theorem indexTerm_eq_subtracted (hu : RowInvariant u) {Y : Matrix ρ ι F} {D : Matrix ρ E F}
    (full : (D - Y * ν.select).rank = card E) (V : Matrix E ι F) :
    indexTerm u ν Y D V = 𝔼 G : Matrix E E F, subtractedTerm u ν (fromRows 1 0) (fromRows G D) (fromRows V Y) := by
  rw [indexTerm, neighborMean_eq_shortened hu Y full, ← mean_sub_right (V * ν.select)]
  simp only [subtractedTerm, fromRows_mul, fromRows_sub, Matrix.one_mul, Matrix.zero_mul, sub_zero]

/-- If `d` columns of `ν'` are not used by `ν`, then adding random columns to them, and to the matching columns of `δ` and `a`,
keeps the second code and resamples `d` rows of the first. -/
theorem sq_correlation_subtractedTerm_le (hu : RowInvariant u) (bound : ∀ Y, |u Y| ≤ 1) (valid : ν'.Valid B)
    (far : Index.Far d ν ν') : (𝔼 δ, 𝔼 a, 𝔼 Z, subtractedTerm u ν δ a Z * subtractedTerm u ν' δ a Z) ^ 2 ≤
      𝔼 Y, u Y * T d u Y + (card F : ℝ) ^ d / (card F : ℝ) ^ card ρ := by
  obtain ⟨J, unused, size⟩ := Finset.exists_subset_card_eq (valid.far_iff.1 far)
  obtain ⟨Λ, R, onto, misses⟩ : ∃ (Λ : Matrix J E F) (R : Matrix E J F), Λ * R = 1 ∧ Λ * (ν'.place * ν.select) = 0 := by
    refine ⟨submatrix 1 Subtype.val (Equiv.refl E), submatrix 1 id Subtype.val, ?_, ?_⟩ <;> rw [one_submatrix_mul]
    · exact submatrix_one _ Subtype.val_injective
    · ext i j
      have distinct : (ν j).1 ≠ (ν' i).1 := fun equal => (Finset.mem_filter.1 (unused i.2)).2 (equal ▸ ν.mem_columns j)
      simp [Index.mul_select_apply, Index.place, distinct]
  have correlation := sq_mean_shortened_mul_le (Ω := Matrix (E ⊕ ρ) E F × Matrix (E ⊕ ρ) E F × Matrix (E ⊕ ρ) ι F) hu bound
    (fun ω => ω.2.1 - ω.2.2 * ν.select) (fun ω => ω.2.2 - ω.1 * ν.place) (fun ω => subtractedTerm u ν' ω.1 ω.2.1 ω.2.2)
    (fun f => ?uniform) (fun w => (w * Λ, w * Λ, w * Λ * ν'.place)) (fun w w' => by simp only [Matrix.add_mul, Prod.mk_add_mk])
    onto (Λ * (ν'.place - ν.place)) (fun ω w => ?first) (fun ω w => ?rest) (fun ω w => ?second)
  case uniform =>
    simp only [ex_unif_pair]
    refine (Law.ex_congr _ fun δ => ?_).trans (Law.ex_const _ _)
    rw [Law.ex_comm, Law.ex_comm _ _ f, ← mean_sub_right (δ * ν.place) fun Z => 𝔼 P, f P Z]
    exact Law.ex_congr _ fun Z => mean_sub_right _ (f · _)
  case first =>
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.mul_assoc, misses, Matrix.mul_zero]
    abel
  case rest =>
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_sub]
    abel
  case second =>
    simp only [subtractedTerm, Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.mul_assoc, valid.place_mul_select,
      Matrix.mul_one, add_sub_add_right_eq_sub]
  rw [Fintype.card_coe, size] at correlation
  have nonneg := mean_mul_T_nonneg u d
  have small := correlation.trans (mul_le_of_le_one_right (by positivity) (ex_sq_le_one _ fun _ => abs_shortened_le bound _ _))
  simpa only [ex_unif_pair, subtractedTerm] using small

/-- The mean square of an average of terms is at most that of the same average of subtracted codes, up to a negligible error. -/
theorem mean_sq_indexTerm_le (hu : RowInvariant u) (bound : ∀ Y, |u Y| ≤ 1) (μ : Law (Index F E ι)) :
    𝔼 Y, 𝔼 D, 𝔼 V, (μ.ex fun ν => indexTerm u ν Y D V) ^ 2 ≤
      𝔼 δ, 𝔼 a, 𝔼 Z, (μ.ex fun ν => subtractedTerm u ν δ a Z) ^ 2 + (4 * (card F : ℝ) ^ card E + 1) / (card F : ℝ) ^ card ρ := by
  classical
  let K (δ a : Matrix (E ⊕ ρ) E F) (Z : Matrix (E ⊕ ρ) ι F) : ℝ := μ.ex fun ν => subtractedTerm u ν δ a Z
  have K_le (δ a Z) : |K δ a Z| ≤ 1 := μ.abs_ex_le_const fun _ => abs_shortened_le bound _ _
  -- Jensen's inequality over the corner `G`.
  have corner (Y D V) : (μ.ex fun ν => indexTerm u ν Y D V) ^ 2 ≤
      𝔼 G, K (fromRows 1 0) (fromRows G D) (fromRows V Y) ^ 2 + 4 * μ.pr fun ν => (D - Y * ν.select).rank ≠ card E := by
    have near : |(μ.ex fun ν => indexTerm u ν Y D V) - 𝔼 G, K (fromRows 1 0) (fromRows G D) (fromRows V Y)| ≤
        2 * μ.pr fun ν => (D - Y * ν.select).rank ≠ card E := by
      rw [Law.ex_comm _ μ]
      exact abs_ex_sub_le_of_eq_off μ (fun ν => abs_sub_le_two (abs_neighborMean_le _ _ _ bound)
        (Law.abs_ex_le_const _ fun _ => abs_shortened_le bound _ _)) fun ν full => indexTerm_eq_subtracted hu (not_not.1 full) V
    have small : |μ.ex fun ν => indexTerm u ν Y D V| ≤ 1 := μ.abs_ex_le_const fun _ => abs_neighborMean_le _ _ _ bound
    grw [sq_le_sq_add_abs_sub small, near, Law.ex_sq_le]
    linarith
  have dependent (Y : Matrix ρ ι F) : 𝔼 D : Matrix ρ E F, (μ.pr fun ν => (D - Y * ν.select).rank ≠ card E) ≤
      (card F : ℝ) ^ card E / (card F : ℝ) ^ card ρ := by
    simp only [Law.pr_eq, Law.ex_comm _ μ]
    refine μ.ex_le_const fun ν => le_trans (le_of_eq ?_) pr_rank_ne_card_width_le
    rw [Law.pr_eq]
    exact mean_sub_right _ fun D : Matrix ρ E F => if D.rank ≠ card E then 1 else 0
  -- A row operation makes the unit vectors into any independent columns `δ`.
  have anywhere : |𝔼 _ : Matrix (E ⊕ ρ) E F, 𝔼 a, 𝔼 Z, K (fromRows 1 0) a Z ^ 2 - 𝔼 δ, 𝔼 a, 𝔼 Z, K δ a Z ^ 2| ≤
      1 * ℙ[δ : Matrix (E ⊕ ρ) E F, δ.rank ≠ card E] := by
    have range (δ) : 0 ≤ 𝔼 a, 𝔼 Z, K δ a Z ^ 2 ∧ 𝔼 a, 𝔼 Z, K δ a Z ^ 2 ≤ 1 :=
      ⟨Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _, Law.ex_le_const _ fun a => ex_sq_le_one _ (K_le δ a)⟩
    refine abs_ex_sub_le_of_eq_off _ (fun δ => abs_sub_le_of_nonneg_of_le (range _).1 (range _).2 (range δ).1 (range δ).2)
      fun δ full => ?_
    obtain ⟨S, hS, reduces⟩ := exists_rowReduces_iff.2 (not_not.1 full)
    rw [← reduces, ← mean_unit_mul hS fun a => 𝔼 Z, K (S * δ) a Z ^ 2]
    refine Law.ex_congr _ fun a => ?_
    rw [← mean_unit_mul hS fun Z => K (S * δ) (S * a) Z ^ 2]
    simp only [K, subtractedTerm, Matrix.mul_assoc, ← Matrix.mul_sub, shortened_unit_mul hu hS]
  have assembled : 𝔼 Y, 𝔼 D, 𝔼 V, 𝔼 G, K (fromRows 1 0) (fromRows G D) (fromRows V Y) ^ 2 =
      𝔼 a, 𝔼 Z, K (fromRows 1 0) a Z ^ 2 := by
    simp only [mean_fromRows, Law.ex_comm _ (unif (Matrix E E F))]
    exact Law.ex_congr _ fun G => (Law.ex_comm ..).trans (Law.ex_congr _ fun D => Law.ex_comm ..)
  change _ ≤ 𝔼 δ, 𝔼 a, 𝔼 Z, K δ a Z ^ 2 + _
  grw [corner, add_div, mul_div_assoc]
  simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul] at anywhere ⊢
  linarith [Law.ex_le_const (unif _) dependent, (abs_le.1 anywhere).2, pr_dependent_le (F := F) (E := E) (ρ := ρ)]

end SearchToDecision
