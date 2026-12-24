import SearchToDecision.Codes.RowReduction
import SearchToDecision.Codes.FullRank

/-!
# Properties of row reduction and shortening

The value of `reduced` does not depend on the row operations that were used, and on a uniform matrix it is distributed like the
function that it came from.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

variable {F E ρ ι : Type} [Field F] [Fintype E] [DecidableEq E] [Fintype ρ] [DecidableEq ρ]
  {S S' : Matrix (E ⊕ ρ) (E ⊕ ρ) F} {P : Matrix (E ⊕ ρ) E F} {Θ : Matrix E ι F → Matrix ρ ι F → ℝ} {y : Matrix ρ ι F → ℝ}

omit [DecidableEq ρ] in
theorem rank_fromRows_one (D : Matrix ρ E F) : (fromRows (1 : Matrix E E F) D).rank = card E :=
  rank_eq_card_width_iff_exists_left_inverse.2 ⟨fromCols 1 0, by rw [fromCols_mul_fromRows]; simp⟩

theorem exists_rowReduces_iff : (∃ S, RowReduces S P) ↔ P.rank = card E := by
  refine ⟨?_, fun full => exists_unit_mul_eq full (rank_fromRows_one 0)⟩
  rintro ⟨_, ⟨S, rfl⟩, reduces⟩
  rw [← rank_unit_mul S P, reduces, rank_fromRows_one]

/-- A row operation that keeps the first unit vectors does not change the value. -/
theorem BlockInvariant.unit_mul (hΘ : BlockInvariant Θ) (keeps : RowReduces S (fromRows 1 0)) (Z : Matrix (E ⊕ ρ) ι F) :
    Θ (S * Z).toRows₁ (S * Z).toRows₂ = Θ Z.toRows₁ Z.toRows₂ := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, S = fromBlocks a b c d := ⟨_, _, _, _, (fromBlocks_toBlocks S).symm⟩
  obtain ⟨B, A, rfl⟩ : ∃ B A, Z = fromRows B A := ⟨_, _, (fromRows_toRows Z).symm⟩
  obtain ⟨unit, first⟩ := keeps
  rw [fromBlocks_mul_fromRows] at first ⊢
  obtain rfl : a = 1 := by simpa using congrArg toRows₁ first
  obtain rfl : c = 0 := by simpa using congrArg toRows₂ first
  simpa using hΘ B A b d (isUnit_fromBlocks_zero₂₁.1 unit).2

theorem reduced_eq (hΘ : BlockInvariant Θ) (reduces : RowReduces S P) (Z : Matrix (E ⊕ ρ) ι F) :
    reduced Θ P Z = Θ (S * Z).toRows₁ (S * Z).toRows₂ := by
  have some : ∃ S, RowReduces S P := ⟨S, reduces⟩
  obtain ⟨⟨S, rfl⟩, first⟩ := reduces
  have undo {κ : Type} (W : Matrix (E ⊕ ρ) κ F) : some.choose * S.inv * (S.val * W) = some.choose * W := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.inv, S.inv_val, Matrix.one_mul]
  have keeps : RowReduces (some.choose * S.inv) (fromRows 1 0) :=
    ⟨some.choose_spec.1.mul S⁻¹.isUnit, by nth_rw 1 [← first]; rw [undo, some.choose_spec.2]⟩
  rw [reduced, dite_eq_left some, ← undo Z, hΘ.unit_mul keeps]

theorem reduced_of_rank_ne (Θ : Matrix E ι F → Matrix ρ ι F → ℝ) (dependent : P.rank ≠ card E) (Z : Matrix (E ⊕ ρ) ι F) :
    reduced Θ P Z = 0 :=
  dite_eq_right (mt exists_rowReduces_iff.1 dependent)

/-- Every value of `reduced Θ` is zero or a value of `Θ`. -/
theorem reduced_cases (Q : ℝ → Prop) (zero : Q 0) (values : ∀ B A, Q (Θ B A)) (P : Matrix (E ⊕ ρ) E F)
    (Z : Matrix (E ⊕ ρ) ι F) : Q (reduced Θ P Z) := by
  unfold reduced
  split
  · exact values _ _
  · exact zero

theorem reduced_unit_mul (hΘ : BlockInvariant Θ) (hS : IsUnit S) (P : Matrix (E ⊕ ρ) E F) (Z : Matrix (E ⊕ ρ) ι F) :
    reduced Θ (S * P) (S * Z) = reduced Θ P Z := by
  by_cases full : (S * P).rank = card E
  · obtain ⟨S', reduces⟩ := exists_rowReduces_iff.2 full
    rw [reduced_eq hΘ reduces, reduced_eq hΘ (S := S' * S) ⟨reduces.1.mul hS, (Matrix.mul_assoc ..).trans reduces.2⟩,
      Matrix.mul_assoc]
  · obtain ⟨S, rfl⟩ := hS
    rw [reduced_of_rank_ne Θ full, reduced_of_rank_ne Θ (rank_unit_mul S P ▸ full)]

/-- Row reduction commutes with operations on the other columns. -/
theorem reduced_mul {κ : Type} [Fintype κ] (Θ : Matrix E ι F → Matrix ρ ι F → ℝ) (P : Matrix (E ⊕ ρ) E F)
    (Z : Matrix (E ⊕ ρ) κ F) (R : Matrix κ ι F) : reduced Θ P (Z * R) = reduced (fun B A => Θ (B * R) (A * R)) P Z := by
  simp only [reduced, ← Matrix.mul_assoc]
  rfl

/-! ## Shortening -/

omit [Fintype E] [DecidableEq E] in
theorem RowInvariant.blockInvariant (hy : RowInvariant y) : BlockInvariant fun (_ : Matrix E ι F) A => y A :=
  fun _ A _ S hS => hy S A hS

theorem shortened_eq (hy : RowInvariant y) (reduces : RowReduces S P) (Z : Matrix (E ⊕ ρ) ι F) :
    shortened y P Z = y (S * Z).toRows₂ :=
  reduced_eq hy.blockInvariant reduces Z

theorem abs_shortened_le (bound : ∀ Y, |y Y| ≤ 1) (P : Matrix (E ⊕ ρ) E F) (Z : Matrix (E ⊕ ρ) ι F) :
    |shortened y P Z| ≤ 1 :=
  reduced_cases (|·| ≤ 1) (by simp) (fun _ A => bound A) P Z

theorem shortened_unit_mul (hy : RowInvariant y) (hS : IsUnit S) (P : Matrix (E ⊕ ρ) E F) (Z : Matrix (E ⊕ ρ) ι F) :
    shortened y (S * P) (S * Z) = shortened y P Z :=
  reduced_unit_mul hy.blockInvariant hS P Z

theorem shortened_mul {κ : Type} [Fintype κ] (y : Matrix ρ ι F → ℝ) (P : Matrix (E ⊕ ρ) E F) (Z : Matrix (E ⊕ ρ) κ F)
    (R : Matrix κ ι F) : shortened y P (Z * R) = shortened (fun A => y (A * R)) P Z :=
  reduced_mul _ P Z R

/-- When the first rows of `P` form an identity matrix, shortening is one step of elimination. -/
theorem shortened_fromRows_one (hy : RowInvariant y) (D : Matrix ρ E F) (B : Matrix E ι F) (A : Matrix ρ ι F) :
    shortened y (fromRows 1 D) (fromRows B A) = y (A - D * B) := by
  have reduces : RowReduces (fromBlocks 1 0 (-D) 1) (fromRows 1 D) := ⟨by simp, by simp [fromBlocks_mul_fromRows]⟩
  simp [shortened_eq hy reduces, fromBlocks_mul_fromRows, neg_add_eq_sub]

/-- The words that are kept vanish on `P`, so the columns of `P` may be added to the others. -/
theorem shortened_add_mul (y : Matrix ρ ι F → ℝ) (P : Matrix (E ⊕ ρ) E F) (Z : Matrix (E ⊕ ρ) ι F) (R : Matrix E ι F) :
    shortened y P (Z + P * R) = shortened y P Z := by
  unfold shortened reduced
  split
  · next some =>
    refine congrArg y ?_
    rw [Matrix.mul_add, ← Matrix.mul_assoc, some.choose_spec.2, fromRows_mul]
    ext i j
    simp
  · rfl

/-! ## Uniform matrices -/

variable [Fintype F]

omit [DecidableEq E] [DecidableEq ρ] in
theorem pr_dependent_le : ℙ[P : Matrix (E ⊕ ρ) E F, P.rank ≠ card E] ≤ 1 / (card F : ℝ) ^ card ρ := by
  refine pr_rank_ne_card_width_le.trans_eq ?_
  rw [Fintype.card_sum, pow_add]
  field_simp

variable [Fintype ι]

/-- For independent columns `P` and uniform `Z`, the pair `(B, A)` is uniform. -/
theorem mean_comp_reduced (hΘ : BlockInvariant Θ) (full : P.rank = card E) (φ : ℝ → ℝ) :
    𝔼 Z : Matrix (E ⊕ ρ) ι F, φ (reduced Θ P Z) = 𝔼 B : Matrix E ι F, 𝔼 A : Matrix ρ ι F, φ (Θ B A) := by
  obtain ⟨S, reduces⟩ := exists_rowReduces_iff.2 full
  simp only [reduced_eq hΘ reduces]
  rw [mean_unit_mul reduces.1 fun Z => φ (Θ Z.toRows₁ Z.toRows₂), mean_fromRows]
  simp only [toRows₁_fromRows, toRows₂_fromRows]

theorem mean_comp_shortened (hy : RowInvariant y) (full : P.rank = card E) (φ : ℝ → ℝ) :
    𝔼 Z : Matrix (E ⊕ ρ) ι F, φ (shortened y P Z) = 𝔼 Y, φ (y Y) :=
  (mean_comp_reduced hy.blockInvariant full φ).trans (Law.ex_const _ _)

end SearchToDecision
