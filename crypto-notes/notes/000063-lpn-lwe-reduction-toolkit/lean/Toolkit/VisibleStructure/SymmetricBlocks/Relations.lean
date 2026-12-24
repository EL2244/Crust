import Toolkit.VisibleStructure.SymmetricBlocks.LinearSystem
/-!
# Relations among the equations

A relation among the equations is a pair of alternating matrices with `A₁ Z₁ + A₂ Z₂ = 0`. Over a field, suppose that the
rows of the pair span a space of dimension `j`, with the basis `V`. Then the pair is `Vᵀ Zᵢ' V` for an alternating pair of
side `j`, and a uniform `A` satisfies the relation with probability at most `ρ ^ (-n j)`.
-/
namespace Toolkit.SymmetricBlocks
noncomputable section
open Classical Law Matrix Factoring
open Fintype (card)
variable {K : Type} [Field K] {n d j k : ℕ}

/-- The pair of alternating matrices that holds a coefficient `z` for each equation. -/
def alternating (z : Equation d → K) (i : Bool) : Mat K d d := (upper z i)ᵀ - upper z i

theorem alternating_transpose (z : Equation d → K) (i : Bool) : (alternating z i)ᵀ = -alternating z i := by
  simp [alternating]

theorem ext_alternating {z z' : Equation d → K} (same : ∀ i, alternating z i = alternating z' i) : z = z' := by
  funext ⟨i, ⟨a, b⟩, (above : a < b)⟩
  simpa [alternating, upper, above, above.not_gt] using congrFun (congrFun (same i) b) a

theorem alternating_asymmetry (U : Bool → Mat K d d) (i : Bool) :
    alternating (asymmetry U) i = (U i)ᵀ - U i := by
  ext a b
  rcases lt_trichotomy a b with h | rfl | h
  · simp [alternating, upper, asymmetry, h, h.not_gt]
  · simp [alternating]
  · simp [alternating, upper, asymmetry, h, h.not_gt]

/-- The combination of the equations with the coefficients `z` is `A₁ Z₁ + A₂ Z₂`. -/
theorem system_mulVec (A : Blocks K n d) (z : Equation d → K) (x : Fin n) (y : Fin d) :
    (system A *ᵥ z) (x, y) = ((flipBlocks A)ᵀ * ofBlocks (alternating z)) x y := by
  have places (i : Bool) (f : Fin d → Fin d → K) :
      ∑ place : {place : Fin d × Fin d // place.1 < place.2}, f place.1.1 place.1.2 * z (i, place)
        = ∑ a, ∑ b, f a b * upper z i a b := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_subtype_add_sum_subtype fun place : Fin d × Fin d => place.1 < place.2]
    refine (add_zero _).symm.trans (congrArg₂ _ (Finset.sum_congr rfl fun place _ => ?_) (Finset.sum_eq_zero ?_).symm)
    · simp [upper, place.2]
    · exact fun place _ => by simp [upper, place.2]
  rw [mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (places i fun a b => (if y = a then A (i, x) b else 0) - if y = b then A (i, x) a else 0).trans ?_
  simp [flipBlocks, ofBlocks, block, alternating, sub_mul, mul_sub, Finset.sum_sub_distrib]

/-- The coefficients of the pair `Vᵀ Zᵢ V`. -/
def spread (V : Mat K j d) (z : Equation j → K) : Equation d → K := asymmetry fun i => Vᵀ * upper z i * V

theorem alternating_spread (V : Mat K j d) (z : Equation j → K) (i : Bool) :
    alternating (spread V z) i = Vᵀ * alternating z i * V := by
  rw [spread, alternating_asymmetry]
  simp only [alternating, transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

theorem spread_spread (V : Mat K j d) (N : Mat K k j) (z : Equation k → K) :
    spread V (spread N z) = spread (N * V) z :=
  ext_alternating fun i => by simp only [alternating_spread, transpose_mul, Matrix.mul_assoc]

/-- An alternating matrix of side below two is zero. -/
theorem spread_eq_zero (small : j < 2) (V : Mat K j d) (z : Equation j → K) : spread V z = 0 := by
  have zero (i : Bool) : upper z i = 0 := Matrix.ext fun a b => dite_eq_right (by omega)
  exact asymmetry_eq_zero.2 fun i => by simp [zero]

variable [Fintype K]

/-- A pair whose rows span a space of dimension `j` comes from a pair of side `j`, and is a relation for a uniform `A` with
probability at most `ρ ^ (-n j)`. -/
theorem exists_rank (n : ℕ) (z : Equation d → K) :
    ∃ j ≤ 2 * d, ∃ (V : Mat K j d) (N : Mat K d j), V * N = 1 ∧ spread V (spread N z) = z ∧
      (unif (Blocks K n d)).pr (system · *ᵥ z = 0) ≤ ((card K : ℝ) ^ (n * j))⁻¹ := by
  -- Factor the pair as `C V`, where `C` has a left inverse and `V` has a right inverse.
  obtain ⟨j, hj⟩ : ∃ j, (ofBlocks (alternating z)).rank = j := ⟨_, rfl⟩
  obtain ⟨C, V, factored, columnRank, rowRank⟩ := exists_rank_factorization hj
  have rank_le := hj ▸ (ofBlocks (alternating z)).rank_le_card_height
  have leftInvertible : LeftInvertible C := rank_eq_card_width_iff_exists_left_inverse.1 (by simpa using columnRank)
  obtain ⟨N, inverse⟩ := (rank_eq_card_height_iff_exists_right_inverse (A := V)).1 (by simpa using rowRank)
  have columns : ofBlocks (alternating z) * N = C := by rw [factored, Matrix.mul_assoc, inverse, Matrix.mul_one]
  refine ⟨j, by simpa using rank_le, V, N, inverse, ext_alternating fun i => ?_, ?_⟩
  · -- `N V` fixes the rows of `Zᵢ`, and so by antisymmetry its transpose fixes the columns.
    have fixes : alternating z i * (N * V) = alternating z i := by
      rw [← block_ofBlocks (alternating z) i, ← block_mul, ← Matrix.mul_assoc, columns, ← factored]
    have fixes' := congrArg transpose fixes
    rw [transpose_mul, alternating_transpose, Matrix.mul_neg, neg_inj] at fixes'
    rw [spread_spread, alternating_spread, fixes', fixes]
  · let sideBySide : Blocks K n d ≃ Matrix (Fin n) (Bool × Fin d) K :=
      ⟨fun A => (flipBlocks A)ᵀ, fun A => flipBlocks Aᵀ, fun _ => rfl, fun _ => rfl⟩
    have vanishes := leftInvertible.pr_mul (m := Fin n) 0
    rw [Fintype.card_fin, Fintype.card_fin, ← pr_unif_equiv sideBySide] at vanishes
    refine (pr_mono _ fun A relation => ?_).trans vanishes.le
    have zero : (flipBlocks A)ᵀ * ofBlocks (alternating z) = 0 :=
      Matrix.ext fun x y => (system_mulVec A z x y).symm.trans (congrFun relation (x, y))
    show (flipBlocks A)ᵀ * C = 0
    rw [← columns, ← Matrix.mul_assoc, zero, Matrix.zero_mul]

end
end Toolkit.SymmetricBlocks
