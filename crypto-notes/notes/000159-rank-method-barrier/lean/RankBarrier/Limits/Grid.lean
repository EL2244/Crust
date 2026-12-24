import RankBarrier.Background.PolynomialMaps
import Shared.Algebra.MvPolynomial.Determinant
import Shared.Algebra.MvPolynomial.Multiplicity
import Shared.LinearAlgebra.RankNormalForm

/-!
# The rank at a random point of a grid (Lemma 8.3)

A minor of order `R` vanishes to order at least `R - r` wherever the rank is `r`. The Schwartz-Zippel lemma with
multiplicities bounds the average order of vanishing, and so the average loss of rank.
-/

namespace RankBarrier

open Matrix MvPolynomial
open scoped BigOperators

variable {F κ : Type} [Field F] {p q D : ℕ} {M : (κ → F) → Matrix (Fin p) (Fin q) F}

/-- A determinant vanishes to an order that is at least the corank. -/
theorem vanishesToOrder_det {R : ℕ} (A : Matrix (Fin R) (Fin R) (MvPolynomial κ F)) (ξ : κ → F) :
    VanishesToOrder A.det ξ (R - (A.map (eval ξ)).rank) := by
  classical
  -- After a change of bases, all columns outside a set `s` vanish at `ξ`.
  obtain ⟨s, -, card⟩ := Finset.exists_subset_card_eq (s := Finset.univ) (rank_le_card_width (A.map (eval ξ)))
  obtain ⟨P, Q, normal⟩ := rank_eq_rank_iff.1
    (show (A.map (eval ξ)).rank = (diagonal fun i => if i ∈ s then (1 : F) else 0).rank by simp [rank_diagonal, card])
  let B := P.val.map (C (σ := κ)) * A * Q.val.map (C (σ := κ))
  have entries (i j : Fin R) : VanishesToOrder (B i j) ξ (if j ∈ sᶜ then 1 else 0) := by
    split
    · have zero : (P.val * A.map (eval ξ) * Q.val) i j = 0 := by
        rw [← normal]
        by_cases e : i = j <;> simp [e, Finset.mem_compl.1 ‹_›]
      simpa [vanishesToOrder_one_iff, B, Matrix.mul_apply] using zero
    · exact vanishesToOrder_zero _ _
  have vanishes : VanishesToOrder B.det ξ (∑ j, if j ∈ sᶜ then 1 else 0) :=
    det_apply' B ▸ .sum fun π _ => .mul_left (.prod fun j _ => entries _ j) _
  have det : B.det = C (P * Q).val.det * A.det := by simp [B, RingHom.map_det, mul_right_comm]
  obtain ⟨c, hc⟩ := (isUnits_det_units (P * Q)).exists_left_inv
  have := vanishes.mul_left (C c)
  rwa [det, ← mul_assoc, ← map_mul, hc, map_one, one_mul, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_compl, card, Fintype.card_fin] at this

/-- A minor that is nonzero at `ξ₀` records, by its order of vanishing, how much of the rank at `ξ₀` is lost elsewhere. -/
theorem IsPolyMap.exists_minor (hM : IsPolyMap D M) (ξ₀ : κ → F) :
    ∃ Γ : MvPolynomial κ F, eval ξ₀ Γ ≠ 0 ∧ totalDegree Γ ≤ (M ξ₀).rank * D ∧
      ∀ ξ, VanishesToOrder Γ ξ ((M ξ₀).rank - (M ξ).rank) := by
  choose A degree value using fun i j => hM.hasDegreeLE (entryLinearMap F F i j)
  obtain ⟨r, c, minor⟩ := le_rank_iff_exists_minor.1 (le_refl (M ξ₀).rank)
  have value (ξ : κ → F) : ((of A).submatrix r c).map (eval ξ) = (M ξ).submatrix r c :=
    Matrix.ext fun _ _ => (value _ _ ξ).symm
  refine ⟨((of A).submatrix r c).det, by rwa [MvPolynomial.eval_det, value], ?_,
    fun ξ => (vanishesToOrder_det _ ξ).mono ?_⟩
  · simpa using totalDegree_det_le (A := (of A).submatrix r c) fun _ _ => degree _ _
  · exact Nat.sub_le_sub_left (value ξ ▸ rank_submatrix_le _ _ _) _

variable [Fintype κ] {A : Finset F}

/-- **Lemma 8.3.** On a grid with side `A`, a matrix of degree `D` has on average `1 - D/|A|` of its maximal rank. -/
theorem IsPolyMap.le_average_rank [DecidableEq κ] (hM : IsPolyMap D M) (hA : A.Nonempty) (ξ₀ : κ → F) :
    (1 - D / A.card : ℝ) * (M ξ₀).rank ≤ 𝔼 ξ ∈ Fintype.piFinset fun _ => A, ((M ξ).rank : ℝ) := by
  classical
  obtain ⟨Γ, ne, degree, order⟩ := hM.exists_minor ξ₀
  have pos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have count := (sum_order_mul_card_le (p := Γ) (fun h => ne (by simp [h])) A _ fun ξ _ => order ξ).trans
    (Nat.mul_le_mul_right _ degree)
  have loss : ∑ ξ ∈ Fintype.piFinset fun _ => A, ((M ξ₀).rank - (M ξ).rank : ℝ) ≤
      (M ξ₀).rank * D * A.card ^ Fintype.card κ / A.card :=
    calc _ ≤ ∑ ξ ∈ Fintype.piFinset fun _ => A, (((M ξ₀).rank - (M ξ).rank : ℕ) : ℝ) :=
          Finset.sum_le_sum fun ξ _ => sub_le_iff_le_add.2 (by exact_mod_cast le_tsub_add)
      _ ≤ _ := (le_div_iff₀ pos).2 (by exact_mod_cast count)
  simp only [Finset.expect_eq_sum_div_card, Finset.sum_sub_distrib, Finset.sum_const, Fintype.card_piFinset,
    Finset.prod_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_pow] at loss ⊢
  rw [le_div_iff₀ (pow_pos pos _)]
  linear_combination loss

/-- So some point of the grid has that much. Here the side of the grid is a finite subfield. -/
theorem IsPolyMap.exists_subfield_point (hM : IsPolyMap D M) {L : Type} [Field L] [Fintype L] (φ : L →+* F) (ξ₀ : κ → F) :
    ∃ ξ : κ → L, (1 - D / Fintype.card L : ℝ) * (M ξ₀).rank ≤ (M (φ ∘ ξ)).rank := by
  classical
  have nonempty := Finset.univ_nonempty.image φ
  obtain ⟨η, hη, large⟩ :=
    Finset.exists_le_of_le_expect (Fintype.piFinset_nonempty.2 fun _ => nonempty) (hM.le_average_rank nonempty ξ₀)
  choose ξ _ e using fun i => Finset.mem_image.1 (Fintype.mem_piFinset.1 hη i)
  obtain rfl : φ ∘ ξ = η := _root_.funext e
  exact ⟨ξ, by rwa [Finset.card_image_of_injective _ φ.injective] at large⟩

end RankBarrier
