import LatticeGap.Smoothing.RankSum
import Shared.LinearAlgebra.RankBlocks
import Shared.Probability.Basic
/-!
# Averaging over the matrix

A tuple `(Y₁, Y₂)` of rank `r` modulo `q` satisfies `Y₂ = AᵀY₁` with probability at most `q ^ (-k r)`.
-/
noncomputable section
namespace LatticeGap
open Matrix

variable {n k q : ℕ} [Fact q.Prime]

/-- The total weight of the tuples `(Y₁, Y₂)` modulo `q` with `Y₂ = AᵀY₁`. If `f` is the Gaussian mass of a class of `L`
modulo `q`, this is the mass of `L ⊗ qΛ_A*`. -/
def dualSum (f : (Fin n → ZMod q) → ℝ) (A : Matrix (Fin k) (Fin k) (ZMod q)) : ℝ :=
  ∑ Y : Matrix (Fin k) (Fin n) (ZMod q), (∏ i, f (Y i)) * ∏ j, f ((Aᵀ * Y) j)

/-- The rows of `AᵀY` are independent and uniform in the span of the rows of `Y`. -/
theorem pr_transpose_mul_eq (Y : Matrix (Fin k) (Fin n) (ZMod q)) (X : Matrix (Fin k) (Fin k) (ZMod q)) :
    ((unif (Matrix (Fin k) (Fin k) (ZMod q))).pr fun A => Aᵀ * Y = Xᵀ * Y) = 1 / (q : ℝ) ^ (k * Y.rank) := by
  let rows : Matrix (Fin k) (Fin k) (ZMod q) →+ (Fin k → LinearMap.range Yᵀ.mulVecLin) :=
    .mk' (fun A j => ⟨Yᵀ *ᵥ Aᵀ j, Aᵀ j, rfl⟩) fun A B => funext fun j => Subtype.ext (mulVec_add Yᵀ (Aᵀ j) (Bᵀ j))
  have onto : Function.Surjective rows := fun Z => by
    choose a ha using fun j => (Z j).2
    exact ⟨(Matrix.of a)ᵀ, funext fun j => Subtype.ext (ha j)⟩
  have row (A : Matrix (Fin k) (Fin k) (ZMod q)) (j : Fin k) : (rows A j).val = (Aᵀ * Y) j := mulVec_transpose Y (Aᵀ j)
  calc _ = (law rows).mass (rows X) := Law.pr_congr (unif _) fun A =>
        ⟨fun h => funext fun j => Subtype.ext (by rw [row, row, h]),
          fun (h : rows A = rows X) => funext fun j => by rw [← row, ← row, h]⟩
    _ = _ := by
      rw [law_of_surjective rows onto, mass_unif', Nat.card_fun, Module.natCard_eq_pow_finrank (K := ZMod q),
        show Module.finrank (ZMod q) (LinearMap.range Yᵀ.mulVecLin) = Y.rank from Y.rank_transpose]
      simp [pow_mul']

theorem pr_transpose_mul_le (Y Z : Matrix (Fin k) (Fin n) (ZMod q)) :
    ((unif (Matrix (Fin k) (Fin k) (ZMod q))).pr fun A => Aᵀ * Y = Z) ≤ 1 / (q : ℝ) ^ (k * (fromRows Y Z).rank) := by
  by_cases solvable : ∃ X : Matrix (Fin k) (Fin k) (ZMod q), Xᵀ * Y = Z
  · obtain ⟨X, rfl⟩ := solvable
    rw [pr_transpose_mul_eq, rank_fromRows_eq_left_iff.2 ⟨Xᵀ, rfl⟩]
  · exact (Law.pr_mono _ (E' := fun _ => False) fun A h => solvable ⟨A, h⟩).trans (by rw [Law.pr_false]; positivity)

theorem ex_dualSum_le {f : (Fin n → ZMod q) → ℝ} (hf : ∀ y, 0 ≤ f y) :
    (unif (Matrix (Fin k) (Fin k) (ZMod q))).ex (dualSum f) ≤ rankSum k f := by
  let F (Y : Matrix (Fin k) (Fin n) (ZMod q)) : ℝ := ∏ i, f (Y i)
  have nonneg (Y) : 0 ≤ F Y := Finset.prod_nonneg fun _ _ => hf _
  have split : rankSum k f = ∑ Y, ∑ Z, F Y * F Z / (q : ℝ) ^ (k * (fromRows Y Z).rank) := by
    rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin k) (Fin k) (Fin n → ZMod q)).symm _ _ fun Y => ?_).symm
    exact congrArg₂ (· / ·) (Fintype.prod_sum_type fun a => f (fromRows Y.1 Y.2 a)).symm rfl
  refine ((Law.ex_sum _ _ fun Y A => F Y * F (Aᵀ * Y)).trans_le (Finset.sum_le_sum fun Y _ => ?_)).trans split.ge
  refine ((law fun A : Matrix (Fin k) (Fin k) (ZMod q) => Aᵀ * Y).ex_eq_sum_mass fun Z => F Y * F Z).trans_le
    (Finset.sum_le_sum fun Z _ => ?_)
  exact (mul_le_mul_of_nonneg_right (pr_transpose_mul_le Y Z) (mul_nonneg (nonneg Y) (nonneg Z))).trans_eq (by ring)

end LatticeGap
