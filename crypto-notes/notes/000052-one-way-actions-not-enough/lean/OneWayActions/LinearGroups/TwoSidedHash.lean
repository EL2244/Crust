import OneWayActions.LinearGroups.Kernels
import OneWayActions.LinearGroups.Copies
import Shared.LinearAlgebra.BlockDeterminant

/-!
# The two-sided hash of an invertible matrix

Apply one linear hash `W₁` to the rows of `z`, and an independent one `W₂` to the columns of `z⁻¹`. Both hashes will
keep all but a small fraction of the dimensions. The classes are then the cosets `z K` of a small random subgroup `K`.
It consists of the `γ` for which the rows of `γ - 1` lie in the kernel of `W₁`, and its columns in the kernel of `W₂`.

For kernels in general position, `K` is a small general linear group. The hash is that of Section 8.1, with uniform
matrices in place of the paper's uniform subspaces, and transposed because groups act on the left here.
-/

noncomputable section
namespace OneWayActions.LinearGroups
open Matrix MatrixGroups
open Fintype (card)

variable {E : Type} [Field E] {m ρ : ℕ} (W : Matrix (Fin ρ) (Fin m) E × Matrix (Fin ρ) (Fin m) E)

/-- The hash of `z` under the key `W`. -/
def twoSided (z : GL (Fin m) E) : Matrix (Fin ρ) (Fin m) E × Matrix (Fin ρ) (Fin m) E := (W.1 * z.valᵀ, W.2 * z⁻¹.val)

/-- A hash value is again a key, and in this way the group acts on keys. So `K` is the stabilizer of the key. -/
theorem twoSided_mul (g z : GL (Fin m) E) : twoSided W (g * z) = twoSided (twoSided W z) g := by
  simp only [twoSided, _root_.mul_inv_rev, Units.val_mul, transpose_mul, Matrix.mul_assoc]

theorem twoSided_one : twoSided W 1 = W := by simp [twoSided]

theorem twoSided_eq_self {γ : GL (Fin m) E} : twoSided W γ = W ↔ W.1 * (γ.val - 1)ᵀ = 0 ∧ W.2 * (γ.val - 1) = 0 := by
  have inverse (g : GL (Fin m) E) (fixes : W.2 * g.val = W.2) : W.2 * g⁻¹.val = W.2 :=
    calc W.2 * g⁻¹.val = W.2 * g.val * g⁻¹.val := by rw [fixes]
      _ = W.2 := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  simp only [transpose_sub, transpose_one, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero]
  exact Prod.ext_iff.trans (and_congr_right' ⟨inverse γ⁻¹, inverse γ⟩)

/-- `K` contains every invertible `1 + c dᵀ` with `d` in the first kernel and `c` in the second. -/
theorem twoSided_of_rank_one {γ : GL (Fin m) E} {c d : Fin m → E} (form : γ.val = 1 + vecMulVec c d) (row : W.1 *ᵥ d = 0)
    (column : W.2 *ᵥ c = 0) : twoSided W γ = W := by
  simp [twoSided_eq_self, form, transpose_vecMulVec, mul_vecMulVec, row, column]

/-- `K` has matrices of every determinant. -/
def HasEveryDeterminant : Prop := ∀ t : E, t ≠ 0 → ∃ γ, twoSided W γ = W ∧ γ.val.det = t

/-- It does, unless the two kernels are orthogonal. -/
theorem hasEveryDeterminant_of_dotProduct_ne_zero {c d : Fin m → E} (row : W.1 *ᵥ d = 0) (column : W.2 *ᵥ c = 0)
    (ne : d ⬝ᵥ c ≠ 0) : HasEveryDeterminant W := fun t nonzero => by
  have det : (1 + vecMulVec c (((t - 1) / d ⬝ᵥ c) • d)).det = t := by
    rw [det_one_add_vecMulVec, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ ne, add_sub_cancel]
  exact ⟨.mkOfDetNeZero _ (det.trans_ne nonzero), twoSided_of_rank_one W rfl (by rw [mulVec_smul, row, smul_zero]) column, det⟩

/-- If `K` has every determinant, then `SLₘ` takes any class to any other. -/
theorem exists_special_transporter (every : HasEveryDeterminant W) (z z' : GL (Fin m) E) :
    ∃ g : SL(m, E), twoSided W (g * z) = twoSided W z' := by
  obtain ⟨γ, fixes, det⟩ := every _ (div_ne_zero z.det_ne_zero z'.det_ne_zero)
  obtain ⟨g, eq⟩ : ∃ g : SL(m, E), g.toGL = z' * γ * z⁻¹ :=
    ⟨⟨(z' * γ * z⁻¹).val, by simp [det, mul_div_cancel₀, GeneralLinearGroup.det_ne_zero]⟩, Units.ext rfl⟩
  exact ⟨g, by rw [eq, inv_mul_cancel_right, twoSided_mul, fixes]⟩

variable [Fintype E]

/-- The hash of any one matrix is uniform. -/
theorem law_twoSided (z : GL (Fin m) E) : (twoMatrices E ρ m).map (twoSided · z) = twoMatrices E ρ m := by
  rw [twoMatrices, unif_prod_unif]
  exact law_bijective <| Function.bijective_iff_has_inverse.2 ⟨(twoSided · z⁻¹),
    fun W => by simp only [← twoSided_mul, inv_mul_cancel, twoSided_one],
    fun W => by simp only [← twoSided_mul, mul_inv_cancel, twoSided_one]⟩

/-- **`K` is large.** It has many transvections along any one vector of the second kernel. -/
theorem le_card_stabilizer (lt : ρ < m) : card E ^ (m - ρ - 1) ≤ Nat.card {g : SL(m, E) // twoSided W g = W} := by
  obtain ⟨c, ne, column⟩ := W.2.exists_ne_zero_mulVec_eq_zero_of_card_lt (by simpa using lt)
  let conditions : Matrix (Option (Fin ρ)) (Fin m) E := of fun i => i.elim c W.1
  let D := LinearMap.ker conditions.mulVecLin
  have orthogonal (d : D) : d.1 ⬝ᵥ c = 0 := (dotProduct_comm _ _).trans (congrFun (LinearMap.mem_ker.1 d.2) none)
  have row (d : D) : W.1 *ᵥ d.1 = 0 := funext fun i => congrFun (LinearMap.mem_ker.1 d.2) (some i)
  let transvection (d : D) : {g : SL(m, E) // twoSided W g = W} :=
    ⟨⟨1 + vecMulVec c d.1, by simp [det_one_add_vecMulVec, orthogonal]⟩, twoSided_of_rank_one W rfl (row d) column⟩
  calc card E ^ (m - ρ - 1) ≤ Nat.card D := by
        have rank : conditions.rank ≤ ρ + 1 := by simpa using conditions.rank_le_card_height
        rw [Module.natCard_eq_pow_finrank (K := E), finrank_ker_mulVecLin, Nat.card_eq_fintype_card, Fintype.card_fin]
        exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
    _ ≤ _ := Nat.card_le_card_of_injective transvection fun d d' eq => by
        have same : vecMulVec c d.1 = vecMulVec c d'.1 := add_left_cancel (a := 1) (congrArg (·.1.1) eq)
        rw [← sub_eq_zero, ← vecMulVec_sub, vecMulVec_eq_zero, sub_eq_zero] at same
        exact Subtype.ext (same.resolve_left ne)

/-- **`K` almost always has every determinant,** because the two kernels are rarely orthogonal. -/
theorem pr_missing_determinant_le (lt : ρ < m) :
    ((twoMatrices E ρ m).pr fun W => ¬HasEveryDeterminant W) ≤ card E ^ ρ / card E ^ m := by
  rw [Law.pr_prod']
  refine Law.ex_le_const _ fun W₂ => ?_
  obtain ⟨c, ne, column⟩ := W₂.exists_ne_zero_mulVec_eq_zero_of_card_lt (by simpa using lt)
  refine ((Law.pr_mono _ fun W₁ missing => ?_).trans (pr_exists_vecMul_mem_le {c})).trans (by simp [div_eq_mul_inv])
  -- The vector `c` is orthogonal to the kernel of `W₁`, so it is a combination of the rows.
  obtain ⟨y, eq⟩ : ∃ y, W₁ᵀ *ᵥ y = c := (exists_mulVec_eq_iff _ _).2 fun d row => by
    by_contra dot
    exact missing (hasEveryDeterminant_of_dotProduct_ne_zero _ (by rwa [← vecMul_transpose]) column dot)
  exact ⟨y, fun zero => ne (by rw [← eq, zero, mulVec_zero]), (mulVec_transpose _ _).symm.trans eq⟩

/-- Two matrices that are not inverse to each other rarely have the hashes of a matrix and its inverse. For their product
would then look like the identity, when hashed first on one side and then on the other. -/
theorem pr_looks_inverse_le {Z Z' : Matrix (Fin m) (Fin m) E} (ne : Z' * Z ≠ 1) :
    ((twoMatrices E ρ m).pr fun W => ∃ z, twoSided W z = (W.1 * Zᵀ, W.2 * Z')) ≤ 1 / card E ^ ρ + 1 / card E ^ ρ := by
  have differ {r : ℕ} {X Y : Matrix (Fin r) (Fin m) E} (h : X ≠ Y) :
      ((unif (Matrix (Fin ρ) (Fin m) E)).pr fun W => W * Xᵀ = W * Yᵀ) ≤ 1 / card E ^ ρ := by
    simpa only [Fintype.card_fin] using pr_mul_eq_mul_le (α := Fin ρ) (transpose_injective.ne h)
  rw [Law.pr_prod]
  refine (Law.ex_le_add_pr _ ((Law.pr_nonneg _ _).trans (differ ne)) (fun _ => Law.pr_le_one _ _) fun W₁ still => ?_).trans
    (add_le_add le_rfl (differ ne))
  refine le_trans (Law.pr_mono _ fun W₂ ⟨z, eq⟩ => ?_) (differ still)
  obtain ⟨rows, columns⟩ : W₁ * z.valᵀ = W₁ * Zᵀ ∧ W₂ * z⁻¹.val = W₂ * Z' := Prod.ext_iff.1 eq
  calc W₂ * (W₁ * (Z' * Z)ᵀ)ᵀ = W₂ * Z' * (W₁ * Zᵀ)ᵀ := by simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = W₂ * (W₁ * (z⁻¹.val * z.val)ᵀ)ᵀ := by
      rw [← rows, ← columns]
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = _ := by rw [Units.inv_mul]

end OneWayActions.LinearGroups
