import DualDistance.Background.InformationSets
import Shared.LinearAlgebra.Rank

/-!
# The syndrome form

A word `y` defines the bilinear form `S_y(β, β') = ∑ yₑ βₑ β'ₑ` on two spaces of multipliers. The syndrome matrix is the
matrix of this form, so the two have the same rank.
-/

noncomputable section
namespace DualDistance
open Complexity Finset Matrix
variable {E F ι κ : Type} [Field F]

/-- Each coordinate of the vectors `uₑ` is a function on the equations, or *multiplier*. This is their span. -/
def multipliers [Fintype ι] (u : E → ι → F) : LinearCode F E := LinearMap.range (of u).mulVecLin

theorem multipliers_eq_span [Fintype ι] (u : E → ι → F) :
    multipliers u = Submodule.span F (Set.range fun i e => u e i) :=
  range_mulVecLin (of u)

variable [Fintype E]

/-- Every space of multipliers comes from vectors with one coordinate for each equation. -/
theorem exists_multipliers_eq (B : LinearCode F E) : ∃ u : E → E → F, multipliers u = B := by
  classical
  obtain ⟨π, hπ⟩ := B.subtype.exists_leftInverse_of_injective B.ker_subtype
  have apply (x : E → F) : LinearMap.toMatrix' (B.subtype ∘ₗ π) *ᵥ x = π x := LinearMap.toMatrix'_mulVec _ x
  refine ⟨LinearMap.toMatrix' (B.subtype ∘ₗ π), le_antisymm ?_ fun β hβ => ⟨β, (apply β).trans ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact (congrArg (· ∈ B) (apply x)).mpr (π x).2
  · exact congrArg Subtype.val (LinearMap.congr_fun hπ ⟨β, hβ⟩)

variable (F) in
/-- The bilinear form `S_y`. -/
def syndromeForm (y : E → F2) : LinearMap.BilinForm F (E → F) :=
  ∑ e with y e = 1, LinearMap.BilinForm.linMulLin (.proj e) (.proj e)

theorem syndromeForm_apply (y : E → F2) (β β' : E → F) : syndromeForm F y β β' = ∑ e with y e = 1, β e * β' e := by
  simp [syndromeForm]

theorem syndromeForm_comm (y : E → F2) (β β' : E → F) : syndromeForm F y β β' = syndromeForm F y β' β := by
  simp only [syndromeForm_apply, mul_comm]

/-- The kernel of `S_y` on `B × B'`. -/
def syndromeKernel (B B' : LinearCode F E) (y : E → F2) : LinearCode F E := B ⊓ (syndromeForm F y).flip.orthogonal B'

/-- The rank of `S_y` on `B × B'`. -/
def syndromeRank (B B' : LinearCode F E) (y : E → F2) : ℕ := B.dim - (syndromeKernel B B' y).dim

variable {B B' : LinearCode F E} {y : E → F2}

theorem mem_syndromeKernel {β : E → F} : β ∈ syndromeKernel B B' y ↔ β ∈ B ∧ ∀ β' ∈ B', syndromeForm F y β β' = 0 :=
  Iff.rfl

theorem syndromeKernel_le : syndromeKernel B B' y ≤ B := inf_le_left

theorem syndromeRank_add_dim_kernel (B B' : LinearCode F E) (y : E → F2) :
    syndromeRank B B' y + (syndromeKernel B B' y).dim = B.dim :=
  Nat.sub_add_cancel (Submodule.finrank_mono syndromeKernel_le)

/-! ## The syndrome matrix -/

theorem syndrome_apply (u : E → ι → F) (v : E → κ → F) (y : E → F2) (i : ι) (j : κ) :
    syndrome u v y i j = ∑ e with y e = 1, u e i * v e j := by
  simp [syndrome, Matrix.sum_apply, vecMulVec_apply]

variable [Fintype ι] [Fintype κ]

theorem vecMul_syndrome_dotProduct (u : E → ι → F) (v : E → κ → F) (y : E → F2) (a : ι → F) (b : κ → F) :
    a ᵥ* syndrome u v y ⬝ᵥ b = syndromeForm F y (of u *ᵥ a) (of v *ᵥ b) := by
  simp only [syndromeForm_apply, dotProduct, vecMul, mulVec, syndrome_apply, of_apply, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_comm.trans (sum_congr rfl fun e _ => sum_congr rfl fun i _ => ?_)
  ring

/-- The rank of the syndrome matrix is the rank of the form. -/
theorem rank_syndrome (u : E → ι → F) (v : E → κ → F) (y : E → F2) :
    (syndrome u v y).rank = syndromeRank (multipliers u) (multipliers v) y := by
  have kernel : LinearMap.ker (syndrome u v y)ᵀ.mulVecLin =
      (syndromeKernel (multipliers u) (multipliers v) y).comap (of u).mulVecLin := by
    ext a
    simp only [LinearMap.mem_ker, Submodule.mem_comap, mem_syndromeKernel, multipliers, LinearMap.mem_range,
      mulVecLin_apply, mulVec_transpose, exists_apply_eq_apply, true_and, forall_exists_index, forall_apply_eq_imp_iff,
      ← vecMul_syndrome_dotProduct, dotProduct_eq_zero_iff]
  have ofMatrix := (syndrome u v y)ᵀ.rank_add_finrank_ker
  rw [rank_transpose, kernel, Submodule.finrank_comap, ← multipliers, inf_of_le_right syndromeKernel_le] at ofMatrix
  have ofVectors : (multipliers u).dim + _ = _ := (of u).rank_add_finrank_ker
  have ofForm := syndromeRank_add_dim_kernel (multipliers u) (multipliers v) y
  simp only [LinearCode.dim] at ofVectors ofForm
  omega

/-- Restricting the form to smaller spaces does not raise its rank. -/
theorem syndromeRank_mono {C C' : LinearCode F E} (h : C ≤ B) (h' : C' ≤ B') (y : E → F2) :
    syndromeRank C C' y ≤ syndromeRank B B' y := by
  have meet := Submodule.finrank_mono (show C ⊓ syndromeKernel B B' y ≤ syndromeKernel C C' y from
    fun _ hβ => ⟨hβ.1, fun β' hβ' => hβ.2.2 β' (h' hβ')⟩)
  have join := Submodule.finrank_mono (sup_le h (syndromeKernel_le (B' := B') (y := y)))
  have := Submodule.finrank_sup_add_finrank_inf_eq C (syndromeKernel B B' y)
  simp only [syndromeRank, LinearCode.dim]
  omega

end DualDistance
