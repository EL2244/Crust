import TriangleKeys.Protocol.Withstanding
import TriangleKeys.Triangles.Costs

/-!
# One set of masks for all blocks (Sections 3.3 and 9.2)

Divide each class into `k = n ^ (1 - σ)` blocks of `s = n ^ σ` vertices. The protocol of this layout is Construction 2.1.
The reduction runs Eve `k ^ 3` times, and its cross terms cost only `k ^ 2` products of side `s`.
-/

noncomputable section
namespace TriangleKeys
set_option synthInstance.maxSize 2048

variable {σ : ℚ} (pos : 0 < σ) (le : σ ≤ 1) {m : Model} {sizes : Sizes} {β γ τ : ℝ}

abbrev squareBlocks : BlockSizes := ⟨fun _ => σ, fun _ => pos, fun _ => le⟩

/-! ## The protocol of this layout is Construction 2.1 -/

/-- The three tables of an instance are the matrices `X`, `Y` and `Z`. -/
def threeMatrices (n : ℕ) (T : ∀ f, ((squareBlocks pos le).layout n).Table f) :
    Matrices ((squareBlocks pos le).positionBits n 0) :=
  (.of (asMatrix (T 0) 0 1), .of (asMatrix (T 1) 1 2), .of (asMatrix (T 2) 2 0))

theorem threeMatrices_bijective (n : ℕ) : (threeMatrices pos le n).Bijective :=
  Function.bijective_iff_has_inverse.2 ⟨fun M f x => ![M.1, M.2.1, M.2.2] f (x ⟨f, by simp⟩) (x ⟨f + 1, by simp⟩),
    fun T => funext₂ fun | 0, x | 1, x | 2, x => asMatrix_apply (T _) _ _ rfl x, fun _ => rfl⟩

/-- We read the tables as matrices, and pass from the size `n` of the graph to their side `s`. -/
theorem Withstands.of_squareBlocks {q β' : ℝ} [Dimensions (squareBlocks pos le).layout q (σ * β)]
    (h : Withstands m sizes (fun n => ((squareBlocks pos le).layout n).protocol) β') (two : 2 ≤ β) (lt : σ * β < β') :
    Withstands m sizes triangleProtocol β := by
  have pos' : (0 : ℝ) < σ := by exact_mod_cast pos
  have := mul_le_mul_of_nonneg_left two pos'.le
  obtain ⟨w, above, below⟩ := exists_between lt
  have isLocal : Local 0 (threeMatrices pos le) :=
    .of_write (f := fun _ T => (asMatrix (T 0) 0 1, asMatrix (T 1) 1 2, asMatrix (T 2) 2 0)) (by locality) fun _ _ => rfl
  have matrices := Withstands.of_equiv (Tables' := fun n => Matrices ((squareBlocks pos le).positionBits n 0))
    (sum' := fun _ M i => (M.1 * M.2.1 * M.2.2) i i) h (fun n => .ofBijective _ (threeMatrices_bijective pos le n)) isLocal
    (fun _ T i => ((squareBlocks pos le).sum_eq T i).symm) below
  have resized : Withstands m sizes (fun n : ℕ => triangleProtocol ⌈(n : ℝ) ^ (σ : ℝ)⌉₊) w := matrices
  exact resized.of_resized (P := triangleProtocol) pos le above

/-! ## The cost of the reduction -/

/-- A product for the cross terms has two sides `s` and one side `k ^ 2 * s`, so it can be cut into `k ^ 2` square products. -/
theorem squareBlocks_hasExponents (parties : ω' m < β) (runs : 3 * (1 - σ) + σ * β ≤ γ) (products : 2 * (1 - σ) + σ * ω m < γ) :
    HasExponents m (squareBlocks pos le).layout (3 * (1 - σ)) (σ * β) γ := by
  have pos' : (0 : ℝ) < σ := by exact_mod_cast pos
  have le' : σ ≤ (1 : ℝ) := by exact_mod_cast le
  have flat := Multiplies.flat pos' (mul_lt_mul_of_pos_left parties pos')
  obtain ⟨w, above, below⟩ := exists_between (lt_sub_iff_add_lt'.2 products)
  have square := Multiplies.square pos' above
  have wide : Multiplies m σ σ (2 - σ) γ := square.cut le_rfl le_rfl (by linarith) (by linarith)
  have tall : Multiplies m (2 - σ) σ σ γ := square.cut (by linarith) le_rfl le_rfl (by linarith)
  exact (squareBlocks pos le).hasExponents flat wide wide tall (by linarith) ⟨flat.sizes.2.1, flat.sizes.2.1⟩ runs

include pos le in
/-- **The calculation (3.2).** If `k ^ 3 * s ^ β` and `k ^ 2 * s ^ ω` are both less than triangles need, then an eavesdropper
of cost `s ^ β` cannot break Construction 2.1. -/
theorem withstands_of_blocks (hard : Needs m sizes τ (HasClique 3)) (parties : ω' m < β) (runs : 3 * (1 - σ) + σ * β < τ)
    (products : 2 * (1 - σ) + σ * ω m < τ) : Withstands m sizes triangleProtocol β := by
  have pos' : (0 : ℝ) < σ := by exact_mod_cast pos
  have two := (two_le_ω' m).trans parties.le
  have := mul_le_mul_of_nonneg_left two pos'.le
  have := mul_le_mul_of_nonneg_left (two_le_ω m) pos'.le
  obtain ⟨γ, above, below⟩ := exists_between (max_lt runs products)
  obtain ⟨runs', products'⟩ := max_lt_iff.1 above
  have layout := squareBlocks_hasExponents pos le parties runs'.le products'
  have := layout.dimensions
  have secure := layout.withstands_of_cliques (σ := γ - 3 * (1 - σ))
    triangle_isComplete (BlockSizes.room _) hard (max_lt (by linarith) (max_lt below runs)) (by linarith)
  exact secure.of_squareBlocks pos le two (by linarith)

end TriangleKeys
