import CircularFlows.Electrical.Networks
import CircularFlows.Trees.Bases
import Shared.LinearAlgebra.BlockDeterminant
import Shared.LinearAlgebra.CauchyBinet

/-! # The determinant of the Laplacian

It is a weighted count of the bases, and it responds to the conductance of an edge in proportion to the share of that edge. -/

noncomputable section

namespace CircularFlows
open Finset Matrix

variable {ι κ : Type} [Fintype κ] {b : ι → κ → ℤ} {c : ι → ℝ} {T : Finset ι}

/-- The bases among the vectors. For a graph, these are its spanning trees. -/
abbrev Bases (b : ι → κ → ℤ) := {T : Finset ι // IsBasis b T}

instance [Fintype ι] : Fintype (Bases b) := .ofFinite _

variable [DecidableEq κ]

theorem isBasis_iff_det_ne_zero (e : κ ≃ T) : IsBasis b T ↔ (of fun j => toReal (b (e j))).det ≠ 0 := by
  rw [isBasis_iff_card, and_iff_left (by simpa using (Fintype.card_congr e).symm), ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    ← linearIndependent_rows_iff_isUnit]
  exact (linearIndependent_equiv e (f := fun i : T => toReal (b i))).symm

variable [Fintype ι]

/-- **The matrix-tree theorem,** for general vectors, from the Cauchy-Binet formula. `Δ T` is the determinant of the basis `T`. -/
theorem exists_det_laplacian_eq (b : ι → κ → ℤ) :
    ∃ Δ : Bases b → ℝ, (∀ T, Δ T ≠ 0) ∧ ∀ c, (laplacian b c).det = ∑ T, Δ T ^ 2 * ∏ i ∈ T.1, c i := by
  classical
  have e (S : {S : Finset ι // #S = Fintype.card κ}) : κ ≃ S.1 := Fintype.equivOfCardEq (by simp [S.2])
  let M (S) : Matrix κ κ ℝ := of fun j => toReal (b (e S j))
  let set (T : Bases b) : {S : Finset ι // #S = Fintype.card κ} := ⟨T, (isBasis_iff_card.1 T.2).2⟩
  refine ⟨fun T => (M (set T)).det, fun T => (isBasis_iff_det_ne_zero (e (set T))).1 T.2, fun c => ?_⟩
  let A : Matrix κ ι ℝ := of fun k i => toReal (b i) k
  let B : Matrix ι κ ℝ := of fun i k => c i * toReal (b i) k
  have factor : laplacian b c = A * B := by
    ext j k
    simp [laplacian, Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply, A, B, mul_left_comm]
  have term (S) : (A.submatrix id fun j => e S j).det * (B.submatrix (fun j => e S j) id).det =
      (M S).det ^ 2 * ∏ i ∈ S.1, c i := by
    change (M S)ᵀ.det * (of fun j k => c (e S j) * M S j k).det = _
    rw [det_transpose, det_mul_column, (e S).prod_comp fun i => c i, prod_coe_sort]
    ring
  rw [factor, det_mul_eq_sum_subsets A B (fun S j => e S j) fun S => by ext i; simp [(e S).exists_congr_left]]
  simp only [term]
  refine (Fintype.sum_of_injective set (fun T T' h => Subtype.ext (congrArg (·.1) h)) _ _ (fun S hS => ?_) fun _ => rfl).symm
  have : (M S).det = 0 := by_contra fun h => hS ⟨⟨S, (isBasis_iff_det_ne_zero (e S)).2 h⟩, rfl⟩
  simp [this]

/-- If there is a basis, the Laplacian is positive definite. -/
theorem laplacian_posDef [Nonempty (Bases b)] (hc : ∀ i, 0 < c i) : (laplacian b c).PosDef := by
  obtain ⟨Δ, ne, det⟩ := exists_det_laplacian_eq b
  rw [(laplacian_posSemidef b fun i => (hc i).le).posDef_iff_det_ne_zero, det]
  exact (sum_pos (fun T _ => mul_pos (sq_pos_of_ne_zero (ne T)) (prod_pos fun i _ => hc i)) univ_nonempty).ne'

/-- The effect of multiplying one conductance by `q`. This takes the place of Jacobi's formula. -/
theorem det_laplacian_update [DecidableEq ι] (hL : (laplacian b c).PosDef) (i : ι) (q : ℝ) :
    (laplacian b (Function.update c i (q * c i))).det = (laplacian b c).det * (1 + (q - 1) * share b c i) := by
  have update (i') : Function.update c i (q * c i) i' = c i' + if i' = i then (q - 1) * c i else 0 := by
    by_cases h : i' = i <;> simp [h, sub_mul]
  have : laplacian b (Function.update c i (q * c i)) =
      laplacian b c + vecMulVec (toReal (b i)) (((q - 1) * c i) • toReal (b i)) := by
    simp [laplacian, update, add_smul, sum_add_distrib]
  rw [this, det_add_vecMulVec (R := ℝ) (A := laplacian b c) hL.isUnit_det, smul_dotProduct, smul_eq_mul, mul_assoc (q - 1)]
  rfl

end CircularFlows
