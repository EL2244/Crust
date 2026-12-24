import LatticeGap.Gaussian.Forms
import LatticeGap.Definitions.Lattices
/-! # From a basis to its Gram matrix -/
noncomputable section
namespace LatticeGap
open Matrix Real

variable {n N : ℕ} (B : Fin n → Space N)

/-- The lattice vector with the coordinates `z`. -/
def latticePoint (z : Fin n → ℤ) : Space N := ∑ i, (z i : ℝ) • B i

variable {B} in
theorem mem_lattice {v : Space N} : v ∈ lattice B ↔ ∃ z, latticePoint B z = v := by
  simp only [lattice, Submodule.mem_span_range_iff_exists_fun, latticePoint, Int.cast_smul_eq_zsmul]

theorem latticePoint_mem (z : Fin n → ℤ) : latticePoint B z ∈ lattice B := mem_lattice.2 ⟨z, rfl⟩

theorem quad_gram (x : Fin n → ℝ) : quad (gram ℝ B) x = ‖∑ i, x i • B i‖ ^ 2 :=
  (star_dotProduct_gram_mulVec B x x).trans (real_inner_self_eq_norm_sq _)

theorem rho_eq_weight (s : ℝ) (x : Fin n → ℝ) : rho s (∑ i, x i • B i) = weight ((s ^ 2)⁻¹ • gram ℝ B) x := by
  rw [rho, weight, quad_smul_left, quad_gram, inv_mul_eq_div, mul_div_assoc]

variable {B}

theorem latticePoint_injective (hB : LinearIndependent ℝ B) : Function.Injective (latticePoint B) := fun _ _ h =>
  funext fun i => Int.cast_injective (Fintype.linearIndependent_iffₛ.1 hB _ _ h i)

theorem mass_one_lattice (hB : LinearIndependent ℝ B) : mass 1 (lattice B : Set (Space N)) = theta (gram ℝ B) := by
  rw [show (lattice B : Set (Space N)) = .range (latticePoint B) from Set.ext fun _ => mem_lattice, mass,
    tsum_range (rho 1) (latticePoint_injective hB)]
  exact tsum_congr fun z => (rho_eq_weight B 1 (ofInt z)).trans (by simp)

end LatticeGap
