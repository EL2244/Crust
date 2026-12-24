import CircularFlows.Definitions
import Shared.LinearAlgebra.PositiveMatrices

/-! # Electrical networks

A network is a family of integer vectors `b i` with conductances `c i`. For a graph, `b e` is the boundary of the edge `e`, with
the coordinate of one grounded vertex left out. This file has the vocabulary and the linear algebra. -/

noncomputable section

namespace CircularFlows
open Finset Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] (b : ι → κ → ℤ) (c : ι → ℝ)

/-- The reduced Laplacian `L`. It takes the potentials of the vertices to their net outflows. -/
def laplacian : Matrix κ κ ℝ := ∑ i, c i • vecMulVec (toReal (b i)) (toReal (b i))

theorem laplacian_mulVec (φ : κ → ℝ) : laplacian b c *ᵥ φ = ∑ i, (c i * (toReal (b i) ⬝ᵥ φ)) • toReal (b i) := by
  simp [laplacian, sum_mulVec, smul_mulVec, vecMulVec_mulVec, smul_smul]

variable {c} in
theorem laplacian_posSemidef (hc : ∀ i, 0 ≤ c i) : (laplacian b c).PosSemidef :=
  posSemidef_sum _ fun i _ => (posSemidef_vecMulVec_self_star (toReal (b i))).smul (hc i)

variable [DecidableEq κ]

/-- The voltage across the edge `i`, when the net outflows are `z`. -/
def voltage (z : κ → ℝ) (i : ι) : ℝ := toReal (b i) ⬝ᵥ (laplacian b c)⁻¹ *ᵥ z

/-- The energy `Q(z)` of the electrical current with the net outflows `z`. -/
def energy (z : κ → ℝ) : ℝ := z ⬝ᵥ (laplacian b c)⁻¹ *ᵥ z

/-- The effective resistance between the ends of the edge `i`. -/
def resistance (i : ι) : ℝ := energy b c (toReal (b i))

/-- The share of an edge: how much of a unit current between its ends passes along the edge itself. -/
def share (i : ι) : ℝ := c i * resistance b c i

variable {b c}

/-! ## Currents and their energy -/

section Energy
variable (hL : (laplacian b c).PosDef)
include hL

/-- The electrical current has the net outflows that it should have. -/
theorem sum_current (z : κ → ℝ) : ∑ i, (c i * voltage b c z i) • toReal (b i) = z := by
  simp only [voltage]
  rw [← laplacian_mulVec, mulVec_mulVec, mul_nonsing_inv _ hL.isUnit_det, one_mulVec]

theorem energy_nonneg (z : κ → ℝ) : 0 ≤ energy b c z := by
  simpa [energy] using (posSemidef_iff_dotProduct_mulVec.1 hL.inv.posSemidef).2 z

theorem reciprocity (z u : κ → ℝ) : z ⬝ᵥ (laplacian b c)⁻¹ *ᵥ u = u ⬝ᵥ (laplacian b c)⁻¹ *ᵥ z := by
  have symm : ((laplacian b c)⁻¹)ᵀ = (laplacian b c)⁻¹ := hL.inv.1
  rw [← dotProduct_transpose_mulVec, symm]

/-- Along any line, the energy follows a parabola. -/
theorem energy_add_smul (z u : κ → ℝ) (t : ℝ) :
    energy b c (z + t • u) = energy b c z + 2 * t * (u ⬝ᵥ (laplacian b c)⁻¹ *ᵥ z) + t ^ 2 * energy b c u := by
  simp only [energy, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, reciprocity hL z u]
  ring

/-- Bounded energy means bounded outflows. -/
theorem abs_le_energy_add (z : κ → ℝ) (j : κ) : |z j| ≤ (energy b c z + laplacian b c j j) / 2 := by
  have parabola (t : ℝ) : 0 ≤ energy b c z + 2 * t * z j + t ^ 2 * laplacian b c j j := by
    have potential : (laplacian b c)⁻¹ *ᵥ laplacian b c *ᵥ Pi.single j 1 = Pi.single j 1 := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hL.isUnit_det, one_mulVec]
    have := energy_nonneg hL (z + t • laplacian b c *ᵥ Pi.single j 1)
    rw [energy_add_smul hL, reciprocity hL _ z, energy.eq_def b c (_ *ᵥ _), potential] at this
    simpa using this
  exact abs_le.2 ⟨by linarith [parabola 1], by linarith [parabola (-1)]⟩

/-- Among the outflows congruent to `y` modulo a lattice of integer vectors, one has the least energy. -/
theorem exists_least_energy (Λ : Submodule ℤ (κ → ℤ)) (y : κ → ℝ) :
    ∃ n ∈ Λ, ∀ n' ∈ Λ, energy b c (y + toReal n) ≤ energy b c (y + toReal n') := by
  let Q (n : κ → ℤ) := energy b c (y + toReal n)
  let B (j : κ) := (Q 0 + laplacian b c j j) / 2
  have finite : {n | Q n ≤ Q 0}.Finite := by
    refine (Set.Finite.pi' fun j => Set.finite_Icc ⌈-B j - y j⌉ ⌊B j - y j⌋).subset fun n (hn : Q n ≤ Q 0) j => ?_
    have : |y j + n j| ≤ (Q n + laplacian b c j j) / 2 := abs_le_energy_add hL (y + toReal n) j
    simp only [Set.mem_Icc, Int.ceil_le, Int.le_floor, B]
    constructor <;> linarith [(abs_le.1 this).1, (abs_le.1 this).2]
  obtain ⟨n, ⟨hn, mem⟩, least⟩ := Set.exists_min_image _ Q (finite.inter_of_left Λ) ⟨0, le_refl (Q 0), Λ.zero_mem⟩
  exact ⟨n, mem, fun n' mem' => (le_total (Q n') (Q 0)).elim (least n' ⟨·, mem'⟩) (le_trans hn)⟩

end Energy

end CircularFlows
