import TwoWeak.Examples.Signs
import TwoWeak.Statements.Adaptive
import Shared.Probability.Birthday

/-! # Security against classical queries is not enough (Section 3)

Adding a key keeps the state `∑ χ_c(x) |x⟩`, up to a sign. A uniform permutation takes it to an almost orthogonal state. -/

noncomputable section
namespace TwoWeak.Examples
open Equiv Finset Matrix Shared.Quantum
variable {n : ℕ} {c : Block n}

/-- The inner product of the state of the character `c` with its image under `π`. -/
def overlap (c : Block n) (π : Perm (Block n)) : ℝ := (unif (Block n)).ex fun x => χ c (π x) * χ c x

/-- One query in place, between two Hadamard transforms, takes `c` back to `c` with probability `overlap²`. -/
theorem exists_overlap_test (c : Block n) : ∃ output : Perm (Block n) → Law (Block n),
    HasQueryAlgorithm inPlaceOracle output 1 ∧ ∀ π, (output π).pr (· = c) = overlap c π ^ 2 := by
  have circuit := ((QueryImplements.oracle (inPlaceOracle (X := Block n))).const_mul isUnitary_hadamardTransform).mul_const
    isUnitary_hadamardTransform
  have unit (π) := (circuit.isIsometry (isUnitary_inPlaceOracle π)).isState_mulVec (isState_ket c)
  refine ⟨_, (circuit.converts _).hasQueryAlgorithm (isState_ket c) unit id, fun π => ?_⟩
  have amplitude : (hadamard n * inPlaceOracle π * hadamard n) c c = overlap c π := by
    rw [inPlaceOracle, mul_basisMap]
    simpa [Matrix.mul_apply, overlap] using sum_hadamard_mul_hadamard π 1 c c
  simp [outcomeProb_single, amplitude]

/-- The signs of two values of a uniform permutation have the correlation `-1/(N - 1)`, because all the signs add up to zero. -/
theorem correlation_χ (nonzero : c ≠ 0) (x y : Block n) :
    (2 ^ n - 1) * ((unif (Perm (Block n))).ex fun π => χ c (π x) * χ c (π y)) = (if x = y then 2 ^ n else 0) - 1 := by
  obtain rfl | ne := eq_or_ne x y
  · simp [χ_mul_self]
  let a (z : Block n) := (unif (Perm (Block n))).ex fun π => χ c (π x) * χ c (π z)
  have total : ∑ z, a z = 0 := by
    simp only [a, ← Law.ex_sum, ← mul_sum, Equiv.sum_comp _ (χ c), sum_χ nonzero, mul_zero, Law.ex_const]
  have symmetric (z) (hz : z ∈ univ.erase x) : a z = a y := by
    refine (ex_unif_comp (law_mul_right (swap y z)) _).symm.trans ?_
    simp [a, swap_apply_of_ne_of_ne ne (ne_of_mem_erase hz).symm]
  have diagonal : a x = 1 := by simp [a, χ_mul_self]
  rw [← add_sum_erase _ _ (mem_univ x), sum_congr rfl symmetric, sum_erase_eq_sub (mem_univ x), sum_const, card_univ,
    nsmul_eq_mul, card_block, diagonal] at total
  rw [ite_eq_right ne]
  linarith

/-- A uniform permutation passes the test with probability `1/(N - 1)`. -/
theorem ex_overlap_sq (nonzero : c ≠ 0) : (2 ^ n - 1) * ((unif (Perm (Block n))).ex fun π => overlap c π ^ 2) = 1 := by
  have square (π) : overlap c π ^ 2 = (∑ x, ∑ y, χ c (π x) * χ c (π y) * (χ c x * χ c y)) / (2 ^ n * 2 ^ n) := by
    rw [overlap, ex_unif, card_block, sq, div_mul_div_comm, sum_mul_sum]
    simp only [mul_mul_mul_comm]
  have row (x) : ∑ y, ((if x = y then 2 ^ n else 0) - 1) * (χ c x * χ c y) = 2 ^ n := by
    simp [sub_mul, sum_sub_distrib, ← mul_sum, sum_χ nonzero, χ_mul_self]
  simp only [square, Law.ex_div_const, Law.ex_sum, Law.ex_mul_const _ _ (χ c _ * χ c _), ← mul_div_assoc, mul_sum,
    ← mul_assoc (2 ^ n - 1 : ℝ), correlation_χ nonzero, row]
  simp

end Examples

open Examples in
/-- **Section 3.** One quantum query detects a cascade of one-time pads. -/
theorem classical_security_is_not_enough : ClassicalSecurityIsNotEnough := fun n pos => by
  refine ⟨fun x => (law_add_right x).trans (law_perm_apply x).symm, ?_⟩
  have nonzero : (1 : Block n) ≠ 0 := fun h => Bool.noConfusion (congrFun h ⟨0, pos⟩)
  obtain ⟨output, attack, returns⟩ := exists_overlap_test (1 : Block n)
  refine distinguishable_of_attack attack (· = 1) (fun π member => ?_) ?_
  · obtain ⟨k₁, k₂, rfl⟩ : ∃ k₁ k₂, (Equiv.addLeft k₁)⁻¹ * Equiv.addLeft k₂ = π := by
      obtain ⟨⟨_, _⟩, both, rfl⟩ := Law.mem_support_map.1 member
      obtain ⟨⟨k₁, rfl⟩, k₂, rfl⟩ := (Law.mem_support_prod.1 both).imp mem_support_law.1 mem_support_law.1
      exact ⟨k₁, k₂, rfl⟩
    have shifts (x : Block n) : ((Equiv.addLeft k₁)⁻¹ * Equiv.addLeft k₂) x = -k₁ + k₂ + x := (add_assoc _ _ _).symm
    simp only [returns, overlap, shifts, χ_add_right _ (-k₁ + k₂), mul_assoc, χ_mul_self, mul_one, Law.ex_const, sq]
  · simp only [returns]
    exact (eq_one_div_of_mul_eq_one_right (ex_overlap_sq nonzero)).le

end TwoWeak
