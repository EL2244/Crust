import QuantumIdealCipher.TestCircuits.Operators

/-! # A uniformity test averages

The definition of a uniformity test asks whether some words are zero in the Hadamard basis. In the computational basis,
the projector on this outcome averages over all the values of those words. -/

noncomputable section
namespace QuantumIdealCipher
open Finset Matrix Shared.Quantum
open scoped BigOperators
variable {n : ℕ} {W ι : Type} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]

theorem fourier_mulVec_fourier (ψ : Ket (W → Word n)) : fourier n *ᵥ fourier n *ᵥ ψ = ψ := by
  rw [mulVec_mulVec, fourier_mul_self, one_mulVec]

/-- In the Hadamard basis, a shift is a sign. -/
theorem sum_fourier_shift (ψ : Ket (W → Word n)) (χ d : W → Word n) :
    ∑ x, fourier n χ x * ψ (fun i => x i + d i) = phase (∑ i, χ i ⬝ᵥ d i) * (fourier n *ᵥ ψ) χ := by
  rw [mulVec, dotProduct, mul_sum, ← Equiv.sum_comp (Equiv.addRight d)]
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight, Pi.add_apply x d, add_add_cancel_right, fourier_apply, dotProduct_add, sum_add_distrib,
    phase.map_add_eq_mul]
  ring

/-- The mean of a character is zero unless it is trivial. -/
theorem expect_character (χ : ι → Word n) :
    𝔼 g : ι → Word n, phase (∑ l, χ l ⬝ᵥ g l) = if ∀ l, χ l = 0 then 1 else 0 := by
  split_ifs with trivial
  · simp [trivial]
  obtain ⟨l, j, nonzero⟩ : ∃ l j, χ l j ≠ 0 := by simpa [funext_iff] using trivial
  let pairing : (ι → Word n) →+ F2 := .mk' (fun g => ∑ l, χ l ⬝ᵥ g l) (by simp [sum_add_distrib])
  have odd : pairing (Pi.single l (Pi.single j 1)) = 1 := by
    refine (Fintype.sum_eq_single l fun l' ne => by simp [ne]).trans ?_
    simpa using Complexity.F2.eq_one_of_ne_zero nonzero
  refine (AddChar.expect_eq_zero_iff_ne_zero (ψ := phase.compAddMonoidHom pairing)).2 ?_
  exact AddChar.ne_zero_iff.2 ⟨Pi.single l (Pi.single j 1), by norm_num [odd]⟩

/-- Projecting on "the words `w` are zero in the Hadamard basis" averages over all their values. -/
theorem fourier_project (w : ι → W) (ψ : Ket (W → Word n)) :
    (fourier n *ᵥ fun χ => if ∀ l, χ (w l) = 0 then (fourier n *ᵥ ψ) χ else 0) = fun x =>
      𝔼 g : ι → Word n, ψ fun i => x i + ∑ l, if w l = i then g l else 0 := by
  refine Eq.trans (congrArg _ (funext fun χ => Eq.symm ?_)) (fourier_mulVec_fourier _)
  have pairing (g : ι → Word n) : ∑ i, χ i ⬝ᵥ (∑ l, if w l = i then g l else 0) = ∑ l, χ (w l) ⬝ᵥ g l := by
    simp only [dotProduct_sum]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => (Fintype.sum_eq_single (w l) fun i ne => by simp [ne.symm]).trans (by simp)
  rw [mulVec, dotProduct]
  simp only [mul_expect, ← expect_sum_comm]
  simp only [sum_fourier_shift ψ χ, pairing, ← expect_mul, expect_character fun l => χ (w l), boole_mul]

end QuantumIdealCipher
