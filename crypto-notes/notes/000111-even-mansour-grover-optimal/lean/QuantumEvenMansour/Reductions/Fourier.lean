import Shared.Probability.Fourier.Binary
import QuantumEvenMansour.Definitions
import QuantumEvenMansour.Reductions.Contractions

/-! # In the Fourier basis, adding an answer to the response register is a change of sign -/

noncomputable section
namespace QuantumEvenMansour.Reduction
open Matrix Finset Shared.Quantum
variable {n : ℕ} {ι : Type}

/-- The sign (−1)^(s·y). -/
def walsh (s y : Block n) : ℝ := bitSign (s ⬝ᵥ y)

theorem abs_walsh_le (s y : Block n) : |walsh s y| ≤ 1 := (abs_bitSign _).le

theorem walsh_comm (s y : Block n) : walsh s y = walsh y s := by rw [walsh, dotProduct_comm, walsh]

/-- The Walsh–Hadamard transform. -/
def walshMatrix (n : ℕ) : Op (Block n) := of fun s y => ((walsh s y / √(2 ^ n) : ℝ) : ℂ)

theorem walshMatrix_conj (a : Block n) :
    walshMatrix n * diagonal (fun s => (walsh s a : ℂ)) * walshMatrix n = basisMap (Equiv.addRight a) := by
  ext y z
  have term (s : Block n) : walsh y s / √(2 ^ n) * walsh s a * (walsh s z / √(2 ^ n)) =
      bitSign ((y - (z + a)) ⬝ᵥ s) / (√(2 ^ n) * √(2 ^ n)) := by
    rw [walsh_comm s a, walsh_comm s z, sub_dotProduct, add_dotProduct, bitSign_sub, bitSign_add]
    simp only [walsh]
    ring
  have total : ∑ s, walsh y s / √(2 ^ n) * walsh s a * (walsh s z / √(2 ^ n)) = if y = z + a then 1 else 0 := by
    rw [sum_congr rfl fun s _ => term s, ← sum_div, Cube.sum_bitSign_dotProduct, Real.mul_self_sqrt (by positivity)]
    by_cases h : y = z + a <;> simp [sub_eq_zero, h]
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, walshMatrix, of_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum, total, basisMap_apply]
  by_cases h : y = z + a <;> simp [h]

theorem isUnitary_walshMatrix : IsUnitary (walshMatrix n) := by
  have symmetric : (walshMatrix n)ᴴ = walshMatrix n := by
    ext s y
    simp only [conjTranspose_apply, walshMatrix, of_apply, walsh_comm s y]
    exact Complex.conj_ofReal _
  have noSign : diagonal (fun s : Block n => (walsh s 0 : ℂ)) = 1 := by simp [walsh]
  have := walshMatrix_conj (0 : Block n)
  rw [noSign, Equiv.addRight_zero, Equiv.Perm.coe_one, Matrix.mul_one, basisMap_id] at this
  show (walshMatrix n)ᴴ * walshMatrix n = 1
  rwa [symmetric]

/-- Adds `a i` to the response register when the other registers hold `i`. -/
def shift (a : ι → Block n) (v : Ket (ι × Block n)) : Ket (ι × Block n) := fun p => v (p.1, p.2 - a p.1)

/-- The Walsh–Hadamard transform of the response register. -/
def fourier (v : Ket (ι × Block n)) : Ket (ι × Block n) := fun p => (walshMatrix n *ᵥ fun y => v (p.1, y)) p.2

theorem contracts_fourier [Fintype ι] : Contracts (fourier : Ket (ι × Block n) → _) :=
  contracts_blocks fun _ : ι => contracts_unitary (isUnitary_walshMatrix (n := n))

theorem shift_eq_fourier (a : ι → Block n) (v : Ket (ι × Block n)) :
    shift a v = fourier fun p => walsh p.2 (a p.1) * fourier v p := by
  funext ⟨i, y⟩
  have := congrFun (congrArg (· *ᵥ fun y => v (i, y)) (walshMatrix_conj (a i))) y
  have signs (u : Ket (Block n)) : diagonal (fun s => (walsh s (a i) : ℂ)) *ᵥ u = fun s => walsh s (a i) * u s :=
    funext fun s => mulVec_diagonal _ _ _
  simp only [← mulVec_mulVec, signs, basisMap_equiv_mulVec] at this
  exact (this.trans (by simp [shift, sub_eq_add_neg])).symm

end QuantumEvenMansour.Reduction
