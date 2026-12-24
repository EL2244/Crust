import QuantumIdealCipher.Definitions.TestCircuits
import Shared.Complexity.Math.F2

/-! # Sums of words

The form that chooses a single register, and the first rules for `combine`. -/

noncomputable section
namespace QuantumIdealCipher
export Complexity (F2.eq_zero_or_one add_add_cancel_left add_add_cancel_right)
variable {W V V' : Type} [AddCommGroup V] [Module F2 V] [AddCommGroup V'] [Module F2 V']

theorem xor_eq_zero {u v : V} : u + v = 0 ↔ u = v := by rw [← ZModModule.sub_eq_add, sub_eq_zero]

/-- The form that chooses one register. -/
def Form.reg [DecidableEq W] (i : W) : Form W := Pi.single i 1

theorem Form.reg_apply [DecidableEq W] (i j : W) : Form.reg i j = if j = i then 1 else 0 := Pi.single_apply ..

variable [Fintype W] (x : W → V)

theorem combine_eq_sum (a : Form W) : combine x a = ∑ i, a i • x i := rfl

@[simp] theorem combine_reg [DecidableEq W] (i : W) : combine x (.reg i) = x i := by simp [combine, Form.reg]

theorem map_combine (f : V →ₗ[F2] V') (a : Form W) : f (combine x a) = combine (fun i => f (x i)) a := by
  simp [combine_eq_sum]

theorem combine_mem {K : Submodule F2 V} (h : ∀ i, x i ∈ K) (a : Form W) : combine x a ∈ K :=
  K.sum_smul_mem a fun i _ => h i

end QuantumIdealCipher
