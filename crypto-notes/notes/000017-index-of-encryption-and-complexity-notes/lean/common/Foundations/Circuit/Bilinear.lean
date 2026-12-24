import Mathlib
import Foundations.Bits.Field
import Foundations.Bits.Linear
import Foundations.Circuit.Boolean

/-! Circuits computing bilinear maps and multiplication in a field of characteristic two. -/

noncomputable section

namespace Pke

theorem hasCirc_bilinear {α β γ : Type} [AddCommGroup α] [Module F2 α] [Bits α] [LinearBits α] [AddCommGroup β]
    [Module F2 β] [Bits β] [LinearBits β] [AddCommGroup γ] [Module F2 γ] [Bits γ] [LinearBits γ]
    (B : α →ₗ[F2] β →ₗ[F2] γ) : HasCirc (fun p : α × β => B p.1 p.2) (len γ * (len α * len β * 2)) := by
  refine HasCirc.of_bits fun k => ?_
  have := HasCirc.sum Finset.univ fun (ij : Idx α × Idx β) _ =>
    IsProj.op (fun a b => a * (b * bit k (columns (columns B ij.1) ij.2)))
      ((IsProj.id (α := α × β)).fst.bit ij.1) (IsProj.id.snd.bit ij.2)
  refine (this.congr fun p => ?_).mono (by simp [card_idx])
  rw [apply_eq_sum_columns B, LinearMap.sum_apply, bit_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, bit_smul, apply_eq_sum_columns, bit_sum, Finset.mul_sum]
  simp only [bit_smul]

theorem BinField.hasCirc_mul {h : ℕ} (K : BinField h) : HasCirc (fun p : K × K => p.1 * p.2) (2 * h ^ 3) := by
  let := ZMod.algebra K 2
  exact (hasCirc_bilinear (LinearMap.mul F2 K)).mono (by rw [K.len_eq]; exact le_of_eq (by ring))

end Pke
