import Foundations.Bits.Degree
import LearningDnf.Background.Cylinders

/-! # Packing bits into a string, and functions of cylinder intersections -/

namespace LearningDnf.Identity
open Pke Finset Function

theorem two_pow_le {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h

/-- A vector from a space of dimension at most m can be written linearly as a string of m bits. -/
theorem exists_packing (X : Type) [AddCommGroup X] [Module F2 X] [Finite X] {m : ℕ} (short : Module.finrank F2 X ≤ m) :
    ∃ (pack : X →ₗ[F2] V m) (unpack : V m → X), ∀ x, unpack (pack x) = x :=
  (finrank_le_iff_exists_linearMap.1 (by simpa using short)).imp fun _ => Injective.hasLeftInverse

/-- A Boolean function is a combination of the indicators of points. -/
theorem eq_sum_indicators {ι : Type} [Fintype ι] [DecidableEq ι] (g : (ι → F2) → F2) (z : ι → F2) :
    g z = ∑ w : ι → F2, g w * ∏ k, (z k + (w k + 1)) := by
  simp [← add_assoc, F2.prod_add_add_one]

variable {B Y : Type} [Fintype B] {n : ℕ}

/-- Any function of a few short sums of cylinder intersections is such a sum. -/
theorem isCylinderSum_comp [Nonempty B] {ι : Type} [Fintype ι] (g : (ι → F2) → F2) {ψ : (B → Y) → ι → F2}
    (h : ∀ k, IsCylinderSum n fun y => ψ y k) : IsCylinderSum ((2 * (n + 1)) ^ Fintype.card ι) fun y => g (ψ y) := by
  classical
  have expanded := IsCylinderSum.sum univ fun (w : ι → F2) _ =>
    (IsCylinderSum.prod univ fun k _ => (h k).add (.const (w k + 1))).const_mul (g w)
  exact (expanded.congr fun y => eq_sum_indicators g (ψ y)).mono (by simp [mul_pow])

end LearningDnf.Identity
