import Mathlib
import Foundations.Extra

/-! # Lowering a degree by a constant fraction

In Sections 17.4 and 17.5, each use of an exposing map multiplies a degree by `1 - 1/h` (`shrink`). About `h` such steps
halve it (`shrink_iterate_le`). -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

/-- A single step of geometric descent: multiplication by `1 - 1/h`, rounded down. -/
def shrink (h x : ℕ) : ℕ := (h - 1) * x / h

theorem shrink_mono (h : ℕ) : Monotone (shrink h) :=
  fun _ _ e => Nat.div_le_div_right (Nat.mul_le_mul_left _ e)

/-- A degree that lies at least `s / g` below `s` is at most `shrink g s`. -/
theorem le_shrink {g s d k : ℕ} (hg : 1 ≤ g) (hd : d + k ≤ s) (hk : s ≤ g * k) : d ≤ shrink g s := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hg
  rw [shrink, Nat.le_div_iff_mul_le hg, Nat.add_sub_cancel]
  nlinarith

/-- After `m` steps, at most a fraction `h / (h + m)` is left. In particular `h` steps halve the number. -/
theorem shrink_iterate_le (h m x : ℕ) : (h + m) * (shrink (h + 1))^[m] x ≤ h * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    generalize (shrink (h + 1))^[m] x = y at ih ⊢
    have h1 : (h + 1) * shrink (h + 1) y ≤ h * y := Nat.mul_div_le _ _
    refine le_trans (Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos h)) ih
    calc (h + 1) * ((h + (m + 1)) * shrink (h + 1) y) = (h + (m + 1)) * ((h + 1) * shrink (h + 1) y) := by ring
      _ ≤ (h + (m + 1)) * (h * y) := Nat.mul_le_mul_left _ h1
      _ ≤ (h + 1) * ((h + m) * y) := by nlinarith [Nat.zero_le (m * y)]

end Pke.NormalForm
