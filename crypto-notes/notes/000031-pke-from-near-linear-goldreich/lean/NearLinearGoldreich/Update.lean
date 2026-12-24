import Mathlib

/-! # Hiding one coordinate

The tuple `update y i c` shows all coordinates of y but the i-th. -/
namespace NearLinearGoldreich
open Function

theorem update_eq_update {ι α : Type} [DecidableEq ι] {i : ι} {y y' : ι → α} {c : α} :
    update y i c = update y' i c ↔ ∀ j, j ≠ i → y j = y' j := by
  simp +contextual [update_eq_iff]

end NearLinearGoldreich
