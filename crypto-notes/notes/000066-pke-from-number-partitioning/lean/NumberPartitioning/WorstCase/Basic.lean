import NumberPartitioning.Background.Coefficients

/-! # Signs, and the first candidate that passes a test -/

noncomputable section
namespace NumberPartitioning.WorstCase
open Complexity

/-- The coefficient `-1` if the bit is set, and `1` otherwise. -/
def sign (negative : Bool) : Coeff 1 := ⟨if negative then -1 else 1, by cases negative <;> decide⟩

@[simp] theorem val_sign_false : (sign false).val = 1 := rfl
@[simp] theorem val_sign_true : (sign true).val = -1 := rfl

theorem val_sign_not (b : Bool) : (sign (!b)).val = -(sign b).val := by cases b <;> rfl
theorem abs_val_sign (b : Bool) : |(sign b).val| = 1 := by cases b <;> simp
theorem val_sign_ne_zero (b : Bool) : (sign b).val ≠ 0 := by cases b <;> simp

variable {β : Type} [Coded β] [Finite β]

open Classical in
/-- The first element of a finite type that satisfies `p`, in the order of their codes. -/
def firstWith (p : β → Prop) : Option β := (allOf β).find? fun b => decide (p b)

theorem firstWith_eq_none {p : β → Prop} (h : ¬∃ b, p b) : firstWith p = none := by
  simpa [firstWith] using h

theorem exists_firstWith {p : β → Prop} (h : ∃ b, p b) : ∃ b, firstWith p = some b ∧ p b := by
  classical
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (show (firstWith p).isSome by simpa [firstWith] using h)
  exact ⟨b, hb, by simpa using List.find?_some hb⟩

end NumberPartitioning.WorstCase
