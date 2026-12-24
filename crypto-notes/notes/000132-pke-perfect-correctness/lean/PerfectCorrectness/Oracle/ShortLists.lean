import Mathlib

/-! # Counting descriptions that are made of short lists -/

namespace PerfectCorrectness.Separation

/-- The lists of at most `n` elements. -/
abbrev Short (α : Type) (n : ℕ) : Type := {l : List α // l.length ≤ n}

variable {α β : Type} {n Q j k : ℕ}

instance [Finite α] : Finite (Short α n) := List.finite_length_le α n

/-- Such a list is determined by its first `n` entries, each of which may be missing. -/
theorem Short.card_le [Finite α] : Nat.card (Short α n) ≤ (Nat.card α + 1) ^ n := by
  have entries : Function.Injective fun (l : Short α n) (i : Fin n) => l.1[i.val]? := fun l l' h =>
    Subtype.ext <| List.ext_getElem?' fun i hi => congrFun h ⟨i, hi.trans_le (max_le l.2 l'.2)⟩
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ entries

/-- An element of `α` can be written with `Q ^ k` bits. -/
def Fits (Q k : ℕ) (α : Type) : Prop := Nat.card α ≤ 2 ^ Q ^ k

namespace Fits

theorem of_card_le (h : Nat.card α ≤ Q) : Fits Q 1 α := by
  rw [Fits, pow_one]
  exact h.trans Nat.lt_two_pow_self.le

variable (hQ : 2 ≤ Q)
include hQ

theorem mul_le : 2 ^ Q ^ j * 2 ^ Q ^ k ≤ 2 ^ Q ^ (max j k + 1) := by
  have := Nat.pow_le_pow_right (by omega : 0 < Q) (le_max_left j k)
  have := Nat.pow_le_pow_right (by omega : 0 < Q) (le_max_right j k)
  have := Nat.mul_le_mul_left (Q ^ max j k) hQ
  rw [← pow_add, pow_succ]
  exact Nat.pow_le_pow_right two_pos (by omega)

theorem prod (hα : Fits Q j α) (hβ : Fits Q k β) : Fits Q (max j k + 1) (α × β) :=
  (Nat.card_prod α β).trans_le ((Nat.mul_le_mul hα hβ).trans (mul_le hQ))

theorem sum [Finite α] [Finite β] (hα : Fits Q j α) (hβ : Fits Q k β) : Fits Q (max j k + 1) (α ⊕ β) := by
  have two (i : ℕ) : 2 ≤ 2 ^ Q ^ i := Nat.le_self_pow (Nat.pow_pos (by omega)).ne' 2
  exact Nat.card_sum.trans_le ((Nat.add_le_add hα hβ).trans ((add_le_mul (two j) (two k)).trans (mul_le hQ)))

theorem short [Finite α] (h : Fits Q k α) : Fits Q (k + 2) (Short α Q) := by
  have entry : Nat.card α + 1 ≤ 2 ^ Q ^ (k + 1) := by simpa [Fits] using h.sum hQ (β := Unit) (k := 0) (by simp [Fits])
  rw [Fits, pow_succ, pow_mul]
  exact Short.card_le.trans (Nat.pow_le_pow_left entry Q)

end Fits
end PerfectCorrectness.Separation
