import MappingClasses.Circle.Defs

/-!
# The cyclic order

The elementary facts about points and chords of a circle, and about the maps that keep their order. A *chord* is a pair
of points. The points `z` on the *left* of the chord `x → y` are those with `Ccw x y z`. With `p` held fixed, `Ccw p` is
a linear order of the other points.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {α β δ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder δ] {a b c d p x y z : α}

section

-- `Ccw` is Mathlib's `sbtw` for this circular order, which is not a global instance.
attribute [local instance] LinearOrder.toCircularOrder

theorem Ccw.rotate (h : Ccw x y z) : Ccw y z x := sbtw_cyclic_left h
theorem Ccw.asymm (h : Ccw p x y) : ¬ Ccw p y x := sbtw_asymm h.rotate
theorem Ccw.trans (h : Ccw p x y) (h' : Ccw p y z) : Ccw p x z := sbtw_trans_right h h'
theorem ccw_rotate : Ccw x y z ↔ Ccw y z x := sbtw_cyclic.symm
@[simp] theorem not_ccw_self_left : ¬ Ccw x x y := sbtw_irrefl_left
@[simp] theorem not_ccw_self_right : ¬ Ccw x y y := sbtw_irrefl_right
@[simp] theorem not_ccw_self_outer : ¬ Ccw x y x := sbtw_irrefl_left_right

end

theorem Ccw.ne₁₂ (h : Ccw x y z) : x ≠ y := by by_picture [h]
theorem Ccw.ne₂₃ (h : Ccw x y z) : y ≠ z := by by_picture [h]
theorem Ccw.ne₁₃ (h : Ccw x y z) : x ≠ z := by by_picture [h]

theorem ccw_or_ccw (h₁ : x ≠ y) (h₂ : y ≠ z) (h₃ : x ≠ z) : Ccw x y z ∨ Ccw y x z := by by_picture [h₁, h₂, h₃]

theorem ccw_trichotomy (hx : x ≠ p) (hy : y ≠ p) : Ccw p x y ∨ x = y ∨ Ccw p y x := by by_picture [hx, hy]

namespace Linked

theorem symm (h : Linked a b c d) : Linked c d a b := by by_picture [h]
theorem swap_left (h : Linked a b c d) : Linked b a c d := by by_picture [h]
theorem swap_right (h : Linked a b c d) : Linked a b d c := by by_picture [h]
theorem ne_left (h : Linked a b c d) : a ≠ b := by by_picture [h]
theorem ne_right (h : Linked a b c d) : c ≠ d := by by_picture [h]

end Linked

theorem linked_comm : Linked a b c d ↔ Linked c d a b := ⟨.symm, .symm⟩
theorem linked_swap_left : Linked a b c d ↔ Linked b a c d := ⟨.swap_left, .swap_left⟩
theorem linked_swap_right : Linked a b c d ↔ Linked a b d c := ⟨.swap_right, .swap_right⟩

/-- The chord `u → v` lies *beyond* the chord `x → y`: its left side is contained in that of `x → y`. The two chords may
be equal. -/
def Beyond (x y u v : α) : Prop := (v = y ∨ Ccw y v u) ∧ (u = x ∨ Ccw y u x)

theorem Beyond.refl (x y : α) : Beyond x y x y := ⟨.inl rfl, .inl rfl⟩
theorem Beyond.trans (h : Beyond x y a b) (h' : Beyond a b c d) : Beyond x y c d := by by_picture [h, h']

namespace PreservesOrder

variable {φ : α → β}

theorem comp {ψ : β → δ} (hψ : PreservesOrder ψ) (hφ : PreservesOrder φ) : PreservesOrder (ψ ∘ φ) :=
  fun _ _ _ h => hψ (hφ h)

theorem linked (h : PreservesOrder φ) (l : Linked a b c d) : Linked (φ a) (φ b) (φ c) (φ d) :=
  l.imp (.imp (h ·) (h ·)) (.imp (h ·) (h ·))

theorem ccw_iff (h : PreservesOrder φ) : Ccw (φ x) (φ y) (φ z) ↔ Ccw x y z := by
  refine ⟨fun k => ?_, (h ·)⟩
  exact (ccw_or_ccw (ne_of_apply_ne φ k.ne₁₂) (ne_of_apply_ne φ k.ne₂₃) (ne_of_apply_ne φ k.ne₁₃)).resolve_right
    fun k' => k.asymm (h k').rotate

theorem linked_iff (h : PreservesOrder φ) : Linked (φ a) (φ b) (φ c) (φ d) ↔ Linked a b c d := by
  simp only [Linked, h.ccw_iff]

theorem symm {φ : α ≃ β} (h : PreservesOrder φ) : PreservesOrder φ.symm :=
  fun _ _ _ k => h.ccw_iff.1 (by simpa using k)

theorem beyond_iff {φ : α ≃ β} (h : PreservesOrder φ) : Beyond (φ a) (φ b) (φ c) (φ d) ↔ Beyond a b c d := by
  simp only [Beyond, h.ccw_iff, φ.injective.eq_iff]

variable {f g : Perm α}

theorem one : PreservesOrder (1 : Perm α) := fun _ _ _ h => h
theorem mul (hf : PreservesOrder f) (hg : PreservesOrder g) : PreservesOrder (f * g) := hf.comp hg
theorem inv (hf : PreservesOrder f) : PreservesOrder (f⁻¹ : Perm α) := hf.symm

theorem pow (hf : PreservesOrder f) : ∀ n : ℕ, PreservesOrder (f ^ n : Perm α)
  | 0 => pow_zero f ▸ one
  | n + 1 => pow_succ f n ▸ (hf.pow n).mul hf

theorem zpow (hf : PreservesOrder f) : ∀ n : ℤ, PreservesOrder (f ^ n : Perm α)
  | (n : ℕ) => zpow_natCast f n ▸ hf.pow n
  | .negSucc n => zpow_negSucc f n ▸ (hf.pow _).inv

end PreservesOrder

end MappingClasses
