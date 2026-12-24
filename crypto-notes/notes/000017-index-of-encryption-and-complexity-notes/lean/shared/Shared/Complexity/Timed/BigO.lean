import Mathlib

/-! Bounds up to a constant factor, for functions on any type. -/

namespace Complexity

variable {α β : Type*} {f f' g g' h : α → ℕ}

/-- `f = O(g)`, in the form in which it appears in the definitions of time classes. -/
def BigO (f g : α → ℕ) : Prop := ∃ c, ∀ a, f a ≤ c * g a + c

/-- In Mathlib's terms, `f = O(g + 1)` everywhere. -/
theorem bigO_iff_isBigO : BigO f g ↔ (fun a => (f a : ℝ)) =O[⊤] fun a => (g a + 1 : ℝ) := by
  simp only [Asymptotics.isBigO_top, ← Nat.cast_add_one, Real.norm_natCast]
  refine ⟨fun ⟨c, le⟩ => ⟨c, fun a => by exact_mod_cast le a⟩, fun ⟨c, le⟩ => ⟨⌈c⌉₊, fun a => ?_⟩⟩
  rw [← Nat.mul_add_one]
  exact_mod_cast (le a).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))

namespace BigO

theorem of_le (le : ∀ a, f a ≤ g a) : BigO f g := ⟨1, fun a => by have := le a; omega⟩

protected theorem rfl : BigO f f := of_le fun _ => le_rfl

theorem const (c : ℕ) : BigO (fun _ => c) g := ⟨c, fun _ => Nat.le_add_left ..⟩

theorem comp (hf : BigO f g) (φ : β → α) : BigO (fun b => f (φ b)) fun b => g (φ b) :=
  hf.imp fun _ le b => le (φ b)

theorem add (hf : BigO f g) (hf' : BigO f' g) : BigO (fun a => f a + f' a) g :=
  let ⟨c, le⟩ := hf
  let ⟨c', le'⟩ := hf'
  ⟨c + c', fun a => (Nat.add_le_add (le a) (le' a)).trans_eq (by ring)⟩

theorem const_mul (k : ℕ) (hf : BigO f g) : BigO (fun a => k * f a) g :=
  let ⟨c, le⟩ := hf
  ⟨k * c, fun a => (Nat.mul_le_mul_left k (le a)).trans_eq (by ring)⟩

theorem mono_left (hf : BigO f g) (le : ∀ a, f' a ≤ f a) : BigO f' g := hf.imp fun _ h a => (le a).trans (h a)

theorem trans (hf : BigO f g) (hg : BigO g h) : BigO f h :=
  let ⟨c, le⟩ := hf
  ((hg.const_mul c).add (const c)).mono_left le

theorem mono_right (hf : BigO f g) (le : ∀ a, g a ≤ g' a) : BigO f g' := hf.trans (of_le le)

end BigO

end Complexity
