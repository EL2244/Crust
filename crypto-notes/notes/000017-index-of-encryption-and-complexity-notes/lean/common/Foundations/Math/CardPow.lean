import Foundations.Math.Sizes

/-! Finite types of cardinality at most a power of a fixed number. -/

noncomputable section

namespace Pke

/-- The type is finite, of cardinality at most `U ^ a`. -/
structure CardLe (U : ℕ) (α : Type) (a : ℕ) : Prop where
  two_le : 2 ≤ U
  finite : Finite α
  le : Nat.card α ≤ U ^ a

namespace CardLe

variable {α β : Type} {U a b : ℕ}

theorem of_le [Finite α] (hU : 2 ≤ U) (h : Nat.card α ≤ U) : CardLe U α 1 := ⟨hU, ‹_›, by rwa [pow_one]⟩

theorem bool (hU : 2 ≤ U) : CardLe U Bool 1 := of_le hU (by simpa)

theorem mono (h : CardLe U α a) (hab : a ≤ b := by omega) : CardLe U α b :=
  ⟨h.two_le, h.finite, h.le.trans (Nat.pow_le_pow_right (by have := h.two_le; omega) hab)⟩

theorem of_injective (h : CardLe U β a) {f : α → β} (hf : f.Injective) : CardLe U α a :=
  have := h.finite
  ⟨h.two_le, .of_injective f hf, (Nat.card_le_card_of_injective f hf).trans h.le⟩

theorem of_surjective (h : CardLe U α a) {f : α → β} (hf : f.Surjective) : CardLe U β a :=
  have := h.finite
  ⟨h.two_le, .of_surjective f hf, (Nat.card_le_card_of_surjective f hf).trans h.le⟩

theorem subtype (h : CardLe U α a) (p : α → Prop) : CardLe U {x // p x} a := h.of_injective Subtype.val_injective

/-- The bound passes to the elements satisfying a property that holds only on the range of `f`. -/
theorem of_range (h : CardLe U α a) (f : α → β) {p : β → Prop} (hf : ∀ y, p y → ∃ x, f x = y) :
    CardLe U {y // p y} a :=
  (h.subtype fun x => p (f x)).of_surjective (f := Subtype.map f fun _ => id) fun ⟨y, hy⟩ =>
    let ⟨x, e⟩ := hf y hy
    ⟨⟨x, e ▸ hy⟩, Subtype.ext e⟩

theorem prod (h : CardLe U α a) (h' : CardLe U β b) : CardLe U (α × β) (a + b) :=
  have := h.finite
  have := h'.finite
  ⟨h.two_le, inferInstance, Nat.card_prod α β ▸ mul_le_pow_add h.le h'.le⟩

theorem sum (h : CardLe U α a) (h' : CardLe U β b) : CardLe U (α ⊕ β) (max a b + 1) :=
  have := h.finite
  have := h'.finite
  ⟨h.two_le, inferInstance, Nat.card_sum (α := α) (β := β) ▸
    add_le_pow_succ h.two_le (h.mono (le_max_left a b)).le h'.le (le_max_right a b)⟩

theorem option (h : CardLe U α a) : CardLe U (Option α) (a + 1) :=
  have := h.finite
  ⟨h.two_le, inferInstance, Finite.card_option (α := α) ▸
    add_le_pow_succ h.two_le h.le (pow_zero U).ge a.zero_le⟩

theorem sigma {F : α → Type} (h : CardLe U α a) (hF : ∀ x, CardLe U (F x) b) : CardLe U (Σ x, F x) (a + b) := by
  have := h.finite
  have := fun x => (hF x).finite
  have := Fintype.ofFinite α
  refine ⟨h.two_le, inferInstance, ?_⟩
  rw [Nat.card_sigma, pow_add]
  exact (Finset.sum_le_card_nsmul _ _ _ fun x _ => (hF x).le).trans
    (Nat.mul_le_mul_right _ (by simpa using h.le))

theorem nonempty_embedding (h : CardLe U α a) (hβ : U ^ a ≤ Nat.card β) : Nonempty (α ↪ β) := by
  have := h.finite
  have := Nat.finite_of_card_ne_zero ((Nat.pow_pos (by have := h.two_le; omega)).trans_le hβ).ne'
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  exact Function.Embedding.nonempty_of_card_le (by simpa using h.le.trans hβ)

end CardLe

end Pke
