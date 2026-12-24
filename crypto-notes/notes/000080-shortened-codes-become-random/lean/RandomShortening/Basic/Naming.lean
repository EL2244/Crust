import Shared.LinearAlgebra.Logb

/-!
# Short descriptions

Much of the proof says that something useful about a code (a list that holds its rows, say) can be told to an observer in
few bits. This file has the rules for adding up those bits.
-/

namespace RandomShortening

open Finset

variable {α β γ : Type*}

/-- For every `x` in `S`, some `y` with `R x y` can be named in `σ` bits: `2 ^ σ` candidates serve all of `S`. -/
def CanName (σ : ℝ) (S : Set α) (R : α → β → Prop) : Prop :=
  ∃ names : Finset β, #names ≤ (2 : ℝ) ^ σ ∧ ∀ x ∈ S, ∃ y ∈ names, R x y

namespace CanName

variable {σ σ' : ℝ} {S S' : Set α} {R R' : α → β → Prop} {T : α → γ → Prop}

theorem empty : CanName σ (∅ : Set α) R :=
  ⟨∅, by simpa using (Real.rpow_pos_of_pos two_pos σ).le, fun _ h => h.elim⟩

theorem const (y : β) (h : ∀ x ∈ S, R x y) : CanName 0 S R :=
  ⟨{y}, by simp, fun x hx => ⟨y, mem_singleton_self y, h x hx⟩⟩

theorem mono (h : CanName σ S R) (hσ : σ ≤ σ') : CanName σ' S R :=
  let ⟨names, card, serve⟩ := h
  ⟨names, card.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hσ), serve⟩

theorem subset (h : CanName σ S R) (hS : S' ⊆ S) : CanName σ S' R :=
  let ⟨names, card, serve⟩ := h
  ⟨names, card, fun x hx => serve x (hS hx)⟩

/-- Whatever is computed from a name is named too. -/
theorem map (h : CanName σ S R) (f : β → γ) (hf : ∀ x ∈ S, ∀ y, R x y → T x (f y)) : CanName σ S T := by
  classical
  obtain ⟨names, card, serve⟩ := h
  refine ⟨names.image f, (Nat.cast_le.2 card_image_le).trans card, fun x hx => ?_⟩
  obtain ⟨y, hy, hR⟩ := serve x hx
  exact ⟨f y, mem_image_of_mem f hy, hf x hx y hR⟩

theorem weaken (h : CanName σ S R) (hR : ∀ x ∈ S, ∀ y, R x y → R' x y) : CanName σ S R' := h.map id hR

/-- Name one thing, and then another with its help. The bits add. -/
theorem bind (h : CanName σ S R) (next : ∀ y, CanName σ' {x | x ∈ S ∧ R x y} T) : CanName (σ + σ') S T := by
  classical
  obtain ⟨names, card, serve⟩ := h
  choose more card' serve' using next
  refine ⟨names.biUnion more, ?_, fun x hx => ?_⟩
  · calc (#(names.biUnion more) : ℝ) ≤ ∑ y ∈ names, (#(more y) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _y ∈ names, (2 : ℝ) ^ σ' := sum_le_sum fun y _ => card' y
      _ ≤ 2 ^ (σ + σ') := by
        rw [sum_const, nsmul_eq_mul, Real.rpow_add two_pos]
        exact mul_le_mul_of_nonneg_right card (Real.rpow_pos_of_pos two_pos σ').le
  · obtain ⟨y, hy, hR⟩ := serve x hx
    obtain ⟨z, hz, hT⟩ := serve' y x ⟨hx, hR⟩
    exact ⟨z, mem_biUnion.2 ⟨y, hy, hz⟩, hT⟩

/-- One may assume that there is something to name. -/
theorem of_nonempty (h : ∀ x ∈ S, CanName σ S R) : CanName σ S R := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact empty
  · exact h x hx

/-- One more bit tells two cases apart. -/
theorem union (h : CanName σ S R) (h' : CanName σ S' R) : CanName (σ + 1) (S ∪ S') R := by
  classical
  obtain ⟨names, card, serve⟩ := h
  obtain ⟨names', card', serve'⟩ := h'
  refine ⟨names ∪ names', ?_, ?_⟩
  · have : (#(names ∪ names') : ℝ) ≤ #names + #names' := by exact_mod_cast card_union_le names names'
    rw [Real.rpow_add two_pos, Real.rpow_one]
    linarith
  · rintro x (hx | hx)
    · exact (serve x hx).imp fun y hy => ⟨mem_union_left _ hy.1, hy.2⟩
    · exact (serve' x hx).imp fun y hy => ⟨mem_union_right _ hy.1, hy.2⟩

end CanName

end RandomShortening
