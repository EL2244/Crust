import Shared.Algebra.Codes.Dual
import TestableCodes.Definitions

/-!
# Errors that explain a word (Definition 4.4)

A word is a pattern of errors on top of the zero codeword, and it enters the analysis only through the values that it
gives to the checks. The paper speaks of its syndrome, and of the sets that represent the syndrome. We use words for
both.
-/

noncomputable section

namespace TestableCodes
open Finset Function

variable {X Y Y' : Type} [Fintype X]

theorem F₂.ne_zero_iff : ∀ {a : F₂}, a ≠ 0 ↔ a = 1 := by decide

/-- The indicator that two bits are equal is an affine function. -/
theorem F₂.add_add_one : ∀ a b : F₂, a + (b + 1) = if a = b then 1 else 0 := by decide

theorem ncard_support (w : X → F₂) : (support w).ncard = hammingNorm w := by
  rw [hammingNorm, ← Set.ncard_coe_finset]
  exact congrArg _ (Set.ext fun z => by simp)

/-! ## Pushing a word forward -/

/-- The **pushforward** `φ⁎ w` moves each error from `z` to `φ z`. Errors that land on the same point cancel in
pairs. -/
def push {X Y : Type} [Finite X] [Finite Y] (φ : X → Y) (w : X → F₂) : Y → F₂ := FunOnFinite.linearMap F₂ F₂ φ w

section
variable [Finite Y] (φ : X → Y) (w w' : X → F₂)

theorem push_eq_sum [DecidableEq Y] (y : Y) : push φ w y = ∑ z with φ z = y, w z :=
  FunOnFinite.linearMap_apply_apply ..

theorem push_apply [DecidableEq Y] (y : Y) : push φ w y = (fun z => if φ z = y then 1 else 0) ⬝ᵥ w := by
  simp [push_eq_sum, dotProduct, sum_filter]

theorem push_push [Finite Y'] (ψ : Y → Y') : push ψ (push φ w) = push (fun z => ψ (φ z)) w :=
  congr($(FunOnFinite.linearMap_comp F₂ F₂ φ ψ) w).symm

theorem push_sub : push φ (w - w') = push φ w - push φ w' := map_sub ..

variable {φ w}

theorem exists_of_push_ne_zero {y : Y} (h : push φ w y ≠ 0) : ∃ z, w z ≠ 0 ∧ φ z = y := by
  classical
  obtain ⟨z, lands, error⟩ := exists_ne_zero_of_sum_ne_zero (push_eq_sum φ w y ▸ h)
  exact ⟨z, error, (mem_filter.1 lands).2⟩

/-- Errors that land on different points do not cancel. -/
theorem push_ne_zero_iff (apart : Set.InjOn φ (support w)) {y : Y} : push φ w y ≠ 0 ↔ ∃ z, w z ≠ 0 ∧ φ z = y := by
  classical
  refine ⟨exists_of_push_ne_zero, ?_⟩
  rintro ⟨z, hz, rfl⟩
  rwa [push_eq_sum, sum_eq_single_of_mem z (by simp)]
  exact fun z' same ne => not_not.1 fun hz' => ne (apart hz' hz (mem_filter.1 same).2)

end

section
variable [Fintype Y] {φ : X → Y} {w : X → F₂}

variable (φ w) in
theorem dotProduct_push (p : Y → F₂) : p ⬝ᵥ push φ w = (fun z => p (φ z)) ⬝ᵥ w := by
  classical
  simp only [dotProduct, push_eq_sum, sum_filter, mul_sum]
  rw [sum_comm]
  simp

private theorem support_push_subset [DecidableEq Y] :
    ({y | push φ w y ≠ 0} : Finset Y) ⊆ ({z | w z ≠ 0} : Finset X).image φ := fun y hy => by
  simpa using exists_of_push_ne_zero (mem_filter.1 hy).2

variable (φ w) in
theorem hammingNorm_push_le : hammingNorm (push φ w) ≤ hammingNorm w := by
  classical
  exact (card_le_card support_push_subset).trans card_image_le

theorem le_hammingNorm_push_iff : hammingNorm w ≤ hammingNorm (push φ w) ↔ Set.InjOn φ (support w) := by
  classical
  have coe : (({z | w z ≠ 0} : Finset X) : Set X) = support w := by ext z; simp
  refine ⟨fun h => ?_, fun apart => card_le_card_of_injOn φ (fun z hz => ?_) (coe ▸ apart)⟩
  · exact coe ▸ card_image_iff.1 (card_image_le.antisymm (h.trans (card_le_card support_push_subset)))
  · exact mem_filter.2 ⟨mem_univ _, (push_ne_zero_iff apart).2 ⟨z, (mem_filter.1 hz).2, rfl⟩⟩

end

theorem oddBuckets_eq {K n : ℕ} (φ : Hash K n) (w : Word n) : oddBuckets φ w = hammingNorm (push φ.mulVec w) := by
  simp only [oddBuckets, hammingNorm, push_apply]
  rfl

/-! ## The weight -/

/-- The errors `x` **explain** the word `w` on a space `V` of checks if they give every check the same value. -/
def Explains (V : LinearCode F₂ X) (x w : X → F₂) : Prop := ∀ p ∈ V, p ⬝ᵥ x = p ⬝ᵥ w

/-- The **weight** of a word on `V` is its distance from the code that these checks define. -/
def weight (V : LinearCode F₂ X) (w : X → F₂) : ℕ := distanceTo V.dual w

variable {V V' 𝒞 : LinearCode F₂ X} {x w : X → F₂} {D : ℕ}

theorem explains_iff : Explains V x w ↔ w - x ∈ V.dual :=
  forall₂_congr fun p _ => by rw [dotProduct_sub, sub_eq_zero, eq_comm]

theorem Explains.mono (h : Explains V x w) (le : V' ≤ V) : Explains V' x w := fun p hp => h p (le hp)

theorem distanceTo_eq_distTo (𝒞 : LinearCode F₂ X) (w : X → F₂) : distanceTo 𝒞 w = Code.distTo 𝒞 w :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (Code.distTo_le_iff.2 ⟨0, 𝒞.zero_mem, le_rfl⟩))

theorem distanceTo_le_iff : distanceTo 𝒞 w ≤ D ↔ ∃ c ∈ 𝒞, hammingDist w c ≤ D := by
  rw [← Nat.cast_le (α := ℕ∞), distanceTo_eq_distTo]
  exact Code.distTo_le_iff

/-- The weight is the least number of errors that explain the word. -/
theorem weight_le_iff : weight V w ≤ D ↔ ∃ x, hammingNorm x ≤ D ∧ Explains V x w := by
  simp only [weight, distanceTo_le_iff, explains_iff, hammingDist_eq_hammingNorm_sub]
  exact ⟨fun ⟨c, hc, h⟩ => ⟨_, h, by rwa [sub_sub_cancel]⟩, fun ⟨x, h, hx⟩ => ⟨_, hx, by rwa [sub_sub_cancel]⟩⟩

end TestableCodes
