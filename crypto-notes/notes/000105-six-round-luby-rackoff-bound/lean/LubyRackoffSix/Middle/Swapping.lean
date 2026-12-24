import Mathlib

/-!
# The switching (Section 6.2)

Fix two group elements `g false` and `g true`, the paper's g₀ and g₁. For every `x` in a set `B`, swap the entire contents
of the bins `x · g₀` and `x · g₁`. This cannot change which balls share a bin. If `B` is saturated then tied balls move
together, and if `B` is the least saturated set that contains a given point, then it can be found again afterwards, so that
the switching can be undone.
-/

noncomputable section
namespace LubyRackoffSix

variable {G ι : Type} [Group G] {tied : ι → ι → Prop} {g : Bool → G} {B B' : Set G} {X : ι → G} {x y start : G}

/-- No two of the swaps overlap. -/
def NoOverlap (g : Bool → G) (B : Set G) : Prop := ∀ x, x * (g false)⁻¹ ∈ B → x * (g true)⁻¹ ∉ B

/-- Definition 6.3: a ball that is tied to a ball in `B · g ε` lies in `B · g ε` itself. -/
def Saturated (tied : ι → ι → Prop) (g : Bool → G) (X : ι → G) (B : Set G) : Prop :=
  ∀ ε i j, tied i j → (X i * (g ε)⁻¹ ∈ B ↔ X j * (g ε)⁻¹ ∈ B)

open Classical in
/-- Exchange the bins `x · g₀` and `x · g₁` for all `x ∈ B`. -/
def swapBins (g : Bool → G) (B : Set G) (x : G) : G :=
  x * if x * (g false)⁻¹ ∈ B then (g false)⁻¹ * g true else if x * (g true)⁻¹ ∈ B then (g true)⁻¹ * g false else 1

theorem NoOverlap.involutive (h : NoOverlap g B) : Function.Involutive (swapBins g B) := fun x => by
  have up := h (x * (g false)⁻¹ * g true)
  have down := h (x * (g true)⁻¹ * g false)
  by_cases h₀ : x * (g false)⁻¹ ∈ B <;> by_cases h₁ : x * (g true)⁻¹ ∈ B <;> simp_all [swapBins, ← mul_assoc]

theorem NoOverlap.swapBins_mem (h : NoOverlap g B) (sub : B' ⊆ B) (ε : Bool) (x : G) :
    swapBins g B x * (g ε)⁻¹ ∈ B' ↔ x * (g !ε)⁻¹ ∈ B' := by
  have forward ε x (hx : x * (g !ε)⁻¹ ∈ B') : swapBins g B x * (g ε)⁻¹ ∈ B' := by
    cases ε
    · have h₁ : x * (g true)⁻¹ ∈ B := sub hx
      simpa [swapBins, h₁, mt (h x) (not_not.2 h₁), ← mul_assoc] using hx
    · have h₀ : x * (g false)⁻¹ ∈ B := sub hx
      simpa [swapBins, h₀, ← mul_assoc] using hx
  exact ⟨fun hx => h.involutive x ▸ forward (!ε) _ (by rwa [Bool.not_not]), forward ε x⟩

/-- Swaps multiply on the right and ties on the left, so the swaps of a saturated set do not disturb a tie. -/
theorem Saturated.swapBins_tie (h : Saturated tied g X B) {i j : ι} (hij : tied i j) {c c' : G} (tie : c * X i = c' * X j) :
    c * swapBins g B (X i) = c' * swapBins g B (X j) := by
  classical
  rw [swapBins, swapBins, ← mul_assoc, ← mul_assoc, tie]
  simp only [h false i j hij, h true i j hij]

theorem NoOverlap.saturated_iff (h : NoOverlap g B) (sub : B' ⊆ B) :
    Saturated tied g (fun i => swapBins g B (X i)) B' ↔ Saturated tied g X B' := by
  simp only [Saturated, h.swapBins_mem sub, Bool.forall_bool, Bool.not_false, Bool.not_true]
  exact and_comm

variable (tied g start) in
/-- The least saturated set that contains `start`: the swaps that the first one forces. -/
def forced (X : ι → G) : Set G := {x | ∀ B, Saturated tied g X B → start ∈ B → x ∈ B}

theorem start_mem_forced : start ∈ forced tied g start X := fun _ _ h => h

theorem Saturated.forced_subset (h : Saturated tied g X B) (mem : start ∈ B) : forced tied g start X ⊆ B :=
  fun _ hx => hx B h mem

theorem saturated_forced : Saturated tied g X (forced tied g start X) := fun ε i j hij =>
  forall₂_congr fun _ h => imp_congr_right fun _ => h ε i j hij

variable (tied g start) in
/-- The switching: make the swap at `start` and all the swaps that it forces. -/
def switch (X : ι → G) (i : ι) : G := swapBins g (forced tied g start X) (X i)

/-- Repeating the switching puts every ball back. -/
theorem switch_switch (h : NoOverlap g (forced tied g start X)) : switch tied g start (switch tied g start X) = X := by
  have sub : forced tied g start (switch tied g start X) ⊆ forced tied g start X :=
    ((h.saturated_iff subset_rfl).2 saturated_forced).forced_subset start_mem_forced
  have same := sub.antisymm (((h.saturated_iff sub).1 saturated_forced).forced_subset start_mem_forced)
  funext i
  rw [switch, same]
  exact h.involutive _

end LubyRackoffSix
