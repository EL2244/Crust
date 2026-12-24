import Tanner.Twists.Group
import Tanner.Twists.Link

/-!
# A saturated set inside one left `H`-coset (Lemma B.4 (a))

The coordinates on `Hₖ` identify a coset `g Hₖ` with the edges of the link, so that steps in `Uₖ₊₁` turn the line and
steps in `Uₖ₊₂` slide the point. As the correlation in the link is less than `1`, the part of a saturated set in the
coset is connected.
-/

noncomputable section

namespace Tanner.Twists
open Finset Classical Periodic

variable {F : Type} [Field F] {m : ℕ} {θ : ℝ} {O : Set (group F m)} {g : group F m} {i k : ZMod 3}

/-- The two elements lie in a common left coset of `Uᵢ`. -/
abbrev SameCoset (i : ZMod 3) : group F m → group F m → Prop := Along fun g x => g * u m i x

theorem equivalence_sameCoset (i : ZMod 3) : Equivalence (SameCoset (F := F) (m := m) i) :=
  equivalence_along (fun g => by rw [u_zero, mul_one]) fun g x y => by rw [u_add, mul_assoc]

/-- A walk along cosets of the `Uᵢ` with `i ∈ I` leads from one element to the other without leaving `O`. -/
def JoinedIn (O : Set (group F m)) (I : Set (ZMod 3)) : group F m → group F m → Prop :=
  Relation.ReflTransGen fun g g' => g' ∈ O ∧ ∃ i ∈ I, SameCoset i g g'

theorem ne_iff_succ_or_succ_succ : ∀ {i k : ZMod 3}, i ≠ k ↔ i = k + 1 ∨ i = k + 2 := by decide

/-- The element of `g Hₖ` that corresponds to an edge of the link. -/
def ofEdge (g : group F m) (k : ZMod 3) (e : F × F × F) : group F m := g * heis m k ![e.1, e.2.1, e.2.2]

theorem ofEdge_zero : ofEdge g k 0 = g := by simp [ofEdge, ← u_add_one]

theorem ofEdge_turn (e : F × F × F) (t : F) : ofEdge g k (turn e t) = ofEdge g k e * u m (k + 1) t := by
  simp [ofEdge, turn, mul_assoc, u_add_one, heis_mul]

theorem ofEdge_slide (e : F × F × F) (t : F) : ofEdge g k (slide e t) = ofEdge g k e * u m (k + 2) t := by
  simp [ofEdge, slide, mul_assoc, u_add_two, heis_mul]

theorem ofEdge_injective (hm : 2 ≤ m) : Function.Injective (ofEdge g k) := fun e e' h => by
  rw [ofEdge, ofEdge, mul_right_inj, ← mat_injective.eq_iff, mat_heis, mat_heis] at h
  have same := fun a n => congrArg (entry · a n) h
  have ne : k + 1 ≠ k := ne_iff_succ_or_succ_succ.2 (.inl rfl)
  have hm' : 1 ≤ m := by omega
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa [block, entry_single hm', ne.symm] using same k 1
  · simpa [block, entry_single hm', ne] using same (k + 1) 1
  · simpa [block, entry_single hm] using same k 2

theorem u_injective (hm : 1 ≤ m) : Function.Injective (u (F := F) m i) := fun x y h => by
  simpa [mat_u, entry_single hm] using congrArg (fun g => (mat g).entry (i - 1) 1) h

namespace Saturated
variable [Fintype F]

theorem nonneg (hO : Saturated θ O) (hg : g ∈ O) : 0 ≤ θ := by
  have := (hO g hg 0).trans (Nat.cast_le.2 (Set.ncard_le_card _))
  rw [Nat.card_eq_fintype_card] at this
  exact le_of_mul_le_mul_right (by linarith) (Nat.cast_pos.2 (Fintype.card_pos (α := F)))

/-- The bound on the correlation in the link of `g Hₖ`. -/
theorem correlation (hO : Saturated θ O) (hθ : θ < 1) (hg : g ∈ O) (k : ZMod 3) {a b : F × F × F → ℝ}
    (ha : ∀ e e', ofEdge g k e ∈ O → ofEdge g k e' ∈ O →
      SameCoset (k + 1) (ofEdge g k e) (ofEdge g k e') → a e = a e')
    (hb : ∀ e e', ofEdge g k e ∈ O → ofEdge g k e' ∈ O →
      SameCoset (k + 2) (ofEdge g k e) (ofEdge g k e') → b e = b e') :
    ∃ c, ∑ e with ofEdge g k e ∈ O, surplus (linkBound F θ) (a e - c) (b e - c) ≤ 0 := by
  refine link_correlation (S := ofEdge g k ⁻¹' O) (hO.nonneg hg) hθ ⟨0, by rwa [Set.mem_preimage, ofEdge_zero]⟩
    (nearlyFills_along (fun e t t' h => add_left_cancel (congrArg (·.1) h)) fun e he => ?_)
    (nearlyFills_along (fun e t t' h => add_left_cancel (congrArg (·.2.1) h)) fun e he => ?_)
    (fun e he e' he' ⟨t, h⟩ => ha e e' he he' ⟨t, by rw [← h, ofEdge_turn]⟩)
    (fun e he e' he' ⟨t, h⟩ => hb e e' he he' ⟨t, by rw [← h, ofEdge_slide]⟩)
  · simpa only [Set.mem_preimage, ofEdge_turn] using hO _ he (k + 1)
  · simpa only [Set.mem_preimage, ofEdge_slide] using hO _ he (k + 2)

/-- **Lemma B.4 (a).** The intersection of a saturated set with a left `H`-coset is connected. -/
theorem joinedIn_coset (hO : Saturated θ O) (hq : 256 ≤ Fintype.card F) (hθ : θ ≤ 1 / 100) (hg : g ∈ O)
    {e : F × F × F} (he : ofEdge g k e ∈ O) : JoinedIn O {i | i ≠ k} g (ofEdge g k e) := by
  -- The indicator of the component of g is a function of the point, and also of the line.
  let f := ind {g' | JoinedIn O {i | i ≠ k} g g'}
  have constant : ∀ i ≠ k, ∀ g₁ g₂, g₁ ∈ O → g₂ ∈ O → SameCoset i g₁ g₂ → f g₁ = f g₂ := fun i hi g₁ g₂ h₁ h₂ h =>
    Set.indicator_const_eq_indicator_const
      ⟨(·.tail ⟨h₂, i, hi, h⟩), (·.tail ⟨h₁, i, hi, (equivalence_sameCoset i).symm h⟩)⟩
  obtain ⟨c, hc⟩ := hO.correlation (by linarith) hg k (a := fun e => f (ofEdge g k e)) (b := fun e => f (ofEdge g k e))
    (fun _ _ => constant _ (ne_iff_succ_or_succ_succ.2 (.inl rfl)) _ _)
    (fun _ _ => constant _ (ne_iff_succ_or_succ_succ.2 (.inr rfl)) _ _)
  -- Its correlation with itself is 1 unless it is constant.
  have square : ∀ x : ℝ, x * x ≤ surplus (linkBound F θ) x x := fun x => by
    rw [surplus]
    linarith [mul_le_mul_of_nonneg_right (linkBound_le hq hθ) (mul_self_nonneg x), mul_self_nonneg x]
  have value : ∀ e, ofEdge g k e ∈ O → f (ofEdge g k e) = c := fun e he => by
    refine sub_eq_zero.1 (mul_self_eq_zero.1 (le_antisymm ((square _).trans (le_trans ?_ hc)) (mul_self_nonneg _)))
    exact single_le_sum (f := fun e => surplus (linkBound F θ) (f (ofEdge g k e) - c) (f (ofEdge g k e) - c))
      (fun _ _ => (mul_self_nonneg _).trans (square _)) (mem_filter.2 ⟨mem_univ e, he⟩)
  have same : f (ofEdge g k e) = f g := by rw [value e he, ← value 0 (by rwa [ofEdge_zero]), ofEdge_zero]
  have one : f g = 1 := Set.indicator_of_mem (by exact Relation.ReflTransGen.refl) _
  exact Set.mem_of_indicator_ne_zero (ne_zero_of_eq_one (same.trans one))

end Saturated

end Tanner.Twists
