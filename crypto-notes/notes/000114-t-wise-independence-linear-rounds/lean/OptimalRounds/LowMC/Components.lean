import OptimalRounds.LowMC.Pairs

/-!
# The component functions of a 3-bit S-box (Lemma 10.5)

A component `x ↦ ⟨w, π x⟩` of a permutation is balanced, and on three bits that forces its degree to be at most two.
What is needed of Dickson's normal form is stated here through the derivatives `Δ_[d] f x = f (x + d) - f x`. One
derivative of the component is the constant 1, and unless the component is affine, another one is affine and not
constant.
-/

noncomputable section
namespace OptimalRounds.LowMC
open Equiv Finset Matrix
open scoped fwdDiff

/-- The general function of degree at most two. -/
def quadratic₃ (c : ZMod 2) (l q x : Word 3) : ZMod 2 :=
  c + l 0 * x 0 + l 1 * x 1 + l 2 * x 2 + q 0 * x 1 * x 2 + q 1 * x 0 * x 2 + q 2 * x 0 * x 1

/-- The coefficient of `x₀ x₁ x₂` is the sum of all values. -/
theorem exists_quadratic₃ (f : Word 3 → ZMod 2) (even : ∑ x, f x = 0) : ∃ c l q, f = quadratic₃ c l q := by
  have triples : Function.Bijective fun p : ZMod 2 × ZMod 2 × ZMod 2 => ![p.1, p.2.1, p.2.2] := by decide +kernel
  have sum_bit (φ : ZMod 2 → ZMod 2) : ∑ a, φ a = φ 0 + φ 1 := Fin.sum_univ_two φ
  simp only [← triples.sum_comp, Fintype.sum_prod_type, sum_bit] at even
  refine ⟨f ![0, 0, 0], ![f ![1, 0, 0] - f ![0, 0, 0], f ![0, 1, 0] - f ![0, 0, 0], f ![0, 0, 1] - f ![0, 0, 0]],
    ![f ![0, 1, 1] - f ![0, 1, 0] - f ![0, 0, 1] + f ![0, 0, 0],
      f ![1, 0, 1] - f ![1, 0, 0] - f ![0, 0, 1] + f ![0, 0, 0],
      f ![1, 1, 0] - f ![1, 0, 0] - f ![0, 1, 0] + f ![0, 0, 0]], funext fun x => ?_⟩
  obtain ⟨⟨a, b, c⟩, rfl⟩ := triples.surjective x
  have two : (2 : ZMod 2) = 0 := rfl
  rcases zero_or_one a with rfl | rfl <;> rcases zero_or_one b with rfl | rfl <;>
    rcases zero_or_one c with rfl | rfl <;> simp only [quadratic₃, cons_val_zero, cons_val_one, cons_val_two,
      head_cons, tail_cons]
  case inr.inr.inr => linear_combination even - (f ![0, 1, 1] + f ![1, 0, 1] + f ![1, 1, 0] + f ![0, 0, 0]) * two
  all_goals ring

/-- A check of the 128 functions of degree at most two. -/
theorem derivatives_of_balanced : ∀ c l q, #{x | quadratic₃ c l q x = 1} = 4 →
    (∃ d, ∀ x, Δ_[d] (quadratic₃ c l q) x = 1) ∧
    ((∀ x, quadratic₃ c l q x = l ⬝ᵥ x + c) ∨
      ∃ d, ∃ l' ≠ 0, ∀ x, Δ_[d] (quadratic₃ c l q) x = l' ⬝ᵥ x + Δ_[d] (quadratic₃ c l q) 0) := by
  decide +kernel

/-- The component function of `π` for the mask `w`. -/
def component (π : Perm (Word 3)) (w x : Word 3) : ZMod 2 := w ⬝ᵥ π x

/-- **Lemma 10.5(a).** -/
theorem derivatives_of_component (π : Perm (Word 3)) {w : Word 3} (hw : w ≠ 0) :
    (∃ d, ∀ x, Δ_[d] (component π w) x = 1) ∧
    (w ∉ affineMasks π → ∃ d e, ∃ l ≠ 0, ∀ x, Δ_[d] (component π w) x = l ⬝ᵥ x + e) := by
  have linear : ∀ w : Word 3, w ≠ 0 → ∑ y, w ⬝ᵥ y = 0 ∧ #{y | w ⬝ᵥ y = 1} = 4 := by decide +kernel
  have balanced : #{x | component π w x = 1} = 4 :=
    (card_equiv π fun x => by simp only [mem_filter, mem_univ]; rfl).trans (linear w hw).2
  obtain ⟨c, l, q, form⟩ := exists_quadratic₃ (component π w) ((Equiv.sum_comp π _).trans (linear w hw).1)
  rw [form] at balanced ⊢
  obtain ⟨constant, affine | ⟨d, other⟩⟩ := derivatives_of_balanced c l q balanced
  · exact ⟨constant, fun h => (h ⟨l, c, fun x => (congrFun form x).trans (affine x)⟩).elim⟩
  · exact ⟨constant, fun _ => ⟨d, _, other⟩⟩

theorem affineComponents_le_inv (π : Perm (Word 3)) : affineComponents π ≤ affineComponents ⇑π⁻¹ := by
  -- If `⟨w, π x⟩ = ⟨w', x⟩ + e` for all `x`, then `w'` is an affine mask of the inverse, and it determines `w`.
  choose partner e equation using fun w : affineMasks π => mem_affineMasks.1 w.2
  have reversed (w : affineMasks π) (y : Word 3) : partner w ⬝ᵥ π⁻¹ y = w.1 ⬝ᵥ y + -e w := by
    rw [eq_add_neg_iff_add_eq, ← equation]
    simp
  rw [← Nat.add_le_add_iff_right (n := 1), ← card_affineMasks, ← card_affineMasks]
  refine Nat.card_le_card_of_injective (fun w => ⟨partner w, _, _, reversed w⟩) fun v w same => ?_
  have agree (y : Word 3) : v.1 ⬝ᵥ y + -e v = w.1 ⬝ᵥ y + -e w := by
    rw [← reversed, ← reversed, show partner v = partner w from congrArg Subtype.val same]
  refine Subtype.ext (funext fun i => ?_)
  have at_zero := agree 0
  have at_unit := agree (Pi.single i 1)
  simp only [dotProduct_zero, dotProduct_single] at at_zero at_unit
  linear_combination at_unit - at_zero

/-- **Lemma 10.5(b).** The inverse S-box has as many affine components. -/
theorem affineComponents_inv (π : Perm (Word 3)) : affineComponents ⇑π⁻¹ = affineComponents π :=
  le_antisymm (affineComponents_le_inv π⁻¹) (affineComponents_le_inv π)

end OptimalRounds.LowMC
