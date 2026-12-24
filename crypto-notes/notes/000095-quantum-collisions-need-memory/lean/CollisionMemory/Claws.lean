import CollisionMemory.Reaction
import CollisionMemory.Planting

/-!
# A planted claw (Proposition 8.1(a))

We know the effect of a planted collision only in total, over all the pairs of positions. To isolate the claws, run the
algorithm again with a random constant added to the values of the second part. It then sees the collisions within a part as
before, but it no longer sees a claw. The claws are the difference between the two totals.
-/

noncomputable section
namespace CollisionMemory
open Finset Function
variable {X X₁ X₂ Y : Type} [Fintype X] [DecidableEq X] [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [Nonempty Y]

theorem copyEffect_comm (a : (X → Y) → ℝ) {i j : X} (ne : i ≠ j) : copyEffect a i j = copyEffect a j i := by
  refine congrArg (· - _) ((ex_redraw i _).trans (Eq.trans ?_ (ex_redraw j _).symm))
  simp only [update_self, update_comm ne]

variable [AddCommGroup Y]

/-- The constant `c` on the second part, and zero on the first. -/
def shift (c : Y) : X₁ ⊕ X₂ → Y := Sum.elim (fun _ => 0) fun _ => c

/-- The algorithm `a`, with a random constant added to the values of the second part. -/
def shifted (a : (X₁ ⊕ X₂ → Y) → ℝ) (f : X₁ ⊕ X₂ → Y) : ℝ := (unif Y).ex fun c => a (f + shift c)

theorem copyEffect_shifted (a : (X₁ ⊕ X₂ → Y) → ℝ) (i j : X₁ ⊕ X₂) : copyEffect (shifted a) i j =
    ((unif (X₁ ⊕ X₂ → Y)).ex fun f => (unif Y).ex fun c => a (update f j (f i + (shift c j - shift c i)))) -
      (unif _).ex a := by
  have invariant (d : X₁ ⊕ X₂ → Y) (φ : (X₁ ⊕ X₂ → Y) → ℝ) : (unif _).ex (fun f => φ (f + d)) = (unif _).ex φ :=
    ex_unif_equiv (Equiv.addRight d) φ
  unfold copyEffect shifted
  simp only [Law.ex_comm (unif (X₁ ⊕ X₂ → Y)) (unif Y), invariant _ a, Law.ex_const]
  refine congrArg (· - _) (Law.ex_congr _ fun c => ?_)
  generalize (shift c : X₁ ⊕ X₂ → Y) = d
  rw [← invariant d fun f => a (update f j (f i + (d j - d i)))]
  refine Law.ex_congr _ fun f => congrArg a (funext fun k => ?_)
  by_cases h : k = j
  · subst h; simp
  · simp [h]

/-- The effect of the claws is the difference between the effects of all collisions on two algorithms. -/
theorem sum_claws (a : (X₁ ⊕ X₂ → Y) → ℝ) :
    2 * ∑ i, ∑ j, copyEffect a (.inl i) (.inr j) = plantedEffect a - plantedEffect (shifted a) := by
  have parts (b : (X₁ ⊕ X₂ → Y) → ℝ) : plantedEffect b = ∑ i, ∑ j, copyEffect b (.inl i) (.inl j) +
      ∑ i, ∑ j, copyEffect b (.inr i) (.inr j) + 2 * ∑ i, ∑ j, copyEffect b (.inl i) (.inr j) := by
    have all : plantedEffect b = ∑ i, ∑ j, copyEffect b i j := by simp only [plantedEffect, copyEffect, Law.ex_sub]
    have back : ∑ j, ∑ i, copyEffect b (.inr j) (.inl i) = ∑ i, ∑ j, copyEffect b (.inl i) (.inr j) :=
      sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => copyEffect_comm b Sum.inr_ne_inl)
    simp only [all, Fintype.sum_sum_type, sum_add_distrib, back]
    ring
  have first (i j : X₁) : copyEffect (shifted a) (.inl i) (.inl j) = copyEffect a (.inl i) (.inl j) := by
    rw [copyEffect_shifted]; simp [copyEffect, shift, Law.ex_const]
  have second (i j : X₂) : copyEffect (shifted a) (.inr i) (.inr j) = copyEffect a (.inr i) (.inr j) := by
    rw [copyEffect_shifted]; simp [copyEffect, shift, Law.ex_const]
  have hidden (i : X₁) (j : X₂) : copyEffect (shifted a) (.inl i) (.inr j) = 0 := by
    rw [copyEffect_shifted, ex_redraw (.inr j) a, sub_eq_zero]
    simp only [shift, Sum.elim_inl, Sum.elim_inr, sub_zero]
    exact Law.ex_congr _ fun f => ex_unif_equiv (Equiv.addLeft (f (.inl i))) fun y => a (update f (.inr j) y)
  simp only [parts, first, second, hidden, sum_const_zero]
  ring

/-- **Proposition 8.1(a).** -/
theorem claw_bound : ClawBound := by
  intro M₁ M₂ N T S h ℓ _ _ _ p A fits
  have small {a : (Fin M₁ ⊕ Fin M₂ → Fin N) → ℝ} (accepts : Accepts T S a) : |plantedEffect a| ≤ 45 * Υ T S h ℓ ^ 2 :=
    accepts.abs_plantedEffect_le p (by simp) (Fintype.card_fin N).le
  have again : Accepts T S (shifted A.acceptance) :=
    .mix _ fun c => fits.accepts.substitute id fun j y => y + shift c j
  have pairs : (0 : ℝ) < M₁ * M₂ := mul_pos (Nat.cast_pos.2 (NeZero.pos M₁)) (Nat.cast_pos.2 (NeZero.pos M₂))
  have mean : advantage A (plantedClaw _ _ _) (unif _) =
      |(unif (Fin M₁ × Fin M₂)).ex fun q => copyEffect A.acceptance (.inl q.1) (.inr q.2)| := by
    simp only [copyEffect, Law.ex_sub, Law.ex_const]
    rfl
  have total := (abs_sub _ _).trans (add_le_add (small fits.accepts) (small again))
  rw [← sum_claws, abs_mul, abs_two, Υ_sq] at total
  rw [mean, ex_unif, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, abs_div,
    abs_of_pos pairs]
  exact div_le_div_of_nonneg_right (by linarith) pairs.le

end CollisionMemory
