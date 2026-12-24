import RefutingSat.Dense.Tests.Trees

/-!
# Few trees use a wrong equation (Lemma 10.6(a))

The equations of a tree add up to `x a + x(S) + x(S')`. This sum can only be wrong if one of the equations is. The
neighbors of a uniform variable are nearly uniform, so the equation at each node is a nearly uniform one of its layer.
-/

noncomputable section
namespace RefutingSat.Dense.Trees
open Complexity Finset

variable {V J P I T : Type} [Fintype I] [Fintype T] (W : Trees V J P I T)

/-- The number of trees whose sum `x` violates. For `c = 0` the right sides are set to 0. -/
def wrong (H : P → Layer V J) (c : F2) (x : V → F2) (a : V) (S : I → V) : ℝ :=
  ∑ t, indicator (W.Fits H a S t ∧ x a + ∑ i, x (S i) + ∑ i, x (W.next H a S t i) ≠ c * W.parity H a t)

variable [Fintype J]

/-- A leaf is wrong only if its equation is. -/
theorem wrong_leaf_le (D : ℕ) (H : Unit → Layer V J) (c : F2) (x : V → F2) (a : V) (S : Fin D → V) :
    (leaf V J D).wrong H c x a S ≤ ∑ j, (∑ i, ∑ third, indicator (S i = neighbor third (H () (a, j)))) *
      indicator (x a + x (H () (a, j)).1 + x (H () (a, j)).2.1 ≠ c * (H () (a, j)).2.2) := by
  have replace (i u) : ∑ k, x (S k) + ∑ k, x (Function.update S i u k) = x (S i) + x u := by
    rw [← sum_add_distrib, Fintype.sum_eq_single i fun k ne => by
      rw [Function.update_of_ne ne, CharTwo.add_self_eq_zero], Function.update_self]
  simp only [wrong, Fintype.sum_prod_type, sum_mul, ← indicator_and, leaf, add_assoc, replace]
  refine sum_le_sum fun j _ => sum_le_sum fun i _ => sum_le_sum fun third _ =>
    indicator_mono fun ⟨fits, ne⟩ => ⟨fits, ?_⟩
  rw [fits] at ne
  cases third
  · exact ne
  · rwa [add_comm (x (H () (a, j)).1)]

/-- A tree is wrong only if the equation at its root is wrong, or one of its two subtrees. -/
theorem wrong_join_le (H : Option (P ⊕ P) → Layer V J) (c : F2) (x : V → F2) (a : V) (S₀ S₁ : I → V) :
    W.join.wrong H c x a (Sum.elim S₀ S₁) ≤ ∑ j, (fun e : V × V × F2 =>
      indicator (x a + x e.1 + x e.2.1 ≠ c * e.2.2) * (W.count (left H) e.1 S₀ * W.count (right H) e.2.1 S₁) +
        (W.wrong (left H) c x e.1 S₀ * W.count (right H) e.2.1 S₁ +
          W.count (left H) e.1 S₀ * W.wrong (right H) c x e.2.1 S₁)) (H none (a, j)) := by
  have cancel : ∀ a b c s₀ s₁ t₀ t₁ : F2, a + (s₀ + s₁) + (t₀ + t₁) = a + b + c + (b + s₀ + t₀) + (c + s₁ + t₁) := by
    decide +kernel
  simp only [wrong, count, sum_mul_sum]
  simp only [mul_sum, ← sum_add_distrib (M := ℝ), ← indicator_and, Fintype.sum_prod_type]
  refine sum_le_sum fun j _ => sum_le_sum fun t₀ _ => sum_le_sum fun t₁ _ =>
    (indicator_mono ?_).trans ((indicator_or_le _ _).trans (add_le_add le_rfl (indicator_or_le _ _)))
  rintro ⟨⟨fits₀, fits₁⟩, ne⟩
  by_contra none
  simp only [not_or] at none
  have root := not_not.1 fun h => none.1 ⟨h, fits₀, fits₁⟩
  have first := not_not.1 fun h => none.2.1 ⟨⟨fits₀, h⟩, fits₁⟩
  have second := not_not.1 fun h => none.2.2 ⟨fits₀, fits₁, h⟩
  refine ne ?_
  simp only [join, Fintype.sum_sum_type, mul_add]
  rw [← root, ← first, ← second]
  exact cancel ..

variable [Fintype V] [Nonempty V] [Nonempty J] [Fintype P]

/-- If the layers expand, then the share of wrong trees is at most about the sum of their shares of wrong equations. -/
def Absorbs (μ : ℝ) : Prop :=
  ∀ γ, 0 ≤ γ → ∀ H : P → Layer V J, (∀ p third, (H p).Mixes γ third) → ∀ c x,
    ((unif V).ex fun a => (unif (I → V)).ex fun S => W.wrong H c x a S) ≤ μ * ∑ p, ((H p).error c x + 2 * γ)

theorem absorbs_leaf (D : ℕ) : (leaf V J D).Absorbs (Fintype.card J * (2 * D / Fintype.card V)) := by
  intro γ nonneg H _ c x
  refine (Law.ex_mono _ fun a => Law.ex_mono _ fun S => wrong_leaf_le D H c x a S).trans ?_
  rw [Fintype.sum_unique]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
  simp only [Law.ex_sum _ (univ : Finset (Fin D)), Law.ex_sum _ (univ : Finset Bool), Law.ex_sum (unif (Fin D → V)),
    Law.ex_mul_const, ex_slot_eq, sum_const, card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  simp only [sum_eq_card_mul_ex_unif (Ω := J), Law.ex_const_mul, Layer.error]
  push_cast
  ring

variable {W} in
theorem Absorbs.join {μ : ℝ} (h : W.Absorbs μ) (mean : W.HasMean μ) (nonneg : 0 ≤ μ) :
    W.join.Absorbs (Fintype.card J * μ ^ 2) := by
  intro γ γ_nonneg H mixes c x
  have subtree (third) (G : P → Layer V J) (hG : ∀ p third, (G p).Mixes γ third) :=
    ((mixes none third).ex_le γ_nonneg (f := fun b => (unif (I → V)).ex fun S => W.wrong G c x b S)
      (fun b => Law.ex_nonneg _ _ fun _ => sum_nonneg fun _ _ => indicator_nonneg _)
      fun b => (Law.ex_mono _ fun S => sum_le_sum fun _ _ => indicator_mono And.left).trans_eq (mean G b)).trans
        (add_le_add (h γ γ_nonneg G hG c x) le_rfl)
  have both := mul_le_mul_of_nonneg_left
    (add_le_add (subtree false (left H) fun _ => mixes _) (subtree true (right H) fun _ => mixes _))
    (mul_nonneg (Nat.cast_nonneg (Fintype.card J)) nonneg)
  simp only [ex_halves]
  refine (Law.ex_mono _ fun a => Law.ex_mono _ fun S₀ => Law.ex_mono _ fun S₁ => wrong_join_le W H c x a S₀ S₁).trans ?_
  simp only [Law.ex_sum (unif (I → V)), Law.ex_add, Law.ex_const_mul, Law.ex_mul_const, mean _ _]
  simp only [sum_eq_card_mul_ex_unif (Ω := J), Law.ex_add, Law.ex_const_mul, Law.ex_mul_const]
  rw [Fintype.sum_option, Fintype.sum_sum_type, Layer.error]
  simp only [neighbor, Bool.cond_true, Bool.cond_false, left, right] at both
  linarith

end RefutingSat.Dense.Trees
