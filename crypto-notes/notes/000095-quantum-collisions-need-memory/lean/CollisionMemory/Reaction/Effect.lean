import CollisionMemory.Reaction.Ranks
import CollisionMemory.Model.Outputs

/-!
# The effect of a collision on an acceptance probability

This is the second half of Lemma 6.17(b). When two positions join one cluster, the mean of the second difference is a
constant times the effect of a collision between them. The identity is exact but for ties between tiers, which are as rare
as we like.
-/

noncomputable section
namespace CollisionMemory.Reaction
open Finset Function
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] {B : ℕ} [NeZero B]

/-- The mean second difference of `a`, summed over the pairs of positions and over the values with their rates. -/
def clusterEffect {Γ : Type} [Fintype Γ] [LinearOrder Γ] [Nonempty Γ] (c : Clusters Γ) (a : (X → Γ) → ℝ) : ℝ :=
  ∑ p : X × X, ∑ y, c.rate y * (unif (X → Γ)).ex (joinDifference p y a)

theorem ex_secondDifference (p : X × X) (a : (X → Y) → ℝ) :
    (unif Y).ex (fun y => (unif (X → Y)).ex (secondDifference p y a)) =
      (unif (X → Y)).ex fun f => a (update f p.2 (f p.1)) - a f := by
  have planted := ex_resample p.1 fun f => a (update f p.2 (f p.1))
  simp only [update_self] at planted
  unfold secondDifference
  simp only [Law.ex_add, Law.ex_sub, Law.ex_const, planted, ex_resample p.1 a, ex_resample p.2 a]
  ring

variable {a : (X → Y) → ℝ}

omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem abs_secondDifference_le (nonneg : ∀ f, 0 ≤ a f) (le_one : ∀ f, a f ≤ 1) (p : X × X) (y : Y) (f : X → Y) :
    |secondDifference p y a f| ≤ 2 := by
  have (f₁ f₂ f₃ : X → Y) : |a f₁ - a f₂ - a f₃ + a f| ≤ 2 :=
    abs_le.2 ⟨by linarith [nonneg f₁, le_one f₂, le_one f₃, nonneg f], by linarith [le_one f₁, nonneg f₂, nonneg f₃, le_one f]⟩
  exact this _ _ _

/-- Unless one of the two positions lies in the tier of the cluster, the tiers alone decide whether they are overwritten. -/
theorem abs_ex_joinDifference_sub_le (nonneg : ∀ f, 0 ≤ a f) (le_one : ∀ f, a f ≤ 1) (p : X × X) (l : Fin (6 * B)) (y : Y) :
    |(unif (X → Rank Y B)).ex (joinDifference p (rank (l, y)) fun r => a (values r)) -
      (l.val / (6 * B) : ℝ) ^ ({p.1, p.2} : Finset X).card * (unif (X → Y)).ex (secondDifference p y a)| ≤ 4 / (6 * B) := by
  have lower := ex_tiers_mem {p.1, p.2} (fun _ => Iio l) (secondDifference p y a)
  rw [prod_const, Fin.card_Iio] at lower
  have tie (j : X) : (unif (X → Rank Y B)).ex (fun r => if tier (r j) = l then 2 else 0) = 2 / (6 * B) := by
    have := ex_tiers_mem {j} (fun _ => {l}) fun _ : X → Y => 2
    simpa only [mem_singleton, forall_eq, prod_singleton, card_singleton, Nat.cast_one, Law.ex_const, one_div_mul_eq_div]
      using this
  rw [← lower, ← Law.ex_sub]
  refine (Law.abs_ex_le _ _).trans ((Law.ex_mono _ (ψ := fun r =>
    (if tier (r p.1) = l then 2 else 0) + if tier (r p.2) = l then 2 else 0) fun r => ?_).trans_eq
      (by rw [Law.ex_add, tie, tie]; ring))
  have decided {r : Rank Y B} (ne : tier r ≠ l) : r < rank (l, y) ↔ tier r < l :=
    ⟨fun lt => (lt_or_gt_of_ne ne).resolve_right fun gt =>
      lt_asymm lt (by simpa [tier] using rank_lt_rank gt y (rank.symm r).2), (lt_rank_of_tier_lt · y)⟩
  have bound := abs_secondDifference_le nonneg le_one p y (values r)
  simp only [joinDifference_values, forall_mem_insert, mem_singleton, forall_eq, mem_Iio]
  by_cases ties : tier (r p.1) = l ∨ tier (r p.2) = l
  · refine le_trans (b := 2) (by split_ifs <;> simp [bound]) ?_
    rcases ties with tie | tie <;> rw [ite_eq_left tie] <;> split_ifs <;> norm_num
  · rw [not_or] at ties
    simp [decided ties.1, decided ties.2, ties.1, ties.2]

/-- The same with the rate of the cluster, which hardly depends on its value. -/
theorem abs_rate_mul_sub_le (nonneg : ∀ f, 0 ≤ a f) (le_one : ∀ f, a f ≤ 1) (p : X × X) (l : Fin (6 * B)) (y : Y) :
    |(tiers Y B).rate (rank (l, y)) * (unif (X → Rank Y B)).ex (joinDifference p (rank (l, y)) fun r => a (values r)) -
      tierRate l / Fintype.card Y *
        ((l.val / (6 * B) : ℝ) ^ ({p.1, p.2} : Finset X).card * (unif (X → Y)).ex (secondDifference p y a))| ≤
      16 / 75 / (B ^ 2 * Fintype.card Y) := by
  have B_pos : (0 : ℝ) < B := by exact_mod_cast NeZero.pos B
  have N_pos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  rcases lt_or_ge l.val (5 * B) with low | high
  · simp only [rate_of_low low, tierRate, ite_eq_right (not_le.2 low), zero_div, zero_mul, sub_zero, abs_zero]
    positivity
  have high' : (5 * B : ℝ) ≤ l.val := by exact_mod_cast high
  have l_pos : (0 : ℝ) < l.val := by linarith
  have product {ν ν' x x' δ m η : ℝ} (h₀ : 0 ≤ ν') (h₁ : ν' ≤ ν) (h₂ : ν - ν' ≤ δ) (h₃ : ν' ≤ m) (h₄ : |x| ≤ 2)
      (h₅ : |x - x'| ≤ η) : |ν * x - ν' * x'| ≤ δ * 2 + m * η := by
    rw [show ν * x - ν' * x' = (ν - ν') * x + ν' * (x - x') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h₀, abs_of_nonneg (sub_nonneg.2 h₁)]
    exact add_le_add (mul_le_mul h₂ h₄ (abs_nonneg _) (by linarith)) (mul_le_mul h₃ h₅ (abs_nonneg _) (by linarith))
  refine (product (δ := 1 / (5 * B * (5 * B) * Fintype.card Y)) (m := 1 / (5 * B) / Fintype.card Y)
    (div_nonneg (tierRate_nonneg l) N_pos.le) (tierRate_le l y) ?_ ?_ (Law.abs_ex_le_const _ fun r => ?_)
    (abs_ex_joinDifference_sub_le nonneg le_one p l y)).trans_eq (by field_simp; norm_num)
  · calc _ ≤ 1 / (l.val * Fintype.card Y) - tierRate l / Fintype.card Y := sub_le_sub_right (rate_le l y) _
      _ = 1 / (l.val * (l.val + 1) * Fintype.card Y) := by rw [tierRate, ite_eq_left high]; field_simp; ring
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul high' (by linarith) (by positivity) l_pos.le) N_pos.le)
  · rw [tierRate, ite_eq_left high]
    exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by linarith)) N_pos.le
  · rw [joinDifference_values]
    split_ifs
    · exact abs_secondDifference_le nonneg le_one p y _
    · simp

/-- **The dial sees a constant fraction of the effect of a collision.** -/
theorem abs_clusterEffect_sub_le (nonneg : ∀ f, 0 ≤ a f) (le_one : ∀ f, a f ≤ 1) :
    |clusterEffect (tiers Y B) (fun r => a (values r)) - visible B * plantedEffect a| ≤ 2 * Fintype.card X ^ 2 / B := by
  have B_pos : (0 : ℝ) < B := by exact_mod_cast NeZero.pos B
  have N_pos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have ideal : visible B * plantedEffect a = ∑ p : X × X, ∑ z : Fin (6 * B) × Y, tierRate z.1 / Fintype.card Y *
      ((z.1.val / (6 * B) : ℝ) ^ ({p.1, p.2} : Finset X).card * (unif (X → Y)).ex (secondDifference p z.2 a)) := by
    rw [plantedEffect, ← Fintype.sum_prod_type', mul_sum]
    refine sum_congr rfl fun p _ => ?_
    calc _ = (∑ l : Fin (6 * B), tierRate l * (l.val / (6 * B) : ℝ) ^ ({p.1, p.2} : Finset X).card) *
            (unif (X → Y)).ex fun f => a (update f p.2 (f p.1)) - a f := by
          by_cases eq : p.1 = p.2
          · simp [eq, Law.ex_const]
          · rw [card_pair eq, visible]
      _ = _ := by
          rw [← ex_secondDifference, ex_unif Y, sum_div, sum_mul_sum, Fintype.sum_prod_type]
          exact sum_congr rfl fun l _ => sum_congr rfl fun y _ => by ring
  rw [ideal, clusterEffect, ← sum_sub_distrib]
  simp only [← (rank (Y := Y) (B := B)).sum_comp, ← sum_sub_distrib]
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun z _ => abs_rate_mul_sub_le nonneg le_one p z.1 z.2))).trans ?_
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  calc _ = (32 / 25 * Fintype.card X ^ 2 / B : ℝ) := by push_cast; field_simp; ring
    _ ≤ _ := by gcongr; norm_num

end CollisionMemory.Reaction
