import ShortCollisions.Selection.Selectors

/-!
# Images are almost targets

An inverter is almost a selector. It is not quite one, because targets are independent of the oracle and images are not. But the
image of a point that was not queried offline can be replaced by an independent value, and the inverter is unlikely to notice: it
would have to query that very point.
-/

noncomputable section
namespace ShortCollisions.Inversion
open Fintype

variable {X V ι : Type}

open Classical in
/-- The modified challenge: the images of those points of `a` that lie in `U`, and the targets `w` in place of the others. -/
def mix (U : X → Prop) (F : X → V) (a : ι → X) (w : ι → V) (i : ι) : V := if U (a i) then F (a i) else w i

open Classical in
/-- The function for which the modified challenge is the true one. -/
def overwrite (U : X → Prop) (F : X → V) (a : ι → X) (w : ι → V) (x : X) : V :=
  if U x then F x else Function.extend a w F x

theorem overwrite_point (U : X → Prop) (F : X → V) {a : ι → X} (inj : a.Injective) (w : ι → V) (i : ι) :
    overwrite U F a w (a i) = mix U F a w i := by
  rw [overwrite, inj.extend_apply, mix]

theorem overwrite_other {U : X → Prop} (F : X → V) {a : ι → X} (w : ι → V) {x : X} (h : ¬(¬U x ∧ ∃ i, a i = x)) :
    overwrite U F a w x = F x := by
  classical
  exact ite_eq_left_iff.2 fun new => Function.extend_apply' _ _ _ fun point => h ⟨new, point⟩

variable [Fintype X] [Fintype V] [Nonempty V] [Fintype ι] {S T : ℕ} {L : ℝ}

/-- Overwriting entries that were not queried offline does not change the law of the oracle. -/
theorem ex_overwrite (off : Offline (randomFunction X V) S T L) {a : ι → X} (inj : a.Injective) (φ : (X → V) → ℝ) :
    (off.law.ex fun F => (unif (ι → V)).ex fun w => φ (overwrite (off.runs.Reveals F) F a w)) = off.law.ex φ := by
  classical
  have same (F w) : off.runs.Same F (overwrite (off.runs.Reveals F) F a w) := fun j =>
    overwrite_other F w fun h => h.1 ⟨j, .refl _ _⟩
  -- Exchanging the old values with the new ones is an involution.
  let swap (p : (X → V) × (ι → V)) : (X → V) × (ι → V) :=
    (overwrite (off.runs.Reveals p.1) p.1 a p.2, fun i => if off.runs.Reveals p.1 (a i) then p.2 i else p.1 (a i))
  have twice (p) : swap (swap p) = p := by
    obtain ⟨F, w⟩ := p
    simp only [swap, funext fun x => propext ((same F w).reveals_iff x)]
    refine Prod.ext (funext fun x => ?_) (funext fun i => ?_)
    · by_cases h : ¬off.runs.Reveals F x ∧ ∃ i, a i = x
      · obtain ⟨h, i, rfl⟩ := h
        simp only [overwrite_point _ _ inj, mix, ite_eq_right h]
      · simp only [overwrite_other _ _ h]
    · by_cases h : off.runs.Reveals F (a i) <;> simp [h, overwrite_point _ _ inj, mix]
  have moved := ex_unif_equiv ⟨swap, swap, twice, twice⟩ fun p => ind (off.Lucky p.1) * φ p.1
  simp only [ex_unif_pair, Equiv.coe_fn_mk, swap, fun F w => off.determined _ _ (same F w), Law.ex_const, Law.ex_const_mul] at moved
  rw [off.ex_law, off.ex_law, moved]

variable [Nonempty X]

open Classical in
/-- One point and its target, drawn again. -/
theorem ex_mix_resample (U : X → Prop) (F : X → V) (i : ι) (φ : X → V → (ι → V) → ℝ) :
    ((unif (ι → X)).ex fun a => (unif (ι → V)).ex fun w => φ (a i) (w i) (mix U F a w)) =
      (unif (ι → X)).ex fun a => (unif (ι → V)).ex fun w => (unif X).ex fun x => (unif V).ex fun v =>
        φ x v (Function.update (mix U F a w) i (if U x then F x else v)) := by
  rw [unif_fun ι X, unif_fun ι V, Law.ex_pi_update _ i]
  refine Law.ex_congr _ fun a => (Law.ex_congr _ fun x => ?_).trans (Law.ex_comm _ _ _)
  rw [Law.ex_pi_update _ i]
  refine Law.ex_congr _ fun w => Law.ex_congr _ fun v => ?_
  rw [Function.update_self, Function.update_self]
  exact congrArg _ (funext fun j => by by_cases h : j = i <;> simp [mix, h])

theorem count_asks_le {α : Type} {X V : Type} [Fintype X] (A : Strategy X V α) (F : X → V) (T : ℕ) : count (A.Asks F T) ≤ T :=
  (count_le_card_of_surj (fun t : Fin T => A.query F t) fun _ ⟨t, lt, e⟩ => ⟨⟨t, lt⟩, e.symm⟩).trans (by simp)

/-- The modified challenge says nothing about the points whose images were replaced. -/
theorem pr_noticed_le (sel : Selector X V ι) (U : X → Prop) (F : X → V) :
    ((unif (ι → X)).ex fun a => (unif (ι → V)).pr fun w => ∃ i, ¬U (a i) ∧ (sel (mix U F a w)).Asks F T (a i)) ≤
      card ι * (T / card X) := by
  classical
  refine (Law.ex_mono _ fun a => Law.pr_exists_le _ _).trans ?_
  rw [Law.ex_sum]
  refine (Finset.sum_le_sum (g := fun _ => (T / card X : ℝ)) fun i _ => ?_).trans (by simp)
  refine (ex_mix_resample U F i fun x _ y => ind (¬U x ∧ (sel y).Asks F T x)).le.trans
    (Law.ex_le_const _ fun a => Law.ex_le_const _ fun w => (Law.ex_comm _ _ _).le.trans (Law.ex_le_const _ fun v => ?_))
  refine ((unif X).pr_mono (E' := (sel (Function.update (mix U F a w) i v)).Asks F T) fun x h => ?_).trans ?_
  · simpa only [ite_eq_right h.1] using h.2
  · rw [pr_unif_eq_count]
    exact div_le_div_of_nonneg_right (count_asks_le _ F T) (Nat.cast_nonneg _)

/-- **Independent targets.** The inverter does as well on the modified challenge, unless it queries a replaced point or two of the
points are equal. -/
theorem images_to_targets (off : Offline (randomFunction X V) S T L) (sel : Selector X V ι) :
    (off.law.ex fun F => (unif (ι → X)).pr fun a => (sel fun i => F (a i)).result F T ≠ none) ≤
      (off.law.ex fun F => (unif (ι → X)).ex fun a => (unif (ι → V)).pr fun w =>
        (sel (mix (off.runs.Reveals F) F a w)).result F T ≠ none) + card ι * (T / card X) + card ι ^ 2 / card X := by
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (off.law.ex_le_const fun F => pr_noticed_le sel (off.runs.Reveals F) F))
    pr_not_injective)
  simp only [← ex_ind (unif (ι → X)), Law.ex_comm off.law (unif (ι → X))]
  rw [← Law.ex_add, ← Law.ex_add]
  refine Law.ex_mono _ fun a => ?_
  rw [← Law.ex_add]
  by_cases inj : a.Injective
  · rw [ind_of_not (not_not.2 inj), add_zero, ← ex_overwrite off inj]
    refine Law.ex_mono _ fun F => (unif (ι → V)).pr_le_add fun w won => or_iff_not_imp_right.2 fun unnoticed => ?_
    simp only [overwrite_point _ _ inj] at won
    rwa [Strategy.result_eq (O := F) (Strategy.view_eq_iff_asks.2 fun x asked => overwrite_other F w ?_)] at won
    rintro ⟨new, i, rfl⟩
    exact unnoticed ⟨i, new, asked⟩
  · rw [ind_of inj]
    exact le_add_of_nonneg_of_le (Law.ex_nonneg _ _ fun _ => add_nonneg (Law.pr_nonneg _ _) (Law.pr_nonneg _ _))
      (Law.ex_le_const _ fun _ => ind_le_one _)

end ShortCollisions.Inversion
