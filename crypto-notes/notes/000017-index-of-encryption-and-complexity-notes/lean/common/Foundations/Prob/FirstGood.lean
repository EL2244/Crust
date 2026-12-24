import Foundations.Prob.Part

/-! Using the first of several independent trials that passes a test. -/

noncomputable section

namespace Pke

variable {Ω Y : Type} [Finite Ω] [Nonempty Ω] {t : ℕ} {ok : Ω → Prop} {val : Ω → Y} {y : Y} {p η : ℝ}

/-- The value taken from the first passing trial can be wrong only when all trials fail the test or one of
them passes with a wrong value. -/
theorem pr_first_ne_le {ψ : (Fin t → Ω) → Y} (first : ∀ ω j, ok (ω j) → (∀ l < j, ¬ok (ω l)) → ψ ω = val (ω j))
    (often : p ≤ (unif Ω).pr ok) (wrong : ((unif Ω).pr fun ω => ok ω ∧ val ω ≠ y) ≤ η) :
    ((unif (Fin t → Ω)).pr fun ω => ψ ω ≠ y) ≤ (1 - p) ^ t + t * η := by
  have none : ((unif (Fin t → Ω)).pr fun ω => ∀ j, ¬ok (ω j)) ≤ (1 - p) ^ t := by
    rw [pr_unif_forall fun ω => ¬ok ω, Fintype.card_fin]
    exact pow_le_pow_left₀ (Law.pr_nonneg ..) (by linarith [(unif Ω).pr_not ok]) t
  have some := (unif (Fin t → Ω)).pr_exists_le_card_mul_const (E := fun j ω => ok (ω j) ∧ val (ω j) ≠ y) fun j =>
    (congrArg (·.pr fun ω => ok ω ∧ val ω ≠ y) (law_apply (K := fun _ => Ω) j)).trans_le wrong
  rw [Fintype.card_fin] at some
  refine (Law.pr_mono _ fun ω ne => or_iff_not_imp_left.2 fun pass => ?_).trans
    ((Law.pr_or_le _ _ _).trans (add_le_add none some))
  obtain ⟨j, hj, least⟩ := wellFounded_lt.has_min {j | ok (ω j)} (by simpa [Set.Nonempty] using pass)
  exact ⟨j, hj, first ω j hj (fun l hl pass => least l pass hl) ▸ ne⟩

/-- Among `3 n` trials, each passing with probability `1 / n`, none passes with probability at most `1 / 8`. -/
theorem one_sub_one_div_pow_le {n : ℕ} (pos : 0 < n) : (1 - 1 / n : ℝ) ^ (3 * n) ≤ 1 / 8 := by
  have e : (1 : ℝ) / n = 3 / (3 * n : ℕ) := by
    push_cast
    field_simp
  rw [e]
  refine (Real.one_sub_div_pow_le_exp_neg (t := 3) (by exact_mod_cast (by omega : 3 ≤ 3 * n))).trans ?_
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_trans (by norm_num) (Real.quadratic_le_exp_of_nonneg (by norm_num)))

end Pke
