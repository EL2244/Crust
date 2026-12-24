import Shared.Probability.Entropy.Mixtures

/-!
# Conditionally independent copies

The main tool of the proof is standard for entropy inequalities: draw a second copy of a random variable that agrees with
the first in some respects, and is otherwise independent of it.
-/

noncomputable section

namespace RandomShortening

variable {α β : Type} (ζ : Law α) (Q : α → β)

/-- Two samples of `ζ` that have the same value of `Q`, and are independent given that value. -/
def copies : Law (α × α) := ζ.bind fun a => (ζ.cond (Q · = Q a)).map (a, ·)

theorem copies_map_fst : (copies ζ Q).map Prod.fst = ζ := Law.ext' fun φ => by simp [copies]

theorem copies_map_snd : (copies ζ Q).map Prod.snd = ζ := ζ.map_bind_cond Q

variable {ζ Q} in
theorem eq_of_mem_copies {w : α × α} (h : w ∈ (copies ζ Q).support) : Q w.1 = Q w.2 := by
  obtain ⟨a, ha, h⟩ := Law.mem_support_bind.1 h
  obtain ⟨b, hb, rfl⟩ := Law.mem_support_map.1 h
  exact ((Law.mem_support_cond (Law.pr_fiber_pos Q ha)).1 hb).2.symm

theorem entropy_copies : (copies ζ Q).entropy = 2 * ζ.entropy - (ζ.map Q).entropy := by
  have given : ζ.ex (fun a => (ζ.cond (Q · = Q a)).entropy) = ζ.condEntropy id Q := (ζ.condEntropy_eq_ex id Q).symm
  rw [copies, Law.entropy_bind_pair, given, Law.condEntropy,
    ζ.entropy_map_of_injective (f := fun a => (id a, Q a)) fun _ _ e => (Prod.mk.inj e).1]
  ring

/-- Except where `Q` has a rare value, the copies are at most `2 ^ k` times as likely as two independent samples. -/
theorem pr_copies_le (E : α × α → Prop) {k : ℕ} (pos : 0 < k) :
    (copies ζ Q).pr E ≤ (ζ.map Q).entropy / k + 2 ^ k * (ζ.prod ζ).pr fun w => Q w.2 = Q w.1 ∧ E w := by
  rw [copies, Law.pr_bind, Law.entropy_map_eq_ex, Law.pr_prod, ← Law.ex_div_const, ← Law.ex_const_mul, ← Law.ex_add]
  refine ζ.ex_mono_support fun a ha => ?_
  have likely := Law.pr_fiber_pos Q ha
  have k_pos : (0 : ℝ) < k := by exact_mod_cast pos
  rw [Law.pr_map, ← Law.pr_mul_pr_cond, ← mul_assoc]
  rcases le_total (k : ℝ) (-Real.logb 2 (ζ.pr (Q · = Q a))) with rare | common
  · exact le_add_of_le_of_nonneg ((Law.pr_le_one _ _).trans ((one_le_div k_pos).2 rare))
      (mul_nonneg (by positivity) (Law.pr_nonneg _ _))
  · refine le_add_of_nonneg_of_le (div_nonneg ?_ k_pos.le) (le_mul_of_one_le_left (Law.pr_nonneg _ _) ?_)
    · exact neg_nonneg.2 (Real.logb_nonpos one_lt_two likely.le (Law.pr_le_one _ _))
    · rw [← Real.logb_inv, Real.logb_le_iff_le_pow one_lt_two (inv_pos.2 likely)] at common
      exact (inv_mul_cancel₀ likely.ne').ge.trans (mul_le_mul_of_nonneg_right common likely.le)

end RandomShortening
