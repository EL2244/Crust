import Shared.Probability.Concentration.Hoeffding

/-! # Nearly all products of basis vectors are typical -/

noncomputable section

namespace RandomizedEncodings.Junk

open Finset

/-- Hoeffding's inequality, as a count. Let a fraction `p` of the letters be good at each place. If every word with a
fraction of good letters within `ε` of `p` is typical, then the other words are a fraction of at most `2 / 2 ^ t`. -/
theorem card_atypical_le {α : Type} [Fintype α] [Nonempty α] {a t : ℕ} {p ε : ℝ} (good : Fin a → α → Prop)
    [∀ l x, Decidable (good l x)] (Typical : (Fin a → α) → Prop) [DecidablePred Typical]
    (hp : ∀ l, (#{x | good l x} : ℝ) / Fintype.card α = p) (hε : 0 ≤ ε) (ht : t ≤ 2 * a * ε ^ 2)
    (h : ∀ x : Fin a → α, a * (p - ε) < #{l | good l (x l)} → #{l | good l (x l)} < a * (p + ε) → Typical x) :
    (#{x | ¬Typical x} : ℝ) ≤ 2 / 2 ^ t * Fintype.card α ^ a := by
  have hpr (l : Fin a) : (unif α).pr (good l) = p := (pr_unif α (good l)).trans (hp l)
  have upper := Law.hoeffding_count_upper (fun _ : Fin a => unif α) univ good (fun l _ => (hpr l).le) hε
  have lower := Law.hoeffding_count_lower (fun _ : Fin a => unif α) univ good (fun l _ => (hpr l).ge) hε
  rw [← unif_pi, card_univ, Fintype.card_fin] at upper lower
  have tail : Real.exp (-(2 * a * ε ^ 2)) ≤ 1 / 2 ^ t := by
    grw [← ht, Real.exp_neg, one_div, ← Real.exp_one_pow, Real.exp_one_gt_two]
  have either : ((unif (Fin a → α)).pr fun x => ¬Typical x) ≤ 1 / 2 ^ t + 1 / 2 ^ t := by
    refine le_trans (le_trans (Law.pr_mono _ fun x hx => ?_) (Law.pr_or_le _ _ _))
      (add_le_add (lower.trans tail) (upper.trans tail))
    by_contra hx'
    rw [not_or, not_le, not_le] at hx'
    exact hx (h x hx'.1 hx'.2)
  rw [pr_unif, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at either
  refine either.trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_fin]
  push_cast
  ring

end RandomizedEncodings.Junk
