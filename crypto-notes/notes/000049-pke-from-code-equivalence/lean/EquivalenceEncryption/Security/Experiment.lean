import EquivalenceEncryption.Definitions.Security
import Shared.Probability.Basic

/-! # The IND-CPA experiment, for any scheme -/

noncomputable section
namespace EquivalenceEncryption
variable {PK SK C : Type} {S : Strategy C} {enc enc' : List Bool → Law C} {δ δ' : ℝ}

/-- The outcome of an experiment counts as `+1` if the attacker wins, and as `-1` if it loses. -/
def score (won : Bool) : ℤ := if won then 1 else -1

theorem abs_score (won : Bool) : |(score won : ℝ)| ≤ 1 := by cases won <;> simp [score]

/-- The mean outcome, which the paper calls `g`. The advantage is its absolute value. -/
def edge (outcome : Law Bool) : ℝ := outcome.ex fun won => score won

theorem edge_eq (outcome : Law Bool) : edge outcome = 2 * outcome.pr (· = true) - 1 := by
  have split := outcome.ex_ite (· = true) 1 (-1)
  exact (outcome.ex_congr fun won => by cases won <;> simp [score]).trans (split.trans (by ring))

theorem cpaAdvantage_eq (gen : Law (PK × SK)) (enc : PK → List Bool → Law C) (A : PK → Strategy C) :
    cpaAdvantage gen enc A = |gen.ex fun key => edge (wins (A key.1) (enc key.1))| := congrArg abs (edge_eq _).symm

/-- The edge is how much more often the attacker guesses 1 for its second message than for its first. -/
theorem edge_wins (S : Strategy C) (enc : List Bool → Law C) : edge (wins S enc) =
    S.ex fun x => ((enc x.1.val.2).bind x.2).pr (· = true) - ((enc x.1.val.1).bind x.2).pr (· = true) := by
  have right (μ : Law Bool) : edge (μ.map fun g => decide (g = true)) = edge μ := by simp
  have wrong (μ : Law Bool) : edge (μ.map fun g => decide (g = false)) = -edge μ :=
    (μ.ex_congr fun g => by cases g <;> simp [score]).trans (μ.ex_neg _)
  refine S.ex_congr fun x => (ex_unif_bool _).trans ?_
  change (edge (((enc x.1.val.1).bind x.2).map fun g => decide (g = false)) +
    edge (((enc x.1.val.2).bind x.2).map fun g => decide (g = true))) / 2 = _
  rw [right, wrong, edge_eq, edge_eq]
  ring

/-- If a ciphertext shows only the length of the message, the attacker can only guess. -/
theorem edge_wins_eq_zero (erased : ∀ m m', m.length = m'.length → enc m = enc m') : edge (wins S enc) = 0 :=
  (edge_wins S enc).trans ((S.ex_congr fun x => by rw [erased _ _ x.1.property, sub_self]).trans (S.ex_const 0))

theorem close_wins (h : ∀ x ∈ S.support, ∀ m, m.length = x.1.val.1.length → Close δ (enc m) (enc' m)) :
    Close δ (wins S enc) (wins S enc') :=
  .bind_support S fun x hx => .bind _ fun b => (h x hx _ (by cases b <;> simp [x.1.property])).bind_left _

theorem abs_cpaAdvantage_sub_le {gen gen' : Law (PK × SK)} {enc enc' : PK → List Bool → Law C} {A : PK → Strategy C}
    (keys : Close δ gen gen') (runs : ∀ pk, Close δ' (wins (A pk) (enc pk)) (wins (A pk) (enc' pk))) :
    |cpaAdvantage gen enc A - cpaAdvantage gen' enc' A| ≤ 2 * (δ + δ') := by
  have close := abs_le.1 (keys.bind_bind (fun key => runs key.1) (· = true))
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_le.2 ⟨by linarith [close.1], by linarith [close.2]⟩)

end EquivalenceEncryption
