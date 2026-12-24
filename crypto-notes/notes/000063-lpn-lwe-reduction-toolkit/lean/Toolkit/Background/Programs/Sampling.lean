import Toolkit.Background.Probability.Conditioning
import Toolkit.Background.Programs.Rules
/-! Drawing from any finite distribution with biased coins. -/
namespace Toolkit
open Classical Law
variable {α : Type} {B : Operations} {c : ℕ}

/-- Any distribution carried by a set `s` is drawn with one biased coin for each point of `s`. -/
theorem draw_table [Layout α] (h : ∀ p, Draws B (coin p) c) (s : Finset α) (μ : Law α)
    (hs : μ.support ⊆ s) : Draws B μ (s.card * (c + 3 * cells α + 5)) := by
  induction s using Finset.induction_on generalizing μ with
  | empty => exact absurd (μ.support_nonempty.mono hs) Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, add_mul]
    rcases (μ.pr_nonneg (· ≠ a)).eq_or_lt with zero | pos
    · refine ((Program.const a).le (by omega)).congr fun _ => Law.ext' fun f => ?_
      exact (μ.ex_congr_support fun x hx => congrArg f (of_not_not (pr_eq_zero_iff.1 zero.symm x hx))).trans (μ.ex_const _)
    -- One coin decides between `a` and a draw from the other points.
    have others := ih (μ.cond (· ≠ a)) fun x hx =>
      have ⟨drawn, other⟩ := (mem_support_cond pos).1 hx
      (Finset.mem_insert.1 (hs drawn)).resolve_left other
    refine ((Program.bind (g := fun _ b => if b = true then μ.cond (· ≠ a) else pure a) (h (μ.pr (· ≠ a)))
      (Program.ite (Computes.decideTrue Computes.id.snd) (Program.draw others) Computes.const)).le (by omega)).congr
        fun _ => Law.ext' fun f => ?_
    rw [ex_bind', ex_coin pos.le (pr_le_one _ _), ite_eq_left rfl, ite_eq_right (by simp), pr_mul_ex_cond, ex_pure', ← pr_not, pr,
      ← ex_mul_const, ← ex_add]
    exact μ.ex_congr fun x => by by_cases e : x = a <;> simp [e]

end Toolkit
