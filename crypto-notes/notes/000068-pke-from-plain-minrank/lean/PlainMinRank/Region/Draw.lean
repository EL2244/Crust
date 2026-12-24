import PlainMinRank.Rules.SameLaw

/-! # Matching one chosen sample in two experiments -/

namespace PlainMinRank
open Lean Meta Elab Tactic

theorem ex_unif_shift {G : Type} [AddCommGroup G] [Finite G] {f g : G → ℝ} (c : G) (h : ∀ u, f (u + c) = g u) :
    (unif G).ex f = (unif G).ex g := (ex_unif_comp (law_add_right c) f).symm.trans (Law.ex_congr _ h)

/-- Moves the sample with the law `μ` to the front, on both sides of an equation between iterated expectations. -/
elab "pull_sample " μ:term : tactic => withMainContext do
  let μ ← instantiateMVars (← elabTerm μ none)
  liftMetaTactic fun g => do
    let some (_, lhs, rhs) := (← Core.betaReduce (← instantiateMVars (← g.getType))).consumeMData.eq? | failure
    let some (f, left) ← pullExpectation μ lhs | throwError "no sample of {μ} on the left of {g}"
    let some (f', right) ← pullExpectation μ rhs | throwError "no sample of {μ} on the right of {g}"
    let rest ← mkFreshExprSyntheticOpaqueMVar (← mkEq (← mkAppM ``Law.ex #[μ, f]) (← mkAppM ``Law.ex #[μ, f']))
    g.assign (← mkEqTrans left (← mkEqTrans rest (← mkEqSymm right)))
    return [rest.mvarId!]

/-- Gives both experiments the same sample `x` of `μ`. -/
macro "draw " x:rintroPat " from " μ:term : tactic => `(tactic| (pull_sample $μ; apply Law.ex_congr; rintro $x))

/-- Gives the uniform sample `x` to the experiment on the right, and `x + c` to the one on the left. -/
macro "draw " x:rintroPat " from " μ:term:max " adding " c:term : tactic =>
  `(tactic| (pull_sample $μ; refine ex_unif_shift $c ?_; rintro $x))

end PlainMinRank
