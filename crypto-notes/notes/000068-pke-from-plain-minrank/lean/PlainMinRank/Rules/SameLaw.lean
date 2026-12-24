import Shared.Probability.Basic

/-! # A tactic for experiments that draw the same independent samples in a different order -/

namespace PlainMinRank
open Lean Meta Elab Tactic

/-- Moves the first expectation over `μ` in `e` to the front. Returns the new integrand and a proof of the equation. -/
partial def pullExpectation (μ e : Expr) : MetaM (Option (Expr × Expr)) := do
  unless e.isAppOfArity ``Law.ex 3 do return none
  let ν := e.getArg! 1
  if ← withReducibleAndInstances (isDefEq (← inferType μ) (← inferType ν) <&&> isDefEq μ ν) then
    return some (e.appArg!, ← mkEqRefl e)
  withLocalDeclD `b (e.getArg! 0) fun b => do
    let some (f, proof) ← pullExpectation μ (e.appArg!.beta #[b]) | return none
    let swapped ← withLocalDeclD `a (← whnfR (← inferType μ)).appArg! fun a => do
      mkLambdaFVars #[a] (mkApp e.appFn! (← mkLambdaFVars #[b] (f.beta #[a])))
    return some (swapped, ← mkEqTrans (← mkCongrArg e.appFn! (← mkFunExt (← mkLambdaFVars #[b] proof)))
      (← mkAppM ``Law.ex_comm #[ν, μ, ← mkLambdaFVars #[b] f]))

/-- Introduces the first sample on the left of an equation between iterated expectations, and the first sample on the right that
has the same law. -/
elab "match_sample " x:rintroPat : tactic => do
  liftMetaTactic fun g => do
    let some (_, lhs, rhs) := (← Core.betaReduce (← instantiateMVars (← g.getType))).consumeMData.eq? | failure
    unless lhs.isAppOfArity ``Law.ex 3 do throwError "no sample is left"
    let some (f, proof) ← pullExpectation (lhs.getArg! 1) rhs | throwError "no sample of {lhs.getArg! 1} on the right"
    let rest ← mkFreshExprSyntheticOpaqueMVar <| ← withLocalDeclD `a (lhs.getArg! 0) fun a => do
      mkForallFVars #[a] (← mkEq (lhs.appArg!.beta #[a]) (f.beta #[a]))
    g.assign (← mkEqTrans (← mkCongrArg lhs.appFn! (← mkFunExt rest)) (← mkEqSymm proof))
    return [rest.mvarId!]
  evalTactic (← `(tactic| rintro $x))

/-- Turns an equation between laws into one between iterated expectations, and drops the samples that are not used. -/
macro "to_expectations" : tactic =>
  `(tactic| (apply Law.ext'; intro _; try simp only [Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_pure,
    ex_law, ex_unif_pair, Law.ex_const]))

/-- Reduces an equation between laws to one between outcomes, by matching the samples on the two sides. The names are given to
the samples on the left, in order. -/
syntax "same_law" (ppSpace colGt rintroPat)* : tactic

macro_rules
  | `(tactic| same_law $xs*) => `(tactic| (to_expectations <;>
      (($[match_sample $xs];*); (repeat match_sample _); (try with_reducible apply congrArg); try with_reducible rfl)))

end PlainMinRank
