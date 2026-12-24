import Shared.Probability.Basic

/-!
# Reordering an experiment

The tactic `reorder` proves that two experiments are equal when they differ only in the order of independent draws.
-/

namespace Deniable.Reorder

theorem draw_first {α β γ : Type} (μ : Law α) (ρ : Law β) (g : β → Law γ) (f : β → α → Law γ) (h : ∀ b, g b = μ.bind (f b)) :
    ρ.bind g = μ.bind fun a => ρ.bind fun b => f b a :=
  (ρ.bind_congr h).trans (ρ.bind_comm μ f)

theorem same_draw {α γ : Type} (μ : Law α) (f g : α → Law γ) (ν : Law γ) (first : ν = μ.bind g) (h : ∀ a, f a = g a) :
    μ.bind f = ν :=
  (μ.bind_congr h).trans first.symm

open Lean Meta Elab Tactic

/-- The first draw of an experiment and the rest of it. -/
def firstDraw? (ν : Expr) : MetaM (Option (Expr × Expr)) := do
  let ν := ν.headBeta.consumeMData
  if ν.isAppOfArity ``Law.pure 2 then return none
  if ν.isAppOfArity ``Law.bind 4 then return (ν.getArg! 2, ν.getArg! 3)
  return (ν, ← mkAppOptM ``Law.pure #[(← whnfR (← inferType ν)).appArg!])

/-- All ways to write `ν` as `μ.bind g` by moving one of its draws to the front. Each is given by `g` and a proof. -/
partial def moves (μ ν : Expr) : MetaM (List (Expr × Expr)) := do
  let some (ρ, g) ← firstDraw? ν | return []
  let later ← withLocalDeclD `b (← whnfR (← inferType ρ)).appArg! fun b => do
    (← moves μ (g.beta #[b])).mapM fun (f, proof) => do
      let rest ← withLocalDeclD `a (← whnfR (← inferType μ)).appArg! fun a => do
        mkLambdaFVars #[a] (← mkAppM ``Law.bind #[ρ, ← mkLambdaFVars #[b] (f.beta #[a])])
      return (rest, ← mkAppM ``draw_first #[μ, ρ, g, ← mkLambdaFVars #[b] f, ← mkLambdaFVars #[b] proof])
  if ← withReducibleAndInstances (isDefEq μ ρ) then return (g, ← mkEqRefl ν) :: later else return later

/-- Matches the draws of `left` in turn with those of `right`, with backtracking. -/
partial def prove? (left right : Expr) : MetaM (Option Expr) := do
  if ← withReducibleAndInstances (isDefEq left right) then return ← mkEqRefl left
  let some (μ, f) ← firstDraw? left | return none
  (← moves μ right).findSomeM? fun (g, first) => do
    withLocalDeclD `a (← whnfR (← inferType μ)).appArg! fun a => do
      let some rest ← prove? (f.beta #[a]) (g.beta #[a]) | return none
      mkAppM ``same_draw #[μ, f, g, right, first, ← mkLambdaFVars #[a] rest]

elab "match_draws" : tactic => liftMetaFinishingTactic fun goal => do
  let some (_, left, right) := (← instantiateMVars (← goal.getType)).consumeMData.eq? | throwError "not an equation"
  let some proof ← prove? left right | throwError "the experiments differ{indentExpr left}\nand{indentExpr right}"
  goal.assign proof

/-- `reorder [definitions]` unfolds the definitions, writes both experiments as sequences of draws, and matches the draws. -/
syntax "reorder" (" [" Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| reorder) => `(tactic| reorder [])
  | `(tactic| reorder [$defs,*]) => `(tactic|
    (intros; try simp only [Law.bind_eq, Law.pure_eq, Law.map_eq, law, Law.map, Law.prod, Law.bind_bind, Law.pure_bind,
      Law.bind_const, $defs,*]) <;> match_draws)

end Deniable.Reorder
