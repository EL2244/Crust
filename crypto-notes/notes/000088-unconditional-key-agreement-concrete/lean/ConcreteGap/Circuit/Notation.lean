import ConcreteGap.Circuit.Makes

/-!
# Writing a circuit as a term

Notation and small tactics for the rules of `Makes`. Nothing is proved here.
-/

namespace ConcreteGap.Circuit
open Finset

/-- Computes some bits once, and names them for the rest of the circuit. -/
scoped macro "let_bits " x:ident " := " first:term "; " rest:term : term => `(Makes.bind $first fun $x => $rest)

/-- No gates. -/
scoped macro "free" : term => `(fun _ => 0)

/-- Sizes are functions of the situation, and have to be applied before `omega` sees them. -/
scoped macro_rules | `(tactic| omega) => `(tactic| dsimp only at * <;> omega)

/-- Spells out that the counters are in range. -/
scoped macro "counters " h:ident : tactic =>
  `(tactic| try simp only [Scope.live_push, Scope.live_loop, Scope.live_assume] at $h:ident)

/-- Shows that an index is in range. -/
scoped macro "in_range" : tactic => `(tactic| (
  intro _ live; intros; counters live; (try dsimp only at *) <;> first | exact True.intro | omega | grind))

/-- Adds up a cost. -/
scoped macro "tally" : tactic => `(tactic|
  try simp only [sum_const, card_range, smul_eq_mul, ite_self, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.mul_one])

/-- Compares two costs that are equal, or nearly. -/
scoped macro "count" : tactic => `(tactic| (
  intro _ _; tally <;> first | exact Nat.le_of_eq (by ring1) | omega | (ring_nf; omega) | nlinarith))

section
open Lean Meta Elab Term

/-- The arguments `(e := …) (Γ := …)` that give the rule `f` the scope of the goal. -/
def scopeArguments (f : Syntax) (goal : Expr) : TermElabM (Array (Name × Expr)) := do
  let name := (if f.isIdent then f else f.getArgs.back?.getD f).getId.eraseMacroScopes
  let global := (← resolveGlobalName name).filter (·.2.isEmpty) |>.map (·.1)
  let field := if f.isIdent && name.isAtomic then [] else [name.updatePrefix ``Makes]
  let some rule := ((if f.isIdent then global else []) ++ field).findSome? (← getEnv).find? | return #[]
  forallTelescope rule.type fun _ conclusion => do
    let conclusion ← whnfR conclusion
    unless conclusion.isAppOf ``Makes do return #[]
    #[5, 6].filterMapM fun i => do
      let .fvar x := conclusion.getArg! i | return none
      if (← x.getBinderInfo).isExplicit then return none
      return some (← x.getUserName, goal.getArg! i)

/-- Lean would read the arguments of a rule before it knows the scope, and then could not tell what a loop counter is. So the
scope is passed down first. Each part of a circuit is finished on its own, and passes its cost and its values up. -/
@[scoped term_elab Lean.Parser.Term.app] def elabInScope : TermElab := fun stx expected => do
  let some expected := expected | throwUnsupportedSyntax
  unless (← whnfR expected).isAppOf ``Makes do throwUnsupportedSyntax
  synthesizeSyntheticMVarsUsingDefault
  let goal ← instantiateMVars (← whnfR expected)
  if (goal.getArg! 5).hasExprMVar || (goal.getArg! 6).hasExprMVar then throwUnsupportedSyntax
  let (_, _, goal) ← openAbstractMVarsResult (← abstractMVars (← Complexity.Tactic.tidy goal))
  let (f, given, _) ← expandApp stx
  let scope ← (← scopeArguments f goal).filterMapM fun (x, value) => do
    if given.any (·.name == x) then return none
    return some (← `(Parser.Term.namedArgument| ($(mkIdent x) := $(← exprToSyntax value)))).raw
  let proof ← withSynthesize do Term.ensureHasType goal (← elabApp (stx.setArg 1 (mkNullNode (scope ++ stx[1].getArgs))) goal)
  mkExpectedTypeHint proof (← Complexity.Tactic.tidy goal)

end
end ConcreteGap.Circuit
