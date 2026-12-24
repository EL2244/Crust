import NoAdvice.Method.Hybrids

/-! # Reading the context off the goal

The rules for `Secure` take arguments such as `fun p => p.1.2`, which make sense only once the context is known. Lean
would learn the context last, by comparing two laws. This file makes it fill in the context of a rule from the goal at
once. It only saves writing: `Secure.map h f` is read as `Secure.map h f (e := the context of the goal)`. -/

namespace NoAdvice.ContextFirst
open Lean Elab Term Meta

/-- The name that a rule has for the context of its conclusion. -/
def contextOf (rule : Name) : Option Name :=
  match rule.eraseMacroScopes with
  | .str _ s =>
    if ["pull", "through", "reduction", "reduction_random", "view_secure"].contains s then some `e'
    else if ["map", "random_map", "bind", "step", "chain", "chain_insert", "pi", "samples", "congr", "trans", "symm",
      "law_prod", "law_prod'", "bind_unless", "law_unless", "image", "derive", "rekey", "beside", "simulate",
      "secure"].contains s then some `e
    else none
  | _ => none

/-- Adds the context to a rule, and to the rule that it is applied to if that has the same context. -/
partial def addContext (code stx : Term) : TermElabM (Option Term) := do
  if let `(($t)) := stx then return ← addContext code t
  let (f, args) := if stx.raw.isOfKind ``Parser.Term.app then (stx.raw[0], stx.raw[1].getArgs) else (stx.raw, #[])
  let isProj := f.isOfKind ``Parser.Term.proj
  let rule := if isProj then f[2].getId else if f.isOfKind ``Parser.Term.dotIdent then f[1].getId
    else if f.getId.isAtomic then .anonymous else f.getId
  let some name := contextOf rule | return none
  if args.any fun a => a.isOfKind ``Parser.Term.namedArgument && a[1].getId == name then return none
  let inner ← if isProj && name == `e then addContext code ⟨f[0]⟩ else pure none
  let arg ← `(Parser.Term.namedArgument| ($(mkIdent name) := $code))
  let app := mkNode ``Parser.Term.app #[(inner.map fun t => f.setArg 0 t).getD f, mkNullNode (#[arg.raw] ++ args)]
  return some ⟨app⟩

@[scoped term_elab Lean.Parser.Term.app, scoped term_elab Lean.Parser.Term.proj]
def elabRule : TermElab := fun stx goal => do
  let some goal := goal | throwUnsupportedSyntax
  let goal := (← instantiateMVars goal).cleanupAnnotations.headBeta
  let .str `NoAdvice notion := goal.getAppFn.constName | throwUnsupportedSyntax
  -- The rules of `AlikeOn` have a context of their own.
  if notion == "AlikeOn" && stx[0].getId.getRoot != `Secure then throwUnsupportedSyntax
  let some secure ← whnfUntil goal ``Secure | throwUnsupportedSyntax
  let code ← instantiateMVars (secure.getArg! ((← getConstInfo ``Secure).type.getForallBinderNames.idxOf `e))
  if code.hasExprMVar then throwUnsupportedSyntax
  let some stx ← addContext (← exprToSyntax code) ⟨stx⟩ | throwUnsupportedSyntax
  elabTerm stx goal

end NoAdvice.ContextFirst
