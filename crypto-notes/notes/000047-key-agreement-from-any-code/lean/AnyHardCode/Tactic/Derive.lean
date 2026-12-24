import AnyHardCode.Calculus.Deduction

/-! # Translating natural deduction into derivations

The premises at hand are a tree of variables, joined by `&`. Each term of type `Known B` becomes a derivation of `B` from their
conjunction. -/

namespace AnyHardCode.Tactic
open Lean Meta Elab Term

/-- The line that is known by `h`. -/
def lineOf (h : Expr) : MetaM Expr := return (← whnfR (← inferType h)).appArg!

/-- The constant `c`, applied to the field of `h` and to `args`. -/
def overField (h : Expr) (c : Name) (args : Array Expr) : MetaM Expr :=
  return mkAppN (.const c []) ((← whnfR (← inferType h)).getAppArgs.pop ++ args)

/-- The two halves of `a & b`. -/
def halves? (h : Expr) : Option (Expr × Expr) := if h.isAppOf ``Known.pair then (h.appFn!.appArg!, h.appArg!) else none

/-- The term `a & b`. -/
def mkPair (a b : Expr) : MetaM Expr := do overField a ``Known.pair #[← lineOf a, ← lineOf b, a, b]

/-- The variables of a tree. -/
partial def premises (Γ : Expr) : List Expr := (halves? Γ).elim [Γ] fun (a, b) => premises a ++ premises b

/-- Introduces the variables of `assume pattern => body`, and passes on the pattern and the body. -/
partial def withPattern (f : Expr) (k : Expr → Expr → MetaM Expr) : MetaM Expr := do
  let f ← whnfCore f
  if f.isAppOf ``Known.uncurry then
    withPattern f.appArg! fun a rest => withPattern rest fun b body => do k (← mkPair a b) body
  else withLocalDeclD `h (← whnf (← inferType f)).bindingDomain! fun h => k h (f.beta #[h])

/-- The derivation of the line of `h` from the line of the premises `Γ`. -/
partial def translate (Γ h : Expr) : MetaM Expr := do
  let h := h.consumeMData
  let source ← lineOf Γ
  -- First `middle` is derived, and then the rule is applied.
  let through (middle rule : Expr) : MetaM Expr := do
    if middle == Γ then return rule
    overField Γ ``Derivation.trans #[source, ← lineOf middle, (← whnfR (← inferType rule)).appArg!, ← translate Γ middle, rule]
  let rec parent? (tree : Expr) : Option Expr := do
    let (a, b) ← halves? tree
    if a == h || b == h then tree else parent? a <|> parent? b
  if h == Γ then return ← overField Γ ``Derivation.refl #[source]
  if let some pair := parent? Γ then
    return ← through pair (mkAppN (.const (if pair.appArg! == h then ``right else ``left) []) pair.getAppArgs.pop.pop)
  if let some (a, b) := halves? h then
    return ← overField Γ ``both #[source, h.getRevArg! 3, h.getRevArg! 2, ← translate Γ a, ← translate Γ b]
  if let .letE name type value body _ := h then
    unless (← whnfR type).isAppOf ``Known do return ← translate Γ (body.instantiate1 value)
    return ← withLocalDeclD name type fun x => do
      let more ← mkPair Γ x
      through (.app more.appFn! value) (← translate more (body.instantiate1 x))
  if h.isAppOf ``Known.nothing then return ← overField Γ ``toBlank #[source]
  if h.isAppOf ``Known.thus then return ← through h.appFn!.appArg! h.appArg!
  if h.isAppOf ``Known.under then
    let cases := h.appArg!
    let used ← match (premises Γ).filter (·.occurs cases) with
      | [] => overField Γ ``Known.nothing #[]
      | first :: rest => rest.foldlM mkPair first
    let rule := (h.getRevArg! 1).beta #[← lineOf used]
    return ← withLocalDeclD `d rule.bindingDomain! fun d => do
      through (← mkPair used (h.getRevArg! 2)) <| ← Meta.transform (rule.beta #[d]) fun t => do
        unless d.occurs t do return .done t
        unless t.isApp && t.appFn! == d do return .continue
        return .done (← withPattern (cases.beta #[t.appArg!]) fun new body => do translate (← mkPair used new) body)
  let some unfolded ← if h.isHeadBetaTarget then pure (some h.headBeta) else unfoldDefinition? h
    | throwError "derive: this is not a step of a derivation{indentExpr h}"
  translate Γ unfolded

/-- Takes the premises out of the proofs of side conditions, where tactics sometimes leave them. -/
def tidyProofs (f : Expr) : MetaM Expr := Meta.transform f fun t => do
  unless ← isProof t do return .continue
  let hs ← ((collectFVars {} t).fvarIds.map Expr.fvar).filterM fun h => return (← whnfR (← inferType h)).isAppOf ``Known
  return .done (t.replaceFVars hs (← hs.mapM fun h => do overField h ``Known.mk #[← lineOf h]))

end Tactic

open Lean Meta Elab Term Tactic in
/-- `derive a & b => …` is a derivation from `A ⋏ B`, whose premises have the names `a` and `b`. -/
scoped elab:max "derive " pattern:term " => " body:term : term <= expected => do
  discard <| tryPostponeIfHasMVars? expected
  let type ← whnfR expected
  unless type.isAppOf ``Derivation do throwError "derive: this is not a type of derivations{indentExpr type}"
  let known := mkAppN (.const ``Known []) type.getAppArgs.pop.pop
  let arrow ← mkArrow (.app known type.appFn!.appArg!) (.app known type.appArg!)
  let f ← instantiateMVars (← withSynthesize (elabTermEnsuringType (← `(assume $pattern => $body)) arrow))
  if f.hasSyntheticSorry || (← logUnassignedUsingErrorInfos (← getMVars f)) then return ← mkSorry expected true
  Core.betaReduce (← withPattern (← tidyProofs (← Core.betaReduce f)) translate)

end AnyHardCode
