import PolynomialFactoring.Tactic.Determined

/-!
# The tactic `invariant`

It proves `M.Invariant b f` or `M.InvariantMap b f` by following the formula for `f`, which is what the paper means by
"the operations of Section 8.1". The formula may contain quantifiers, sums, products and counts over a sort, equations
between objects, objects that `b` determines, any function of invariant values, and the functions that are known to be
invariant. Definitions are not unfolded.
-/

namespace PolynomialFactoring.Tactic

open Lean Meta Elab Tactic Coloring

/-- The coloring, the parameter and what is known. -/
structure Setting where
  (M Ω b : Expr)
  functions : Array Expr
  table : Table

/-- Statements about sets: membership, inclusion, and having an element. -/
def isAboutSets (e : Expr) : Bool :=
  [``Membership.mem, ``Finset.Nonempty, ``Set.Nonempty].any e.isAppOf ||
    e.isAppOfArity ``LE.le 4 && [``Finset, ``Set].any (e.getArg! 0).isAppOf

/-- The lemmas that turn such a statement into a formula. -/
def membership : List Name :=
  [``Finset.mem_filter, ``Finset.mem_univ, ``Finset.mem_inter, ``Finset.mem_union, ``Finset.mem_sdiff,
    ``Finset.mem_image, ``Finset.mem_product, ``Finset.mem_erase, ``Finset.mem_singleton, ``Finset.mem_insert,
    ``Finset.mem_coe, ``Finset.subset_iff, ``Finset.nonempty_def, ``Set.mem_ofPred_eq, ``Set.mem_inter_iff,
    ``Set.mem_union, ``Set.mem_image, ``Set.mem_range, ``Set.mem_toFinset, ``Set.subset_def, ``Set.nonempty_def,
    ``SetLike.mem_coe]

def Setting.isSort (s : Setting) (type : Expr) : MetaM Bool := do
  unless ← isDefEq (← inferType type) (.sort 1) do return false
  return (← synthInstance? (mkApp2 (mkConst ``Coding) s.Ω type)).isSome

/-- Moves a fact from the parameter `c` to the parameter of the goal. -/
def Setting.move (s : Setting) (rule : Name) (fact c : Expr) : MetaM Expr := do
  if c == s.b then return fact
  mkAppM rule #[fact, ← (determines s.b c).run' s.table]

/-- `fun p => body p.1 p.2`, where `body` mentions `x` and takes an argument of type `C`. -/
def onPairs (x C : Expr) (body : Expr → MetaM Expr) : MetaM Expr := do
  withLocalDeclD `p (← mkAppM ``Prod #[← inferType x, C]) fun p => do
    mkLambdaFVars #[p] ((← body (← mkAppM ``Prod.snd #[p])).replaceFVar x (← mkAppM ``Prod.fst #[p]))

/-- A proof that the object `e` is an invariant map of the variable `x`. -/
partial def Setting.map (s : Setting) (x e : Expr) : MetaM Expr := withIncRecDepth do
  let A ← inferType x
  if e == x then return ← mkAppOptM ``InvariantMap.id #[s.Ω, A, none, none, none, none, s.M, s.b, none]
  if !e.containsFVar x.fvarId! then return ← mkAppM ``InvariantMap.const #[A, ← (determines s.b e).run' s.table]
  match_expr e with
  | Prod.mk _ _ y z => mkAppM ``InvariantMap.pair #[← s.map x y, ← s.map x z]
  | Prod.fst _ _ y => mkAppM ``InvariantMap.fst #[← s.map x y]
  | Prod.snd _ _ y => mkAppM ``InvariantMap.snd #[← s.map x y]
  | _ =>
    if let some proof ← withFact ``InvariantMap s.M s.table.maps e x fun fact c t => do
      mkAppM ``InvariantMap.comp #[← s.move ``InvariantMap.mono fact c, ← s.map x t] then return proof
    let reduced ← tidy (← whnfCore e)
    if reduced == e then throwError "cannot show that {e} is an invariant map of {x}"
    s.map x reduced

/-- A proof that the function or predicate `f` is invariant. -/
partial def Setting.function (s : Setting) (f : Expr) : MetaM Expr := withIncRecDepth do
  let A := (← whnf (← inferType f)).bindingDomain!
  let proof ← withLocalDeclD `x A fun x => do
    let e ← tidy (mkApp f x)
    let varies (e : Expr) := e.containsFVar x.fvarId!
    let part (e : Expr) : MetaM Expr := do s.function (← mkLambdaFVars #[x] e)
    let under (C g : Expr) : MetaM Expr := do s.function (← onPairs x C fun y => pure (g.beta #[y]))
    let set (C S : Expr) : MetaM (Array Expr) := do
      return #[← mkLambdaFVars #[x] S, ← s.function (← onPairs x C fun y => mkAppM ``Membership.mem #[S, y])]
    let each (rule : Name) (ι body : Expr) : MetaM Expr := do
      mkAppM rule #[← withLocalDeclD `i ι fun i => do mkLambdaFVars #[i] (← part (body.instantiate1 i))]
    if !varies e then return ← mkAppM ``Invariant.const #[A, s.M, s.b, e]
    let byShape : MetaM Expr := do
      match e with
      | .forallE name C body _ =>
        if !body.hasLooseBVars && (← isProp C) then return ← mkAppM ``Invariant.imp #[← part C, ← part body]
        if ← s.isSort C then return ← mkAppM ``Invariant.forall #[← under C (.lam name C body .default)]
        if varies C then throwError "the range of the quantifier in {e} depends on {x}"
        return ← each ``Invariant.forall_index C body
      | .lam _ ι body _ => return ← each ``Invariant.pi ι body
      | _ => pure ()
      match_expr e with
      | Exists C P => if ← s.isSort C then return ← mkAppM ``Invariant.exists #[← under C P]
      | Eq C y z => if ← s.isSort C then return ← mkAppM ``Invariant.eq #[← s.map x y, ← s.map x z]
      | Ne _ y z => return ← part (mkNot (← mkEq y z))
      | Finset.sum C _ _ S g => if ← s.isSort C then return ← mkAppM ``Invariant.sum ((← set C S).push (← under C g))
      | Finset.prod C _ _ S g => if ← s.isSort C then return ← mkAppM ``Invariant.prod ((← set C S).push (← under C g))
      | Finset.card C S => if ← s.isSort C then return ← mkAppM ``Invariant.card (← set C S)
      | Set.ncard C S => if ← s.isSort C then return ← mkAppM ``Invariant.ncard (← set C S)
      | ite _ P decide y z =>
        return ← mkAppM ``Invariant.ite #[← part P, ← part y, ← part z, ← mkLambdaFVars #[x] decide]
      | _ => pure ()
      if isAboutSets e then
        let lemmas ← membership.foldlM (·.addConst ·) ({} : SimpTheorems)
        let (formula, _) ← simp e (← Simp.mkContext { zetaDelta := true } #[lemmas])
        if formula.expr.toHeadIndex != e.toHeadIndex || formula.proof?.isSome then
          return ← mkAppM ``Invariant.congr #[← part formula.expr,
            ← mkLambdaFVars #[x] (← mkExpectedTypeHint (← formula.getProof) (← mkEq e formula.expr))]
      let reduced ← tidy (← whnfCore e)
      if reduced != e then return ← part reduced
      -- What is left is a fixed function of some values, each of which must be invariant.
      let args := e.getAppArgs
      let values := args.filter varies
      if varies e.getAppFn || (← values.anyM fun v => do s.isSort (← inferType v)) then
        throwError "cannot show that {e} is an invariant function of {x}"
      let fixed ← withLocalDeclsDND (← values.mapM fun v => return (`v, ← inferType v)) fun vs =>
        mkLambdaFVars vs (mkAppN e.getAppFn (args.map fun a => (values.idxOf? a).elim a (vs[·]!)))
      values.foldlM (fun proof v => do mkAppM ``Invariant.app #[proof, ← part v])
        (← mkAppM ``Invariant.const #[A, s.M, s.b, fixed])
    let byFact := withFact ``Invariant s.M s.functions e x fun fact c t => do
      mkAppM ``Invariant.comp #[← s.move ``Invariant.mono fact c, ← s.map x t]
    match ← (try Except.ok <$> byFact catch exception => pure (.error exception)) with
    | .ok (some proof) => return proof
    | .ok none => byShape
    | .error exception => try byShape catch _ => throw exception
  mkExpectedTypeHint proof (← mkAppM ``Invariant #[s.M, s.b, f])

/-- Proves `M.Invariant b f` or `M.InvariantMap b f` from the hypotheses, the facts in brackets and the facts marked
`@[invariant]`. -/
syntax (name := invariantTactic) &"invariant" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| invariant $[[$terms,*]]?) => withMainContext do
    let goal ← tidy (← getMainTarget)
    unless goal.isAppOf ``Invariant || goal.isAppOf ``InvariantMap do throwError "the goal is not about invariance"
    let facts := (← given terms) ++ (← hypotheses)
    let (M, b, f) := (goal.getRevArg! 2, goal.getRevArg! 1, goal.getRevArg! 0)
    let s : Setting :=
      { M, b, Ω := goal.getArg! 0, functions := ← about ``Invariant facts, table := ← Table.of M facts }
    let proof ← if goal.isAppOf ``Invariant then s.function f
      else withLocalDeclD `x (goal.getArg! 1) fun x => do s.map x (← tidy (mkApp f x))
    closeMainGoal `invariant proof

end PolynomialFactoring.Tactic
