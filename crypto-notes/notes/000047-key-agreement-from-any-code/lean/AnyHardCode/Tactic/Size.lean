import AnyHardCode.Tactic.Families

/-! # The tactic `size`

It bounds the size of a line or a derivation by `Õ(2^k)`, following its shape from the leaves upward. It uses the hypotheses
and the rules marked `@[size]`, newest first, and unfolds any other definition. Each exponent in a rule is made as small as
the hypotheses of the rule allow, and `omega` checks the inequalities between exponents. -/

/-- Marks a rule for the tactic `size`. -/
register_label_attr size

namespace AnyHardCode.Tactic.Size
open Lean Meta

/-! ## Exponents -/

/-- A sum of terms, each of which may occur several times. -/
abbrev Sum := List Expr

/-- Drops the sums that are part of another. -/
def maximal (sums : List Sum) : List Sum :=
  let below (p q : Sum) := (q.foldl List.erase p).isEmpty
  sums.foldl (fun kept p => if kept.any (below p) then kept else kept.filter (!below · p) ++ [p]) []

/-- An exponent as a maximum of sums. -/
partial def parse (k : Expr) : List Sum :=
  if k.nat? == some 0 then [[]] else maximal <|
    match k.getAppFnArgs with
    | (``Max.max, #[_, _, x, y]) => parse x ++ parse y
    | (``HAdd.hAdd, #[_, _, _, _, x, y]) => (parse x).flatMap fun p => (parse y).map (p ++ ·)
    | (``HMul.hMul, #[_, _, _, _, x, y]) => x.nat?.elim [[k]] fun n => (parse y).map fun p => (List.replicate n p).flatten
    | _ => [[k]]

/-- The converse. -/
def print (sums : List Sum) : MetaM Expr := do
  let sum (p : Sum) : Expr :=
    match (p.eraseDups.mergeSort Expr.lt).map fun x => if p.count x == 1 then x else mkNatMul (mkNatLit (p.count x)) x with
    | [] => mkNatLit 0
    | x :: rest => rest.foldl mkNatAdd x
  sums.tail.foldlM (fun x p => mkAppM ``Max.max #[x, sum p]) (sum (sums.headD []))

/-- Proves an inequality between exponents, for all values of the variables of the scope. -/
def compare (s : Scope) (t : Expr) : M Expr := s.family <$> remember t do
  if t.appFn!.appArg! == t.appArg! then return .app (.const ``Nat.le_refl []) t.appArg!
  let indices ← s.vars.filterM fun x => return x.occurs t && (← whnfR (← inferType x)).isAppOf ``Fin
  let facts ← indices.mapM fun x => mkAppM ``Fin.isLt #[x]
  let g ← mkFreshExprSyntheticOpaqueMVar t
  let some absurd ← g.mvarId!.falseOrByContra | instantiateMVars g
  try absurd.withContext do Elab.Tactic.Omega.omega ((← getLCtx).lastDecl.get!.toExpr :: facts.toList) absurd
  catch _ => throwError "size: cannot show{indentExpr t}"
  mkAuxTheorem t (← instantiateMVars g) (zetaDelta := true)

/-! ## Following the shape

A *claim* is a goal without its exponent. -/

/-- The goal for a claim and an exponent. -/
def withExponent (claim k : Expr) : M Expr := return claim.app (.lam `a (← read).type k .default)

/-- The exponent of a statement at the parameters `tuple`. -/
def exponent (statement tuple : Expr) : Expr := (statement.appArg!.beta #[tuple]).replace component?

/-- Uses a statement at the parameters `tuple`, and raises its exponent to `k`. -/
def pull (s : Scope) (proof statement tuple k : Expr) : M Expr := do
  if tuple == s.tuple && exponent statement tuple == k then return proof
  return mkApp4 (← s.pullRule statement 4) proof (s.family tuple) (s.family k)
    (← compare s (mkNatLE (exponent statement tuple) k))

/-- The branch that a `cond` on a constant takes. If it were left in, the kernel might compare the branches not taken. -/
def branch? : Expr → Option Expr
  | mkApp4 (.const ``cond _) _ (.const ``true _) x _ | mkApp4 (.const ``cond _) _ (.const ``false _) _ x => some x
  | _ => none

mutual

/-- The best statement of a claim, in the least scope. The result is its proof, the statement, and that scope's tuple. -/
partial def best (s : Scope) (claim : Expr) : M (Expr × Expr × Expr) := do
  let mkApp2 proof statement tuple ← remember (.app s.tuple claim) do
    checkSystem "size"
    let r ← s.restrict (← read).root claim
    return .app (← remember (← r.close claim) (infer r claim)) r.tuple
    | unreachable!
  return (proof, statement, tuple)

/-- Proves a goal. -/
partial def bound (s : Scope) (goal : Expr) : M Expr := do
  let (proof, statement, tuple) ← best s goal.appFn!
  pull s proof statement tuple goal.appArg!.bindingBody!

/-- Applies a rule, with the least exponents that its hypotheses allow. -/
partial def apply (s : Scope) (rule : Name) (goal : Expr) : OptionT M Expr := do
  let (unknowns, proof) ← matchRule s goal rule .instances
  let mut least : Std.HashMap Expr (List Sum) := {}
  for x in unknowns do
    unless ← isStatement (← x.mvarId!.getType) do continue
    let (wanted, found) ← enter (β := Expr × Expr) s (← x.mvarId!.getType) fun inner goal => do
      let (_, statement, tuple) ← best inner goal.appFn!
      let [wanted] := parse goal.appArg!.bindingBody! | return (x, mkNatLit 0)
      let rest ← print ((parse (exponent statement tuple)).map (wanted.foldl List.erase))
      -- An index that is bound in the hypothesis is replaced by an upper bound.
      let rest := rest.replace fun
        | mkApp2 (.const ``Fin.val _) n i =>
          if s.vars.contains i then none else if n.isAppOf ``HAdd.hAdd then n.appFn!.appArg! else n
        | _ => none
      return ((wanted.find? (·.isMVar)).getD x, rest)
    if wanted != x then least := least.insert wanted (least.getD wanted [] ++ parse found)
  for (k, sums) in least do k.mvarId!.assign (← print (maximal sums))
  finishRule bound compare s unknowns proof

/-- Finds an exponent for a claim. The result is a proof, applied to its statement. -/
partial def infer (s : Scope) (claim : Expr) : M Expr := do
  let x ← subject claim
  let constant (goal : Expr) : OptionT M Expr := do
    guard (!(x.abstract s.vars).hasLooseBVars && (← getEnv).contains (predicate goal ++ `const))
    apply s (predicate goal ++ `const) goal
  let use (goal proof statement tuple : Expr) : M Expr := do
    goal.appArg!.bindingBody!.mvarId!.assign (exponent statement tuple)
    pull s proof statement tuple (exponent statement tuple)
  let fact (goal : Expr) : OptionT M Expr := do
    let (proof, statement, tuple, _) ← byFact goal .instances
    use goal proof statement tuple
  let unfold (goal : Expr) : OptionT M Expr := do
    let y ← if let .letE _ _ value body _ := x then pure (body.instantiate1 value)
      else .mk (if ← isMatcherApp x then delta? x else unfoldDefinition? x)
    let (proof, statement, tuple) ← best s (← withSubject claim ((← Core.betaReduce y).replace branch?))
    use goal proof statement tuple
  for way in #[constant, fact] ++ (← rulesFor `size claim).reverse.map (apply s) ++ #[unfold] do
    let k ← mkFreshExprMVar Nat.mkType
    let goal ← withExponent claim k
    let some proof ← (way goal).run | continue
    let simpler ← print (parse (← instantiateMVars k))
    return .app (← pull s proof (← s.close (← instantiateMVars goal)) s.tuple simpler) (← s.close (← withExponent claim simpler))
  throwError "size: no rule shows {predicate claim} for{indentExpr x}"

end

/-- Bounds the size of a line or a derivation. -/
elab "size" : tactic => Elab.Tactic.liftMetaFinishingTactic fun g => do run [`size] ((← getPropHyps).map .fvar) bound g

end AnyHardCode.Tactic.Size
