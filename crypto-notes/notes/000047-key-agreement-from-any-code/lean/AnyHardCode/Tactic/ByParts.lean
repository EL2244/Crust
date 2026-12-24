import AnyHardCode.Basic.Groups
import AnyHardCode.Tactic.Families

/-! # The tactic `by_parts`

It proves that something takes polynomial time because its parts do. It uses the same rules as the library's `polytime`, and
is much faster on large terms. -/

namespace AnyHardCode.Tactic
open Lean Meta Complexity

universe u

theorem ptree_self {α : Type u} {e : α → Tree} : PTree e e := .self

theorem ptree_node {α : Type u} {e f g : α → Tree} (hf : PTree e f) (hg : PTree e g) :
    PTree e fun a => .node (f a) (g a) := hf.node hg

theorem ptree_left {α : Type u} {e f g : α → Tree} (h : PTree e fun a => .node (f a) (g a)) : PTree e f := h.fst

theorem ptree_right {α : Type u} {e f g : α → Tree} (h : PTree e fun a => .node (f a) (g a)) : PTree e g := h.snd

/-- One of these rules, at the node with the subtrees `l` and `r`. -/
def Scope.atNode (s : Scope) (rule : Name) (l r : Expr) : Expr :=
  mkApp4 (.const rule [s.level]) s.type s.code (s.family l) (s.family r)

/-- A proof that a certain part of the code of the scope is computed. -/
partial def Scope.part? (s : Scope) (wanted : Expr → Bool) : Option Expr :=
  go s.tree (mkApp2 (.const ``ptree_self [s.level]) s.type s.code)
where go (tree proof : Expr) : Option Expr := do
  if wanted tree then return proof
  let mkApp2 (.const ``Complexity.Tree.node _) l r := tree | none
  if wanted r then return .app (s.atNode ``ptree_right l r) proof
  go l (.app (s.atNode ``ptree_left l r) proof)

/-- Takes an error as a sign that this way does not work. -/
def attempt (x : OptionT M Expr) : OptionT M Expr := .mk (try x.run catch _ => pure none)

mutual

/-- Proves a goal in the least scope, and weakens it to the scope `s`. -/
partial def byParts (s : Scope) (goal : Expr) : M Expr := remember (.app s.tuple goal) do
  checkSystem "by_parts"
  let r ← s.restrict (← read).root goal
  let statement ← r.close goal
  let proof ← remember statement do
    try reduce r goal catch e =>
      let some proof ← ((← rulesFor `polytime goal).firstM fun rule => attempt (apply r goal rule)).run | throw e
      return proof
  pull s proof statement r.tuple r.tree

/-- Uses a statement at the parameters `tuple`, whose code is `tree`. -/
partial def pull (s : Scope) (proof statement tuple tree : Expr) : M Expr := do
  if tuple == s.tuple then return proof
  return mkApp3 (← s.pullRule statement 3) proof (s.family tuple) (← computeTree s tree)

/-- A proof that the code of a tuple is computed. -/
partial def computeTree (s : Scope) (tree : Expr) : M Expr := do
  if let some proof := s.part? (· == tree) then return proof
  if let mkApp2 (.const ``Complexity.Tree.node _) l r := tree then
    return mkApp2 (s.atNode ``ptree_node l r) (← computeTree s l) (← computeTree s r)
  let c ← read
  byParts s (mkAppN (.const ``PTime [s.level]) (#[c.type, c.code] ++ tree.getAppArgs.map (.lam `a c.type · .default)))

/-- Applies a rule, if it matches, and proves its hypotheses. -/
partial def apply (s : Scope) (goal : Expr) (rule : Name) (mode : TransparencyMode := .instances) : OptionT M Expr := do
  let (unknowns, proof) ← matchRule s goal rule mode
  finishRule byParts (fun _ t => throwError "by_parts: {rule} needs{indentExpr t}") s unknowns proof

/-- Reduces a goal by the first step that applies. -/
partial def reduce (s : Scope) (goal : Expr) : M Expr := do
  let (p, x, rules) := (predicate goal, ← subject goal, ← rulesFor `ptime goal)
  if p == ``PTime && s.vars.contains x then
    if let some proof := s.part? fun t => t.isAppOf ``Coded.enc && t.appArg! == x then return proof
  let constant : OptionT M Expr := do
    guard (!(x.abstract s.vars).hasLooseBVars && (← getEnv).contains (p ++ `const))
    apply s goal (p ++ `const)
  let known (mode) : OptionT M Expr :=
    (do let (proof, statement, tuple, tree) ← byFact goal mode; pull s proof statement tuple tree) <|>
      rules.firstM (apply s goal · mode)
  let table : OptionT M Expr := do
    guard (p == ``PTime && (x.isLambda || x.getAppFn.isFVar || (← read).rules.contains (`ptime, p, head x)))
    if x.isLambda then apply s goal ``PTime.lam
    else (guard x.isApp *> attempt (apply s goal ``PTime.app)) <|> attempt (apply s goal ``PTime.lam)
  let unfold : OptionT M Expr := do
    let some y ← Complexity.Tactic.unfoldHead? ⟨#[], #[], #[]⟩ x | failure
    byParts s (← withSubject goal (← Complexity.Tactic.tidy y))
  let listed : OptionT M Expr := guard (p == ``Bounded) *> apply s goal ``Listed.bounded
  let members : OptionT M Expr := guard (p == ``Listed && x.isAppOf ``Subtype) *> apply s goal ``Listed.coeFinset
  (← (constant <|> members <|> known .instances <|> known .default <|> table <|> unfold <|> listed).run).getDM (byLibrary s goal)

/-- Leaves one step to `polytime`, which can split a match or take a structure apart. -/
partial def byLibrary (s : Scope) (goal : Expr) : M Expr := do
  let c ← read
  let error ← IO.mkRef <| Exception.error (← getRef) <|
    ← addMessageContext m!"by_parts: no rule shows {predicate goal} for{indentExpr (← subject goal)}"
  let next (gs : List MVarId) : MetaM (List MVarId) := gs.filterM fun g => do
    if ← Complexity.Tactic.fillInst g then return false
    let t ← Complexity.Tactic.tidy (← g.getType)
    unless (← getEnv).contains (predicate t ++ `pull) do return true
    try g.assign (← (enter c.root t byParts).run c); return false catch e => error.set e; return true
  let t ← Complexity.Tactic.tidy (← s.close goal)
  let g ← mkFreshExprSyntheticOpaqueMVar t
  let some f ← Complexity.Tactic.subject t | throw (← error.get)
  let e := t.getArg! (← frameIndex (predicate t))
  unless (← Complexity.Tactic.reduce ⟨#[], #[], #[]⟩ next g.mvarId! t (predicate t) e f).isEmpty do throw (← error.get)
  for m in ← getMVars g do discard <| Complexity.Tactic.fillInst m
  instantiateMVars g

end

/-- The parts of a hypothesis about a ring or a group. -/
def consequences (h : Expr) : MetaM (Array Expr) :=
  #[``PRing.listed, ``PRing.add, ``PRing.mul, ``PGroup.bounded].filterMapM fun part => do
    if (← instantiateMVars (← inferType h)).isAppOf part.getPrefix then mkAppM part #[h] else return none

/-- Proves that something takes polynomial time because its parts do. -/
elab "by_parts" : tactic => Elab.Tactic.liftMetaFinishingTactic fun g => do
  let hypotheses := (← getPropHyps).map Expr.fvar
  run [`ptime, `polytime] ((← hypotheses.flatMapM consequences) ++ hypotheses) byParts g

end AnyHardCode.Tactic
