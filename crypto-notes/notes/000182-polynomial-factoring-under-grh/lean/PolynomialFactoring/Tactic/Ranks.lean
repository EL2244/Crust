import PolynomialFactoring.Rank.FewMeansOne

/-!
# The tactic `ranks`

It does the dimension counts that the paper leaves to the reader. It collects the tuples whose ranks are mentioned, and
looks for a proof by linear arithmetic from additivity (10.2), monotonicity, and the bound (10.4) on intersections,
applied to those tuples.
-/

namespace PolynomialFactoring.Tactic

open Lean Meta Elab Tactic Coloring

/-- The terms `M.rk a b` and `M.rank a` in `e`, outside quantifiers. -/
partial def rankTerms (e : Expr) (found : Array Expr := #[]) : Array Expr :=
  if e.isAppOfArity ``rk 9 || e.isAppOfArity ``Coloring.rank 6 then if found.contains e then found else found.push e
  else e.getAppArgs.foldl (fun found arg => rankTerms arg found) found

/-- A statement, and a way to prove it if it turns out to be needed. -/
abbrev Candidate := Expr × MetaM Expr

/-- What the rules of rank say about the given terms and tuples. -/
def candidates (terms hints : Array Expr) : StateRefT Table MetaM (Array Candidate) := do
  let M := (← get).M
  let known (proof : Expr) : MetaM Candidate := return (← inferType proof, pure proof)
  let mut result := #[← known (← mkAppM ``rank_unit #[M])]
  let mut tuples := #[mkConst ``Unit.unit] ++ hints
  for term in terms do
    tuples := tuples.push term.appArg!
    if term.isAppOf ``rk then
      tuples := tuples.push (← mkAppM ``Prod.mk #[term.getRevArg! 1, term.appArg!])
      result := result.push (← known (← mkAppM ``rk_add_rank #[M, term.getRevArg! 1, term.appArg!]))
  let masks ← tuples.toList.eraseDups.mapM fun t => return (t, ← mkAppM ``Coloring.rank #[M, t], ← mask t)
  let table ← get
  let det (b a : Expr) : MetaM Expr := (determines b a).run' table
  let le (a b : Expr) : MetaM Expr := do mkAppM ``Determines.rank_le #[← det b a]
  let inside (m m' : Nat) := m &&& m' == m
  -- Interdefinable tuples have equal ranks, and one of them stands for all.
  let mut flats : Array (Expr × Expr × Nat) := #[]
  for (t, r, m) in masks do
    match flats.find? (·.2.2 == table.closure m) with
    | some (t', r', _) => result := result.push (mkNatEq r r', do mkAppM ``Nat.le_antisymm #[← le t t', ← le t' t])
    | none => flats := flats.push (t, r, table.closure m)
  let maximal (P : Nat → Bool) := flats.filter fun (_, _, m) =>
    P m && !flats.any fun (_, _, m') => P m' && m' != m && inside m m'
  for (x, rx, mx) in flats do
    for (y, ry, _) in maximal fun m => m != mx && inside m mx do
      result := result.push (mkNatLE ry rx, le y x)
    for (y, ry, my) in flats do
      if my ≤ mx || inside mx my then continue
      let span := table.closure (mx ||| my)
      for (join, rj, _) in maximal fun m => inside m span && !inside m mx && !inside m my do
        for (meet, rm, _) in maximal fun m => inside m (mx &&& my) do
          result := result.push (mkNatLE (mkNatAdd rj rm) (mkNatAdd rx ry), do
            mkAppM ``rank_join_add_rank_meet_le #[← det (← mkAppM ``Prod.mk #[x, y]) join, ← det x meet, ← det y meet])
  return result

/-- Proves a linear statement about ranks, or `M.Determines b a`. A term in brackets is a further fact, or a further
tuple to consider. With `only`, the hypotheses about ranks are ignored; those of the form `M.Determines _ _` are always
used. -/
syntax (name := ranksTactic) &"ranks" (&" only")? (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ranks $[only%$only]? $[[$terms,*]]?) => withMainContext do
    let extra ← given terms
    let hints ← (← extra.filterM fun e => return !(← isProof e)).mapM (tidy ·)
    let extra ← extra.filterM (isProof ·)
    let before ← hypotheses
    let mut goal ← getMainGoal
    if (← tidy (← goal.getType)).isAppOf ``Determines then goal := (← goal.applyConst ``determines_of_rk_eq_zero).head!
    let some absurd ← goal.falseOrByContra | return
    absurd.withContext do
      let all ← hypotheses
      let facts := all.filter (!before.contains ·) ++ extra ++ (if only.isSome then #[] else before)
      let facts ← facts.mapM fun h => do mkExpectedTypeHint h (← tidy (← inferType h))
      let terms ← facts.foldlM (fun found h => return rankTerms (← inferType h) found) #[]
      let coloring (term : Expr) := term.getRevArg! (if term.isAppOf ``rk then 2 else 1)
      let some M := terms[0]?.map coloring | throwError "no rank is mentioned"
      let rules ← (candidates (terms.filter (coloring · == M)) hints).run' (← Table.of M (extra ++ all))
      absurd.assign <| ← withLocalDeclsDND (rules.map fun rule => (`rule, rule.1)) fun assumed => do
        let proof ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
        Omega.omega (facts ++ assumed).toList proof.mvarId! { splitDisjunctions := true }
        let proof ← instantiateMVars proof
        let used := (assumed.zip rules).filter fun (h, _) => proof.containsFVar h.fvarId!
        return mkAppN (← mkLambdaFVars (used.map (·.1)) proof) (← used.mapM fun (_, rule) => rule.2)
    replaceMainGoal []

end PolynomialFactoring.Tactic
