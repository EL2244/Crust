import Lean.Elab.Tactic.ElabTerm
/-! This file defines the tactic `keep`: the call `keep a b` removes from the context every
hypothesis that is a proof of a proposition, except `a`, `b` and those that cannot be cleared. It
only helps proof search, and nothing here enters the statement of a theorem. -/
open Lean Elab Tactic Meta in
elab "keep" hs:(ppSpace colGt ident)* : tactic => do
  let fv ← getFVarIds hs
  liftMetaTactic1 fun g => g.withContext do
    let mut c := #[]
    for d in ← getLCtx do
      if !fv.contains d.fvarId && (← isProp d.type) then c := c.push d.fvarId
    g.tryClearMany c
